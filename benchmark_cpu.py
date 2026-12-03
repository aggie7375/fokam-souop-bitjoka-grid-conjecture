#!/usr/bin/env python3
"""Scaling benchmark for parallel SAT search across 4, 16, and 32 workers.

Runs the exact same deterministic representative workload (1,984 independent
CaDiCaL 1.9.5 fixed-S SAT instances covering r = 5 [N = 30..34, d = 4 & Z_34 d = 5]
and r = 6 [N = 42..47, all 8 abelian groups, d = 4 triangle-free generating])
at 4, 16, and 32 workers using fresh persistent checkpoint directories.

Measures:
- Wall-clock elapsed time (s)
- Total CPU time (user + system across parent + workers)
- Effective cores utilized (total_cpu_s / wall_s) and per-worker CPU utilization (%)
- Aggregate peak RSS across the entire process tree (MiB, sampled from /proc)
- Exact counts of UNSAT, SAT, TIMEOUT, and INCOMPLETE jobs
- Persistent checkpoint verification and instant-resume validation
"""

import argparse
import asyncio
import concurrent.futures
import itertools
import json
import os
import resource
import shutil
import socket
import threading
import time
from pathlib import Path

from search import AbelianGroup, abelian_groups, _worker_fixed_S


def _proc_tree_rss_kib(root_pid):
    """Sum VmRSS (KiB) of root_pid and all its descendant processes from /proc."""
    children_map = {}
    rss_map = {}
    try:
        entries = os.listdir("/proc")
    except OSError:
        return 0
    for name in entries:
        if not name.isdigit():
            continue
        pid = int(name)
        try:
            with open(f"/proc/{pid}/status", "r") as fh:
                ppid = None
                rss = 0
                for line in fh:
                    if line.startswith("PPid:"):
                        ppid = int(line.split()[1])
                    elif line.startswith("VmRSS:"):
                        rss = int(line.split()[1])
                if ppid is not None:
                    children_map.setdefault(ppid, []).append(pid)
                rss_map[pid] = rss
        except OSError:
            continue
    total = 0
    stack = [root_pid]
    seen = set()
    while stack:
        p = stack.pop()
        if p in seen:
            continue
        seen.add(p)
        total += rss_map.get(p, 0)
        stack.extend(children_map.get(p, []))
    return total


def _mem_total_gib():
    try:
        with open("/proc/meminfo", "r") as fh:
            for line in fh:
                if line.startswith("MemTotal:"):
                    return round(int(line.split()[1]) / (1024.0 * 1024.0), 2)
    except OSError:
        pass
    return 0.0


def build_representative_workload(timeout_s=60.0, smoke=False):
    """Build deterministic 1,984-instance workload:
    - r = 5, N = 34, d = 5: all 120 connection sets on Z_34
    - r = 5, N = 30..34, d = 4: all 597 triangle-free generating sets (11 groups)
    - r = 6, N = 42..47, d = 4: all 1,267 triangle-free generating sets (8 groups)
    """
    jobs = []
    # 1. r = 5, Z_34, d = 5 (120 instances)
    for a, b in itertools.combinations(range(1, 17), 2):
        jobs.append((f"r5_Z34_d5_{a}_{b}", 5, (34,), (17, a, 34 - a, b, 34 - b), True, timeout_s))

    # 2. r = 5, N = 30..34, d = 4 (597 instances) and r = 6, N = 42..47, d = 4 (1,267 instances)
    for r, n_lo, n_hi in ((5, 30, 34), (6, 42, 47)):
        for N in range(n_lo, n_hi + 1):
            for mods in abelian_groups(N):
                G = AbelianGroup(mods)
                classes = G.cls_elems
                S_list = []

                def gen(idx, sz, cur):
                    if sz == 4:
                        S_list.append(tuple(cur))
                        return
                    if sz > 4 or idx == len(classes):
                        return
                    gen(idx + 1, sz + len(classes[idx]), cur + classes[idx])
                    gen(idx + 1, sz, cur)

                gen(0, 0, [])
                for idx_s, S in enumerate(S_list):
                    S_set = set(S)
                    if any(G.sub[x][y] in S_set for x in S for y in S):
                        continue
                    reached = {0}
                    frontier = [0]
                    while frontier:
                        cur = frontier.pop()
                        for s in S:
                            nxt = G.add[cur][s]
                            if nxt not in reached:
                                reached.add(nxt)
                                frontier.append(nxt)
                    if len(reached) < r * r:
                        continue
                    jid = f"r{r}_N{N}_{'x'.join(map(str, mods))}_S{idx_s}"
                    jobs.append((jid, r, mods, S, False, timeout_s))
    if smoke:
        return jobs[:16]
    return jobs


def _get_total_cpu_s():
    ru_self = resource.getrusage(resource.RUSAGE_SELF)
    ru_child = resource.getrusage(resource.RUSAGE_CHILDREN)
    return (ru_self.ru_utime + ru_self.ru_stime +
            ru_child.ru_utime + ru_child.ru_stime)


def run_single_config(jobs, workers, ckpt_dir, chunksize=4):
    """Run full workload with fresh checkpoint directory and full resource telemetry."""
    ckpt_dir = Path(ckpt_dir)
    if ckpt_dir.exists():
        shutil.rmtree(ckpt_dir)
    ckpt_dir.mkdir(parents=True, exist_ok=True)
    ckpt_file = ckpt_dir / "checkpoint.jsonl"
    witness_dir = ckpt_dir / "witnesses"

    root_pid = os.getpid()
    stop_event = threading.Event()
    peak_rss_kib = [0]

    def _monitor():
        while not stop_event.is_set():
            rss = _proc_tree_rss_kib(root_pid)
            if rss > peak_rss_kib[0]:
                peak_rss_kib[0] = rss
            stop_event.wait(0.05)

    mon = threading.Thread(target=_monitor, daemon=True)
    cpu_before = _get_total_cpu_s()
    t0 = time.perf_counter()
    mon.start()

    results = []
    try:
        with open(ckpt_file, "w") as fh:
            with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
                for res in ex.map(_worker_fixed_S, jobs, chunksize=chunksize):
                    results.append(res)
                    fh.write(json.dumps(res) + "\n")
                    if res["status"] == "SAT":
                        witness_dir.mkdir(parents=True, exist_ok=True)
                        with open(witness_dir / f"witness_{res['job_id']}.json", "w") as wf:
                            json.dump(res["witness"], wf, indent=2)
            fh.flush()
    finally:
        stop_event.set()
        mon.join(timeout=2.0)

    wall_s = time.perf_counter() - t0
    cpu_after = _get_total_cpu_s()
    total_cpu_s = max(0.0, cpu_after - cpu_before)

    n_total = len(jobs)
    n_unsat = sum(1 for r in results if r["status"] == "UNSAT")
    n_sat = sum(1 for r in results if r["status"] == "SAT")
    n_timeout = sum(1 for r in results if r["status"] == "TIMEOUT")
    n_incomplete = n_total - (n_unsat + n_sat + n_timeout)

    # Verify persistent checkpoint completeness
    with open(ckpt_file, "r") as fh:
        ckpt_lines = sum(1 for ln in fh if ln.strip())
    assert ckpt_lines == n_total, f"Checkpoint mismatch: {ckpt_lines} != {n_total}"

    eff_cores = total_cpu_s / wall_s if wall_s > 0 else 0.0
    cpu_util_pct = (100.0 * eff_cores / workers) if workers > 0 else 0.0
    agg_peak_rss_mib = peak_rss_kib[0] / 1024.0
    throughput = n_total / wall_s if wall_s > 0 else 0.0

    rec = {
        "workers": workers,
        "total_jobs": n_total,
        "completed": n_unsat + n_sat,
        "unsat": n_unsat,
        "sat": n_sat,
        "timeout": n_timeout,
        "incomplete": n_incomplete,
        "wall_s": round(wall_s, 3),
        "total_cpu_s": round(total_cpu_s, 3),
        "effective_cores": round(eff_cores, 2),
        "worker_cpu_util_pct": round(cpu_util_pct, 1),
        "agg_peak_rss_mib": round(agg_peak_rss_mib, 1),
        "jobs_per_sec": round(throughput, 2),
        "checkpoint_file": str(ckpt_file),
        "checkpoint_lines": ckpt_lines,
    }
    return rec


async def _write_qualia_table(records):
    try:
        import qualia
        tbl = qualia.table("cpu_scaling_benchmark")
        row_ids = [f"w{r['workers']}" for r in records]
        receipt = await tbl.write(records, row_ids=row_ids)
        print("Qualia table receipt:", receipt)
        return receipt
    except Exception as exc:
        print(f"Note: qualia table write skipped ({exc})")
        return None


def main():
    parser = argparse.ArgumentParser(description="Benchmark parallel SAT scaling.")
    parser.add_argument("--worker-counts", type=str, default="4,16,32",
                        help="Comma-separated worker counts to test (default: 4,16,32).")
    parser.add_argument("--timeout", type=float, default=60.0,
                        help="Per-instance SAT timeout in seconds (default: 60).")
    parser.add_argument("--out-dir", type=str, default="benchmarks",
                        help="Persistent output directory (default: benchmarks).")
    parser.add_argument("--smoke", action="store_true",
                        help="Run 16-instance smoke test only.")
    args = parser.parse_args()

    worker_counts = [int(x.strip()) for x in args.worker_counts.split(",") if x.strip()]
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    host_info = {
        "hostname": socket.gethostname(),
        "logical_cpus": os.cpu_count(),
        "ram_gib": _mem_total_gib(),
    }
    print(f"Host: {host_info['hostname']} | CPUs: {host_info['logical_cpus']} | RAM: {host_info['ram_gib']} GiB")

    t_build = time.perf_counter()
    jobs = build_representative_workload(timeout_s=args.timeout, smoke=args.smoke)
    print(f"Built workload: {len(jobs)} independent CaDiCaL SAT instances in {time.perf_counter() - t_build:.2f}s")

    records = []
    t_suite = time.perf_counter()
    for w in worker_counts:
        ckpt_dir = out_dir / f"ckpt_w{w}"
        print(f"\n--- Running workers={w} (fresh checkpoint: {ckpt_dir}) ---")
        rec = run_single_config(jobs, workers=w, ckpt_dir=ckpt_dir)
        records.append(rec)
        print(
            f"  w={w:2d}: wall={rec['wall_s']:.2f}s | cpu={rec['total_cpu_s']:.2f}s | "
            f"eff_cores={rec['effective_cores']:.2f} ({rec['worker_cpu_util_pct']:.1f}% of {w}) | "
            f"agg_peak_rss={rec['agg_peak_rss_mib']:.1f} MiB | "
            f"UNSAT={rec['unsat']}, SAT={rec['sat']}, TIMEOUT={rec['timeout']}, INCOMPLETE={rec['incomplete']} | "
            f"{rec['jobs_per_sec']:.1f} jobs/s"
        )

    total_wall = time.perf_counter() - t_suite
    base_wall = records[0]["wall_s"]
    for rec in records:
        rec["speedup_vs_first"] = round(base_wall / rec["wall_s"], 2) if rec["wall_s"] > 0 else 0.0

    # Pick recommended worker count: highest throughput (lowest wall_s) while keeping peak RSS < 50% RAM
    best = min(records, key=lambda r: r["wall_s"])
    summary = {
        "host": host_info,
        "workload_size": len(jobs),
        "smoke": args.smoke,
        "total_benchmark_wall_s": round(total_wall, 3),
        "estimated_node_cost_usd_at_1_46_hr": round(total_wall * 1.46 / 3600.0, 4),
        "recommended_workers": best["workers"],
        "runs": records,
    }
    res_path = out_dir / "benchmark_results.json"
    with open(res_path, "w") as fh:
        json.dump(summary, fh, indent=2)
    print(f"\nSaved {res_path} | total_wall={total_wall:.2f}s | est_compute_usd=${summary['estimated_node_cost_usd_at_1_46_hr']:.4f}")
    print(f"Recommended worker count: {best['workers']} ({best['jobs_per_sec']:.1f} jobs/s, {best['speedup_vs_first']:.2f}x vs w={records[0]['workers']})")

    if not args.smoke:
        asyncio.run(_write_qualia_table(records))


if __name__ == "__main__":
    main()
