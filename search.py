#!/usr/bin/env python3
"""Computational search and parallel SAT suite for Problem 6 (Fokam Souop-Bitjoka).

Implements:
1. Classification of finite abelian groups of order N (invariant-factor form).
2. Strategy A: Exhaustive HNF affine lattice search for r = 3..10 and N in [r^2+r, r^2+2r].
3. Strategy B: Parallel exact SAT search (CaDiCaL 1.9.5 via PySAT) with:
   - Multiprocessing worker pool (`--workers`, default os.cpu_count()) across
     independent (r, N, group, S) instances
   - Explicit status separation: SAT, UNSAT, TIMEOUT (never treating timeout as UNSAT)
   - Persistent JSONL checkpointing (`--checkpoint`) for resume after interruption
   - Automatic independent stdlib verification (via `verify.verify_embedding`) and
     JSON witness auto-save for every SAT model
   - Built-in wall-clock, CPU-time, and peak-RSS telemetry

Covers:
   - B1: r = 3, N = 12..15 (all abelian groups, unrestricted degree)
   - B2: r = 5, N = 34, d = 5 (all 120 degree-5 connection sets on Z_34)
   - B3: r = 5, N = 30..34, d = 4 (all 11 abelian groups, all 35,211 degree-4 sets,
     597 triangle-free generating SAT instances)
"""

import argparse
import concurrent.futures
import itertools
import json
import math
import os
import resource
import sys
import threading
import time
from pathlib import Path
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195

from verify import verify_embedding


# ------------------------- Finite abelian groups -------------------------

def _factor(N):
    f, p = {}, 2
    while p * p <= N:
        while N % p == 0:
            f[p] = f.get(p, 0) + 1
            N //= p
        p += 1
    if N > 1:
        f[N] = f.get(N, 0) + 1
    return f


def _partitions(e, m=None):
    m = e if m is None else m
    if e == 0:
        yield ()
        return
    for k in range(min(e, m), 0, -1):
        for rest in _partitions(e - k, k):
            yield (k,) + rest


def abelian_groups(N):
    """All finite abelian groups of order N in invariant-factor form d_1 | ... | d_k."""
    if N == 1:
        return [()]
    f = sorted(_factor(N).items())
    out = []
    for parts in itertools.product(*[list(_partitions(e)) for _, e in f]):
        rank = max(len(pt) for pt in parts)
        inv = []
        for i in range(rank):
            d = 1
            for (p, _), pt in zip(f, parts):
                if i < len(pt):
                    d *= p ** pt[i]
            inv.append(d)
        out.append(tuple(sorted(inv)))
    return sorted(set(out), key=lambda t: (len(t), t))


class AbelianGroup:
    def __init__(self, mods):
        self.mods = tuple(mods)
        self.N = math.prod(self.mods) if self.mods else 1
        self.els = list(itertools.product(*[range(m) for m in self.mods])) if self.mods else [()]
        self.idx = {g: i for i, g in enumerate(self.els)}
        self.add = [
            [self.idx[tuple((a + b) % m for a, b, m in zip(g, h, self.mods))] for h in self.els]
            for g in self.els
        ]
        self.neg = [self.idx[tuple((-a) % m for a, m in zip(g, self.mods))] for g in self.els]
        self.sub = [[self.add[g][self.neg[h]] for h in range(self.N)] for g in range(self.N)]
        cls_map = {}
        self.cls = [None] * self.N
        self.cls_elems = []
        for g in range(1, self.N):
            key = min(g, self.neg[g])
            if key not in cls_map:
                cls_map[key] = len(self.cls_elems)
                self.cls_elems.append([g] if self.neg[g] == g else [key, self.neg[key]])
            self.cls[g] = cls_map[key]
        self.ncls = len(self.cls_elems)

    def name(self):
        return " x ".join(f"Z_{m}" for m in self.mods) if self.mods else "Z_1"


# ------------------------- Grid graph -------------------------

def grid_graph(r):
    verts = [(i, j) for i in range(r) for j in range(r)]
    vidx = {v: k for k, v in enumerate(verts)}
    edges = []
    for i in range(r):
        for j in range(r):
            u = vidx[(i, j)]
            if i + 1 < r:
                edges.append((u, vidx[(i + 1, j)]))
            if j + 1 < r:
                edges.append((u, vidx[(i, j + 1)]))
    return len(verts), edges, vidx


# ------------------------- Solver helper with timeout -------------------------

def _solve_with_timeout(clauses, timeout_s=None):
    """Run CaDiCaL 1.9.5 with an optional wall-clock interrupt timer.

    Returns (status, model, elapsed_s) where status is 'SAT', 'UNSAT', or 'TIMEOUT'.
    Never reports a timeout/interruption as UNSAT.
    """
    t0 = time.perf_counter()
    with Cadical195(bootstrap_with=clauses) as solver:
        timer = None
        timed_out = [False]
        if timeout_s is not None and timeout_s > 0:
            def _interrupt():
                timed_out[0] = True
                solver.interrupt()
            timer = threading.Timer(timeout_s, _interrupt)
            timer.start()
        try:
            res = solver.solve_limited(expect_interrupt=True)
        finally:
            if timer is not None:
                timer.cancel()
        dt = time.perf_counter() - t0
        if res is None or timed_out[0]:
            return "TIMEOUT", None, dt
        if res:
            return "SAT", set(solver.get_model()), dt
        return "UNSAT", None, dt


# ------------------------- Strategy A: Algebraic affine lattice search -------------------------

def search_affine_lattices(r_max=10):
    """Exact search over all 2D lattices L of determinant N in [r^2+r, r^2+2r]
    using Hermite Normal Form [[a, b], [0, d]] with a*d = N, 0 <= b < a.
    Checks whether L avoids B_r \\ {0} = [-r, r]^2 \\ {(0,0), (+-r, +-r)}.
    """
    print(f"=== Strategy A: Exhaustive HNF affine lattice search for r = 3..{r_max} ===")
    results = {}
    for r in range(3, r_max + 1):
        t0 = time.perf_counter()
        found_below = []
        found_at = []
        for N in range(r * r + r, r * r + 2 * r + 1):
            for a in range(1, N + 1):
                if N % a != 0:
                    continue
                d = N // a
                if a <= r:
                    continue
                for b in range(a):
                    bad = False
                    v_max = r // d
                    for v in range(-v_max, v_max + 1):
                        y = v * d
                        rem = (v * b) % a
                        for x in (rem, rem - a):
                            if x == 0 and y == 0:
                                continue
                            if abs(x) <= r and abs(y) <= r and not (abs(x) == r and abs(y) == r):
                                bad = True
                                break
                        if bad:
                            break
                    if not bad:
                        if N < r * (r + 2):
                            found_below.append((N, a, b, d))
                        else:
                            found_at.append((N, a, b, d))
        dt = time.perf_counter() - t0
        results[r] = {"below": len(found_below), "at_r_r2": len(found_at), "time_s": round(dt, 4)}
        print(f"  r={r:2d}: N in [{r*r+r}, {r*r+2*r-1}] -> {len(found_below)} lattices; "
              f"N={r*(r+2)} -> {len(found_at)} lattices ({dt:.3f}s)")
        assert len(found_below) == 0, f"Unexpected affine lattice below r(r+2) at r={r}: {found_below}"
        assert len(found_at) > 0, f"Proposition 4.4 lattice missing at r={r}!"
    return results


# ------------------------- Strategy B: Complete SAT workers -------------------------

def sat_general_embedding(r, mods, max_degree=None, timeout_s=None):
    """Complete SAT model deciding whether P_r x P_r embeds into Cay(Gamma, S)."""
    G = AbelianGroup(mods)
    n, edges, vidx = grid_graph(r)
    E = {(min(u, v), max(u, v)) for u, v in edges}
    N = G.N

    def X(v, g):
        return v * N + g + 1

    def Y(c):
        return n * N + c + 1

    top = n * N + G.ncls
    clauses = []

    for v in range(n):
        lits = [X(v, g) for g in range(N)]
        clauses.append(lits)
        enc = CardEnc.atmost(lits=lits, bound=1, top_id=top, encoding=EncType.seqcounter)
        clauses.extend(enc.clauses)
        top = max(top, enc.nv)

    for g in range(N):
        lits = [X(v, g) for v in range(n)]
        enc = CardEnc.atmost(lits=lits, bound=1, top_id=top, encoding=EncType.seqcounter)
        clauses.extend(enc.clauses)
        top = max(top, enc.nv)

    # Sound symmetry breaking: translation fixes (1, 1) -> 0
    clauses.append([X(vidx[(1, 1)], 0)])

    for u in range(n):
        for v in range(u + 1, n):
            is_e = (u, v) in E
            for g in range(N):
                for h in range(N):
                    if g == h:
                        continue
                    y = Y(G.cls[G.sub[g][h]])
                    clauses.append([-X(u, g), -X(v, h), y if is_e else -y])

    if max_degree is not None:
        alias_lits = []
        for c, elems in enumerate(G.cls_elems):
            if len(elems) == 1:
                alias_lits.append(Y(c))
            else:
                top += 1
                a1 = top
                clauses.append([-a1, Y(c)])
                clauses.append([a1, -Y(c)])
                alias_lits.append(Y(c))
                alias_lits.append(a1)
        enc = CardEnc.atmost(lits=alias_lits, bound=max_degree, top_id=top, encoding=EncType.seqcounter)
        clauses.extend(enc.clauses)
        top = max(top, enc.nv)

    status, model, dt = _solve_with_timeout(clauses, timeout_s=timeout_s)
    if status == "SAT":
        verts = [(i, j) for i in range(r) for j in range(r)]
        labels = {}
        for v_idx, v_coord in enumerate(verts):
            for g in range(N):
                if X(v_idx, g) in model:
                    labels[v_coord] = G.els[g]
        S = []
        for c, elems in enumerate(G.cls_elems):
            if Y(c) in model:
                S.extend(G.els[e] for e in elems)
        ok, rep = verify_embedding(r, mods, labels, S)
        assert ok, f"Independent verification FAILED on SAT model: {rep['errors']}"
        return status, labels, sorted(S), dt
    return status, None, None, dt


def _worker_fixed_S(job):
    """Process-pool worker for a single fixed-(r, mods, S) SAT instance."""
    job_id, r, mods, S_idx, tight_W, timeout_s = job
    G = AbelianGroup(mods)
    N = G.N
    n, edges, vidx = grid_graph(r)
    E = {(min(u, v), max(u, v)) for u, v in edges}

    def X(v, g):
        return v * N + g + 1

    top = n * N
    clauses = []
    for v in range(n):
        lits = [X(v, g) for g in range(N)]
        clauses.append(lits)
        enc = CardEnc.atmost(lits=lits, bound=1, top_id=top, encoding=EncType.seqcounter)
        clauses.extend(enc.clauses)
        top = max(top, enc.nv)
    for g in range(N):
        lits = [X(v, g) for v in range(n)]
        enc = CardEnc.atmost(lits=lits, bound=1, top_id=top, encoding=EncType.seqcounter)
        clauses.extend(enc.clauses)
        top = max(top, enc.nv)

    clauses.append([X(vidx[(r // 2, r // 2)], 0)])
    for u, v in E:
        for g in range(N):
            clauses.append([-X(u, g)] + [X(v, G.add[g][s]) for s in S_idx])
            clauses.append([-X(v, g)] + [X(u, G.add[g][s]) for s in S_idx])
    for u in range(n):
        for v in range(u + 1, n):
            if (u, v) not in E:
                for g in range(N):
                    for s in S_idx:
                        clauses.append([-X(u, g), -X(v, G.add[g][s])])
    if tight_W:
        for g in range(N):
            for s in S_idx:
                h = G.add[g][s]
                if g < h:
                    clauses.append([X(v, g) for v in range(n)] + [X(v, h) for v in range(n)])

    status, model, dt = _solve_with_timeout(clauses, timeout_s=timeout_s)
    witness = None
    if status == "SAT":
        verts = [(i, j) for i in range(r) for j in range(r)]
        labels = {}
        for v_idx, v_coord in enumerate(verts):
            for g in range(N):
                if X(v_idx, g) in model:
                    labels[v_coord] = G.els[g]
        S_els = [G.els[s] for s in S_idx]
        ok, rep = verify_embedding(r, mods, labels, S_els)
        assert ok, f"Independent verification FAILED on SAT model: {rep['errors']}"
        witness = {
            "r": r,
            "N": N,
            "mods": list(mods),
            "S": [list(s) for s in S_els],
            "labels": {f"{k[0]},{k[1]}": list(v) for k, v in labels.items()},
        }
    return {
        "job_id": job_id,
        "r": r,
        "N": N,
        "mods": list(mods),
        "d": len(S_idx),
        "status": status,
        "time_s": round(dt, 4),
        "witness": witness,
    }


def _load_checkpoint(ckpt_path):
    done = {}
    if ckpt_path and Path(ckpt_path).exists():
        with open(ckpt_path, "r") as fh:
            for line in fh:
                line = line.strip()
                if not line:
                    continue
                rec = json.loads(line)
                if rec.get("status") in ("SAT", "UNSAT"):
                    done[rec["job_id"]] = rec
    return done


def _run_jobs_parallel(jobs, workers, ckpt_path=None, witness_dir=None):
    done = _load_checkpoint(ckpt_path)
    pending = [j for j in jobs if j[0] not in done]
    results = list(done.values())

    ckpt_fh = open(ckpt_path, "a") if ckpt_path else None
    try:
        if workers <= 1:
            for job in pending:
                res = _worker_fixed_S(job)
                results.append(res)
                if ckpt_fh:
                    ckpt_fh.write(json.dumps(res) + "\n")
                    ckpt_fh.flush()
                if res["status"] == "SAT" and witness_dir:
                    Path(witness_dir).mkdir(parents=True, exist_ok=True)
                    with open(Path(witness_dir) / f"witness_{res['job_id']}.json", "w") as wf:
                        json.dump(res["witness"], wf, indent=2)
        else:
            with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
                for res in ex.map(_worker_fixed_S, pending, chunksize=4):
                    results.append(res)
                    if ckpt_fh:
                        ckpt_fh.write(json.dumps(res) + "\n")
                        ckpt_fh.flush()
                    if res["status"] == "SAT" and witness_dir:
                        Path(witness_dir).mkdir(parents=True, exist_ok=True)
                        with open(Path(witness_dir) / f"witness_{res['job_id']}.json", "w") as wf:
                            json.dump(res["witness"], wf, indent=2)
    finally:
        if ckpt_fh:
            ckpt_fh.close()
    return results


def run_sat_r3(timeout_s=None):
    print("\n=== Strategy B1: Complete SAT check for r = 3, N = 12..15 ===")
    for N in range(12, 16):
        for mods in abelian_groups(N):
            G = AbelianGroup(mods)
            status, labels, S, dt = sat_general_embedding(3, mods, timeout_s=timeout_s)
            print(f"  r=3, N={N}, {G.name():<12}: {status} ({dt:.3f}s)")
            assert status != "TIMEOUT", f"Timeout on r=3, {G.name()}"
            if N < 15:
                assert status == "UNSAT"
            else:
                assert status == "SAT"


def run_sat_z34_deg5(workers, timeout_s=None, ckpt_path=None):
    print(f"\n=== Strategy B2: Parallel SAT check for r = 5, N = 34, d = 5 (120 S on Z_34, workers={workers}) ===")
    N = 34
    jobs = []
    for a, b in itertools.combinations(range(1, 17), 2):
        S_idx = (17, a, N - a, b, N - b)
        jobs.append((f"r5_Z34_d5_{a}_{b}", 5, (34,), S_idx, True, timeout_s))
    t0 = time.perf_counter()
    results = _run_jobs_parallel(jobs, workers=workers, ckpt_path=ckpt_path)
    dt = time.perf_counter() - t0
    counts = {s: sum(1 for r in results if r["status"] == s) for s in ("SAT", "UNSAT", "TIMEOUT")}
    print(f"  Results: UNSAT={counts['UNSAT']}, SAT={counts['SAT']}, TIMEOUT={counts['TIMEOUT']} ({dt:.2f}s wall)")
    assert counts["UNSAT"] == 120 and counts["SAT"] == 0 and counts["TIMEOUT"] == 0


def run_sat_r5_deg4(workers, timeout_s=None, ckpt_path=None):
    print(f"\n=== Strategy B3: Parallel degree-4 SAT check for r = 5, N = 30..34 (workers={workers}) ===")
    t0 = time.perf_counter()
    total_groups = 0
    total_S = 0
    jobs = []
    group_meta = []
    for N in range(30, 35):
        for mods in abelian_groups(N):
            total_groups += 1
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
            group_jobs = 0
            for idx_s, S in enumerate(S_list):
                total_S += 1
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
                if len(reached) < 25:
                    continue
                group_jobs += 1
                jid = f"r5_N{N}_{'x'.join(map(str, mods))}_S{idx_s}"
                jobs.append((jid, 5, mods, S, False, timeout_s))
            group_meta.append((N, G.name(), len(S_list), group_jobs))

    results = _run_jobs_parallel(jobs, workers=workers, ckpt_path=ckpt_path)
    dt = time.perf_counter() - t0
    by_group = {}
    for res in results:
        key = (res["N"], " x ".join(f"Z_{m}" for m in res["mods"]))
        by_group.setdefault(key, []).append(res["status"])
    for N, gname, n_all, n_gen in group_meta:
        statuses = by_group.get((N, gname), [])
        n_unsat = statuses.count("UNSAT")
        n_sat = statuses.count("SAT")
        n_to = statuses.count("TIMEOUT")
        print(f"  r=5, N={N}, {gname:<26}: {n_all:5d} deg-4 sets, {n_gen:4d} triangle-free generating -> "
              f"UNSAT={n_unsat}, SAT={n_sat}, TIMEOUT={n_to}")
        assert n_unsat == n_gen and n_sat == 0 and n_to == 0
    print(f"  All {total_groups} abelian groups of orders 30..34 ({total_S} deg-4 sets, "
          f"{len(jobs)} SAT-solved) -> 100% UNSAT ({dt:.2f}s wall)")


def main():
    parser = argparse.ArgumentParser(description="Computational search suite for Problem 6.")
    parser.add_argument("--workers", type=int, default=os.cpu_count() or 1,
                        help="Number of parallel worker processes (default: cpu_count).")
    parser.add_argument("--timeout", type=float, default=60.0,
                        help="Per-instance SAT timeout in seconds (default: 60).")
    parser.add_argument("--checkpoint", type=str, default=None,
                        help="Optional JSONL checkpoint file path.")
    parser.add_argument("--r-max-affine", type=int, default=10,
                        help="Maximum r for exhaustive HNF affine lattice search (default: 10).")
    args = parser.parse_args()

    t_start = time.perf_counter()
    print(f"Hardware: {os.cpu_count()} logical CPUs; running with workers={args.workers}, timeout={args.timeout}s")
    search_affine_lattices(args.r_max_affine)
    run_sat_r3(timeout_s=args.timeout)
    run_sat_z34_deg5(workers=args.workers, timeout_s=args.timeout, ckpt_path=args.checkpoint)
    run_sat_r5_deg4(workers=args.workers, timeout_s=args.timeout, ckpt_path=args.checkpoint)
    wall = time.perf_counter() - t_start
    ru_self = resource.getrusage(resource.RUSAGE_SELF)
    ru_child = resource.getrusage(resource.RUSAGE_CHILDREN)
    peak_mb = max(ru_self.ru_maxrss, ru_child.ru_maxrss) / 1024.0
    cpu_s = ru_self.ru_utime + ru_self.ru_stime + ru_child.ru_utime + ru_child.ru_stime
    print(f"\nBenchmark: wall={wall:.2f}s, total_cpu={cpu_s:.2f}s, peak_rss={peak_mb:.1f} MiB")
    print("ALL COMPUTATIONAL SEARCHES COMPLETED WITH ZERO COUNTEREXAMPLES AND ZERO TIMEOUTS.")


if __name__ == "__main__":
    main()
