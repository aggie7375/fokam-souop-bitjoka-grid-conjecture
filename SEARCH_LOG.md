# Search Log: Fokam Souop–Bitjoka Grid Conjecture (Problem 6)

This log documents all computational searches, algebraic checks, exact SAT runs, solver versions, timings, and outcomes executed during the investigation of Problem 6 of Rigobert Fokam Souop and Laurent Bitjoka, *"Minimum abelian Cayley hosts: complete multipartite graphs, double stars, and a lower bound for the tree problem of Babai and Sós"* (arXiv:2611.38607v1, November 28, 2026).

## Environment and Software

- **Primary workspace hardware**: 4-vCPU Linux workspace, 15.61 GiB RAM (CPU-only; no GPU required).
- **Dedicated scaling benchmark node**: `cpu-32c128g` (`d9ecddaa08b141cda26eff284c83b2d4`), 32 logical CPUs, 119.19 GiB RAM (128 GB nominal), `$1.46/hr`.
- **Python**: Python 3 (`/opt/userenv/.venv/bin/python3`).
- **SAT solver**: CaDiCaL 1.9.5 (`pysat.solvers.Cadical195`) via `python-sat`, with Sinz sequential-counter cardinality encoding (`pysat.card.EncType.seqcounter`).
- **Lean formalization environment**: `elan 4.5.0`, Lean `leanprover/lean4:v4.36.0`, Mathlib4 `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

## Novelty Verification

Web searches conducted on December 2, 2026 checked:
- `https://arxiv.org/abs/2611.38607` (posted Nov 28, 2026, v1; Problem 6 open for every $r \ge 5$).
- `https://arxiv.org/abs/2611.38617` (companion paper, posted Nov 28, 2026, v1).
- `https://github.com/the-omega-institute/trureturing` and `https://the-omega-institute.github.io/trureturing-mdbook/open-problems.html`: found resolutions/preregistrations for Fokam Souop–Bitjoka Problem 1 (double-star arithmetic identity, issue #37652), complete multipartite Cayley hosts, double star $D_{q,q}$ (arXiv:2609.01486 Conjecture 27, issue #13387), and odd-cycle binary isometric embeddings (issue #38111), with **no** mention or resolution of Problem 6 / grid Cayley hosts.
- Related papers by Fokam Souop and Bitjoka (`2607.07920`, `2607.07939`, `2608.30894`, `2609.01486`, `2609.01523`) do not resolve Problem 6.

## Phase 1: Erdős–Kelly Degree Analysis and Independent Verifier (`verify.py`)

Exact arithmetic over $3 \le r \le 200$ and $r^2 + r \le N \le r^2 + 2r - 1$ (confirmed algebraically for all $r \ge 3$ by $d \le 4 + \frac{4}{r-1}$ and parity $2 \mid Nd$):
- For $r = 4$ and every $r \ge 6$: $d = 4$ is the **only** admissible host degree strictly below $r(r+2)$.
- Only three $(r, N, d)$ triples strictly below $r(r+2)$ admit $d > 4$:
  1. $(r, N, d) = (3, 14, 5)$ (non-tight, $t = 5$, $\sigma_5 = 21 < 25$)
  2. $(r, N, d) = (3, 14, 6)$ (tight, $t = 5$, $\sigma_6 = 30 = td$, complement $W$ independent of size 5)
  3. $(r, N, d) = (5, 34, 5)$ (tight, $t = 9$, $\sigma_5 = 45 = td$, complement $W$ independent of size 9)

Proposition 4.4 witnesses ($f(i, j) = i + (r+1)j \pmod{r(r+2)}$, $S = \{\pm 1, \pm (r+1)\}$) were independently verified for all $r = 3, \dots, 20$ on every unordered vertex pair, and 6 adversarial mutations were rejected by `verify.py`.

## Phase 2: Strategy A — Exhaustive Affine Lattice Search (`search.py`)

Enumerated all 2D sublattices $L \subset \mathbb{Z}^2$ in Hermite Normal Form $\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}$ ($ad = N$, $0 \le b < a$) avoiding $B_r \setminus \{(0,0)\} = [-r, r]^2 \setminus \{(0,0), (\pm r, \pm r)\}$ for $3 \le r \le 10$ and $r^2 + r \le N \le r^2 + 2r$:

| $r$ | Tested $N < r(r+2)$ | Valid lattices below $r(r+2)$ | Valid lattices at $N = r(r+2)$ | Runtime (s) |
|----:|--------------------:|------------------------------:|-------------------------------:|------------:|
| 3 | 12–14 | 0 | 2 | 0.000 |
| 4 | 20–23 | 0 | 2 | 0.000 |
| 5 | 30–34 | 0 | 2 | 0.000 |
| 6 | 42–47 | 0 | 2 | 0.000 |
| 7 | 56–62 | 0 | 2 | 0.001 |
| 8 | 72–79 | 0 | 2 | 0.001 |
| 9 | 90–98 | 0 | 2 | 0.002 |
| 10 | 110–119 | 0 | 2 | 0.002 |

This motivated and confirmed the general lattice packing proof using $K_r = ([0, r-1] \times [0, r]) \cup (\{r\} \times [1, r-1])$ of size $r^2 + 2r - 1$ and the non-divisibility $(r^2 + 2r - 1) \nmid 2r^2$.

## Phase 3: Strategy B — Complete SAT Searches (`search.py`)

### B1. Complete SAT reproduction for $r = 3$, $N = 12, \dots, 15$
Unrestricted degree SAT encoding with translation symmetry breaking $f(1,1) = 0$:

| $N$ | Group $\Gamma$ | Outcome | Time (s) |
|----:|:---------------|:--------|---------:|
| 12 | $\mathbb{Z}_{12}$ | UNSAT | 0.020 |
| 12 | $\mathbb{Z}_2 \times \mathbb{Z}_6$ | UNSAT | 0.017 |
| 13 | $\mathbb{Z}_{13}$ | UNSAT | 0.025 |
| 14 | $\mathbb{Z}_{14}$ | UNSAT | 0.040 |
| 15 | $\mathbb{Z}_{15}$ | SAT | 0.010 |

### B2. Exhaustive SAT search for $r = 5$, $N = 34$, $d = 5$ ($\Gamma = \mathbb{Z}_{34}$)
- There is a unique abelian group of order $34 = 2 \cdot 17$, namely $\mathbb{Z}_{34}$.
- All $\binom{16}{2} = 120$ inverse-closed connection sets of size $5$ (containing the unique involution $17$ and two non-involution inverse pairs) fall into $16$ $\mathrm{Aut}(\mathbb{Z}_{34})$-isomorphism classes.
- Fixed-$S$ SAT encoding with translation symmetry breaking $f(2,2) = 0$ and the tightness clause ($W$ independent) solved all **120/120** instances: **100% UNSAT** in 6.06s total (~0.02–0.05s per instance).
- **Structural diagnosis** (now independently verified in `verify.py` and formalized in `GridConjecture.lean`):
  - For **14 of the 16** isomorphism classes (104 of 120 sets), $17 \notin S_4 + S_4 + S_4$, yielding a direct band-parity proof ($10 \mid 16$, equivalently $5 \mid 8$, contradiction).
  - For the remaining **2 of the 16** isomorphism classes (`S = {1, 8, 17, 26, 33}` and `S = {1, 9, 17, 25, 33}`, 16 of 120 sets), both satisfy the unique relation $\tau = 2a + b$ up to sign/swap, and fail even at a single $3 \times 3$ subgrid ($P_3 \square P_3$) around an interior vertex.

### B3. Exhaustive degree-4 fixed-$S$ SAT verification for $r = 5$, $N = 30, \dots, 34$
Independent computational sanity check of the structural $d = 4$ rigidity proof across all 11 finite abelian groups of orders 30 through 34 (35,211 total degree-4 connection sets; filtering by the exact necessary conditions that $\mathrm{Cay}(\Gamma, S)$ is triangle-free and $|\langle S \rangle| \ge 25$ leaves 597 instances, all solved by CaDiCaL):

| $N$ | Group $\Gamma$ | Total deg-4 $S$ | Triangle-free generating $S$ | Outcome |
|----:|:---------------|----------------:|-----------------------------:|:--------|
| 30 | $\mathbb{Z}_{30}$ | 91 | 54 | ALL UNSAT |
| 31 | $\mathbb{Z}_{31}$ | 105 | 90 | ALL UNSAT |
| 32 | $\mathbb{Z}_{32}$ | 105 | 76 | ALL UNSAT |
| 32 | $\mathbb{Z}_2 \times \mathbb{Z}_{16}$ | 133 | 64 | ALL UNSAT |
| 32 | $\mathbb{Z}_4 \times \mathbb{Z}_8$ | 133 | 48 | ALL UNSAT |
| 32 | $\mathbb{Z}_2^2 \times \mathbb{Z}_8$ | 353 | 96 | ALL UNSAT |
| 32 | $\mathbb{Z}_2 \times \mathbb{Z}_4^2$ | 353 | 0 | ALL UNSAT |
| 32 | $\mathbb{Z}_2^3 \times \mathbb{Z}_4$ | 2,233 | 0 | ALL UNSAT |
| 32 | $\mathbb{Z}_2^5$ | 31,465 | 0 | ALL UNSAT |
| 33 | $\mathbb{Z}_{33}$ | 120 | 85 | ALL UNSAT |
| 34 | $\mathbb{Z}_{34}$ | 120 | 84 | ALL UNSAT |
| **Total** | **11 groups** | **35,211** | **597** | **ALL UNSAT (25.32s)** |

## Failed / Abandoned Approaches

- **Maximal-clique enumeration on complement graphs** (exploratory prototype, later removed during cleanup): Attempted to enumerate all independent sets of size 9 in $\mathrm{Cay}(\mathbb{Z}_{34}, S)$ via `networkx.find_cliques` on the 28-regular complement graph. Interrupted after 72s and replaced with CaDiCaL SAT solving (2.67s wall across 4 workers for all 120 sets) and subsequently superseded completely by the algebraic proof.
- **Full `import Mathlib` in Lean 4**: Loading all ~9,117 Mathlib modules over network storage was slow; switched to targeted imports (`Mathlib.Data.ZMod.Basic`, `Mathlib.GroupTheory.OrderOfElement`, etc.) and relocated the `.lake` cache to local disk for rapid iteration.

## Parallel Compute Optimization and Resource Accounting

`search.py` was upgraded with multiprocessing parallelism (`--workers`), per-instance wall-clock timeouts (`--timeout`) that strictly separate `SAT`, `UNSAT`, and `TIMEOUT` without ever treating timeouts as UNSAT, persistent JSONL checkpointing (`--checkpoint`), automatic independent stdlib verification (`verify.verify_embedding`) and JSON witness auto-save on any SAT model, and CPU/RAM benchmarking:
- **4-vCPU parallel benchmark (`python3 search.py --workers 4`)**:
  - Strategy B2 ($r=5, N=34, d=5$, 120 instances): `2.67s` wall (vs `6.06s` serial) — 120/120 UNSAT, 0 timeouts.
  - Strategy B3 ($r=5, N=30\text{--}34, d=4$, 597 instances across all 11 abelian groups): `8.52s` wall (vs `25.32s` serial) — 597/597 UNSAT, 0 timeouts.
  - Combined benchmark: `11.33s` wall clock, `40.63s` total CPU time (`3.6×` speedup on 4 vCPUs), `60.9 MiB` peak RSS.
- **Dedicated 32-vCPU / 128 GB compute node (`cpu-32c128g`, `d9ecddaa08b141cda26eff284c83b2d4`, 32 logical CPUs, 119.19 GiB RAM, `$1.46/hr`)**:
  Executed `python3 benchmark_cpu.py --worker-counts 4,16,32 --out-dir benchmarks` on an identical 1,984-instance representative workload (all 717 $r = 5$ instances [$N = 30\text{--}34, d = 4$ + $\mathbb{Z}_{34}, d = 5$] plus all 1,267 $r = 6$ instances [$N = 42\text{--}47$, all 8 abelian groups, $d = 4$ triangle-free generating]) with fresh persistent checkpoint directories (`benchmarks/ckpt_w4/`, `benchmarks/ckpt_w16/`, `benchmarks/ckpt_w32/`):

  | Workers | Total Jobs | UNSAT | SAT | TIMEOUT / INCOMPLETE | Wall Time (s) | Total CPU (s) | Effective Cores | Worker CPU Util (%) | Aggregate Peak RSS (MiB) | Throughput (jobs/s) | Speedup vs 4w |
  |--------:|-----------:|------:|----:|---------------------:|--------------:|--------------:|----------------:|--------------------:|-------------------------:|--------------------:|--------------:|
  | 4 | 1,984 | 1,984 | 0 | 0 / 0 | 43.11 | 168.77 | 3.91 | 97.9% | 289.7 | 46.0 | 1.00× |
  | 16 | 1,984 | 1,984 | 0 | 0 / 0 | 13.94 | 211.48 | 15.17 | 94.8% | 996.5 | 142.3 | 3.09× |
  | 32 | 1,984 | 1,984 | 0 | 0 / 0 | 10.94 | 315.08 | 28.81 | 90.0% | 1,923.3 | 181.4 | 3.94× |

  - **Hardware scaling diagnosis & recommendation**: Per-instance CPU time rises modestly from 16 to 32 workers (211.48 s → 315.08 s) due to SMT/hyperthreading on 16 physical / 32 logical cores, yet **32 workers** delivers the fastest wall-clock time (**10.94 s**, **181.4 jobs/s**, 27% faster than 16 workers and 3.94× faster than 4 workers) while consuming only **1.88 GiB (1.6%)** of the 119.19 GiB available RAM (~60 MiB/worker). **Recommended worker count on `cpu-32c128g`: 32 workers** for minimum wall-clock time (or 16 workers if optimizing per-core CPU efficiency at 94.8% on heavier per-worker memory loads).
  - **Compute spend**: Total benchmark wall time was **68.02 s** (**$0.0276** active compute at `$1.46/hr`, <$0.40 total including automatic idle-out; covered by existing promotional/weekly compute budget with zero additional credits purchased). All 1,267 $r = 6, N \in [42, 47]$ degree-4 generating triangle-free instances were also exhaustively confirmed 100% UNSAT.

## Outcome

**Status: PROVED AND LEAN VERIFIED**

All searches found **zero counterexamples** and **zero timeouts**, and the structural obstructions discovered during Phase 2 and Phase 3 yielded a **complete general mathematical proof** of $\eta(P_r \square P_r) = r(r+2)$ for every $r \ge 3$, formally verified in Lean 4 (`GridConjecture.lean`, Mathlib4 `v4.36.0`) with zero `sorry`, zero warnings, zero `native_decide`, and axiom set strictly `[propext, Classical.choice, Quot.sound]`.
