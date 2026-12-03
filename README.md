# Resolution of the Fokam Souop–Bitjoka Grid Conjecture (Problem 6)

**Status: PROVED AND LEAN VERIFIED**

This repository contains a complete mathematical proof, a zero-`sorry` Lean 4 formalization (`GridConjecture.lean`), an independent standard-library Python verifier (`verify.py`), and a parallel CaDiCaL SAT computational search suite (`search.py`) resolving **Problem 6 of Section 9** of:

> Rigobert Fokam Souop and Laurent Bitjoka, *"Minimum abelian Cayley hosts: complete multipartite graphs, double stars, and a lower bound for the tree problem of Babai and Sós"*, arXiv:2611.38607v1 (November 28, 2026).

## Main Result

For every integer $r \ge 3$, the minimum cardinality $\eta(P_r \square P_r)$ of a finite abelian group $\Gamma$ admitting an inverse-closed connection set $S \subseteq \Gamma \setminus \{0\}$ such that the Cayley graph $\mathrm{Cay}(\Gamma, S)$ contains the $r \times r$ grid graph $P_r \square P_r$ as an induced subgraph is exactly:

$$\eta(P_r \square P_r) = r(r + 2).$$

In `GridConjecture.lean`, this is formalized and machine-verified over all genuine finite abelian groups (`[AddCommGroup Γ] [Fintype Γ]`) without restricting to cyclic groups or affine embeddings:

```lean
theorem fokam_souop_bitjoka_grid_conjecture (r : ℕ) (hr : 3 ≤ r) :
    HasAbelianCayleyHost r (r * (r + 2)) ∧ ∀ N < r * (r + 2), ¬HasAbelianCayleyHost r N
```

Axiom audit (`#print axioms GridConjecture.fokam_souop_bitjoka_grid_conjecture`):
```
'GridConjecture.fokam_souop_bitjoka_grid_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide` / `Lean.ofReduceBool`.

## Repository Structure

| File | Description |
|:-----|:------------|
| `GridConjecture.lean` | Complete Lean 4 formal proof of Problem 6 for all $r \ge 3$ (Mathlib4 `v4.36.0`) |
| `lean-toolchain` | Pinned Lean toolchain (`leanprover/lean4:v4.36.0`) |
| `lakefile.toml` | Lake project configuration targeting `GridConjecture` |
| `lake-manifest.json` | Pinned Mathlib4 and dependency commits |
| `RESEARCH_REPORT.md` | Full human-readable mathematical proof, discovery methodology, and correspondence audit |
| `verify.py` | Independent exact-arithmetic verifier using only the Python standard library |
| `search.py` | Exhaustive HNF affine lattice search and parallel CaDiCaL 1.9.5 SAT suite |
| `SEARCH_LOG.md` | Complete record of searches, timings, parallel benchmarks, and novelty checks |
| `VERIFICATION_LOG.txt` | Verbatim outputs and exit codes from `verify.py`, `search.py`, and Lean 4 compilation |

## Dependencies

- **Python verifier (`verify.py`)**: Python 3 standard library only (no third-party packages).
- **SAT search suite (`search.py`)**: Python 3 + `python-sat` (tested with CaDiCaL 1.9.5 via `pysat.solvers.Cadical195`).
- **Lean 4 formalization (`GridConjecture.lean`)**: `elan` + Lean `v4.36.0` + Mathlib4 (`v4.36.0`).

## Exact Reproduction Commands

### 1. Independent Python Verification (stdlib only, < 1 s)
```bash
python3 verify.py
```

### 2. Exhaustive Affine + Parallel SAT Search Suite
```bash
python3 search.py --workers 4
```
Optional flags: `--timeout <seconds>`, `--checkpoint <file.jsonl>`, `--r-max-affine <int>`.

### 3. Lean 4 Formal Verification
```bash
lake exe cache get
lake env lean GridConjecture.lean
```

## Verification Status

- `python3 verify.py`: **PASS** (exit code 0) — Proposition 4.4 witnesses verified for $r = 3, \dots, 20$; 6 adversarial mutations rejected; Erdős–Kelly degree classification verified for $r = 3, \dots, 200$; all 93 connection sets for $r = 3, N \le 14$ and all 120 degree-5 sets on $\mathbb{Z}_{34}$ refuted; packing set $K_r$ verified for $r = 3, \dots, 100$.
- `python3 search.py --workers 4`: **PASS** (exit code 0, 0 timeouts, 0 counterexamples) — 11.33 s wall clock across 4 workers (3.6× speedup, 60.9 MiB peak RSS).
- `lake env lean GridConjecture.lean`: **PASS** (exit code 0, zero warnings, zero errors) — `#print axioms` reports strictly `[propext, Classical.choice, Quot.sound]`.
