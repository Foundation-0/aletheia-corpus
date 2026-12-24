# SOP-25/27 Why-Peel + Exact-Q SOS-2SAT Bridge Verification: Strike 3b (Chirality Obstruction & Monotone Equilibrium)

You are an independent adversarial auditor running **SOP-25/27 Why-Peel (T1–T4 Sieve)** + **Exact-`Q` Bare-Form Transfer Check** on:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3b_chirality_and_eq/`
- Reference exact-`Q` PSD/SOS dual verifier (read-only): `quotient-lp-bounds#29` (`scratch/sprint_dec24/strike5_psd_corr_completion/`)

Do NOT edit existing Strike 3b result/verdict files and do NOT launch GPU jobs (CPU exact `fractions.Fraction` verification only).

## Three Questions to Peel to T1–T4 Bedrock
1. **Wall 2 (Cold-Start Non-Abelian Optimization Wall in `strike3b_chirality_and_eq/`):**
   - Wall 1 (`S_5 ⊄ SO(4)` exact chirality obstruction: oracle init gets `44/2048` vs `2048/2048` on all 5 unobstructed cells) is proven bedrock (`T4`).
   - **Peel Wall 2:** Why did cold-start optimization fail even on unobstructed `A_5 -> SO(5)` and `S_5 -> O(4)/SO(5)` while `A_5 -> SO(4)` broke through on seed 43 (`2043/2048` at `4x` OOD `L=64`) with `sigma=0.12` squared-Cayley? Inspect the exact parameterization, initialization scale `sigma`, Cayley map, loss landscape, and extra null-space / gauge directions in `SO(5)` vs `SO(4)` (`file:line`). Classify into T1 (init/LR/symmetry breaking) vs T2 (Lie-group parameterization / Cayley chart singularity at `-I`) vs T3/T4 (genuine non-convex conjugacy basin width).
2. **Monotone Equilibrium (`hard.py` / `equilibrium.py`):**
   - Peel the FP32 `N=64` path strictness failure (subnormal/logit underflow vs FP64 `512/512` exactness) — exact `file:line`, threshold value, and minimal FP32-safe stabilization (e.g., log-domain / clamping / FP64 accumulator).
   - Verify the repeated LU factorization bottleneck flagged at `equilibrium.py:44-50` and compute the exact speedup factor from caching the factorization once per batch/iteration.
3. **Exact-`Q` Verification of the `kaizen-delta` Bare-Form Convergence (Direction 5 SOS Duals <-> Signed 2-SAT UNSAT Certificates):**
   - Write a small standalone exact-`fractions.Fraction` check (save under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3b_chirality_and_eq/verify_sos_2sat_bridge.py` and run via `python3 -I -B`) verifying that a PSD dual matrix `Z >= 0` (from `quotient-lp-bounds#29` Direction 5) transfers UNCHANGED to signed 2-SAT implication/frustration graphs (`I + H`) as an exact algebraic UNSAT proof + quantitative lower bound on unsatisfied clauses:
     `#viol >= (-<Z, I + H>)^2 / (8 ||Z_off||_F^2)` (verify exact constants and test on `C_4`, `C_5`, `K_{3,3} \ M` at `r=3/5`, AND >=3 UNSAT signed 2-SAT instances matching `hard.py`'s encoding — including checking whether the constant `8` is tight or needs tightening, and testing >=3 planted fault instances where the bound is violated if `Z` is not PSD or `H` is satisfiable!).

## Deliverable
Write ONE compact, evidence-backed Markdown report (`<=110` lines, exact `file:line` citations, explicit T1–T4 table, exact-`Q` verification receipt for `verify_sos_2sat_bridge.py`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3b_chirality_and_eq/SOP27_WHY_PEEL_STRIKE3B.md`
