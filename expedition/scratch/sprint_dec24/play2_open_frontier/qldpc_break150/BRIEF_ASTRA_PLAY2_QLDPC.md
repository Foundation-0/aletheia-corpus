# Brief: ASTRA_PLAY2_QLDPC_BREAK150 (Play 2 Rank 2 — Exact QLDPC w=8 Break-150 & w=6 Break-65 Non-Cofactor Search)

You are executing **Play 2 Wave 2 — Rank 2**: an exact-verified Quantum LDPC (`CSS`) code discovery strike targeting genuine new parameter records escaping the cofactor ceiling!

## Workspace & Output Root
- Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/`
- Ship-ready deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/deliverable/`
- Main report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/ASTRA_PLAY2_QLDPC_REPORT.md`
- **RESOURCE DISCIPLINE:** Do NOT invoke `lake` / `lean` / `leanchecker` (Lean pool is occupied by pure-math provers). Limit CPU search threads to `<= 4` (`OMP_NUM_THREADS=4`, keep RAM `< 4 GiB`, check `free -h`). Zero external pushes or PRs!

## Required Primary Reading First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/PLAY2_FRONTIER_TARGETS.md` (Pillar 3 & Rank 2).
2. Locate and inspect our exact prior QLDPC work on disk (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` for `CLOUD37_ULTRA_QLDPC_EXACT_SPECS.md`, `OPUS_V22_PURE_MATH_UNIFICATION.md`, and `gh pr view 425 -R Foundation-0/math0` read-only) so you build strictly ABOVE our existing `[[1600, 404, 24]]` (`w=8`, `kd²/n = 145.52`) and `[[1584, 176, 23]]` (`w=6`, `kd²/n = 58.78`) codes and understand the exact `P=61` `4×10` non-cofactor obstruction (`d_Z <= 19 < 24`)!

## Three Sharp, Falsifiable Open Targets
1. **Target Q2 (`w=8` Break-150):** Discover an exact-certified CSS code (`H_X H_Z^T = 0 mod 2`, max check weight `w_X, w_Z <= 8`) with **`kd²/n >= 150.0`** (strictly beating our current best `145.52`, `[[1600, 404, 24]]`) by escaping the cofactor-24 logical wall (e.g., non-cofactor rectangular monomial pair-partition lifts, lifted products over non-cyclic/metacyclic/dihedral/abelian 2-generator groups `Z_l × Z_m`, generalized bicycle / bivariate bicycle / 2BGA / multi-block coupled lifts!).
2. **Target Q3 (`P=127` 4×10 Open Resolution):** Resolve the explicitly open `math0#425` question for the `4×10` non-cofactor family at `P=127` (does `d_Z >= 25` hold, yielding a genuine Break-150 winner, OR does an explicit low-weight `< 25` non-cofactor logical operator exist, extending our obstruction theorem?!).
3. **Target Q1 (`w=6` Break-65):** Discover an exact-certified `w=6` CSS code (`w_X, w_Z <= 6`) with **`kd²/n >= 65.0`** (strictly beating our `[[1584, 176, 23]]` at `58.78` and PR `#18511` `[[990, 110, 22]]` at `53.78`).

## ZERO-COMPROMISE EXACT DISTANCE & HOMOLOGY ORACLE (Law 3 — NO Heuristic Distance Claims!)
For EVERY candidate `[[n, k, d]]` code claimed as a record or resolution:
1. Verify exact `H_X H_Z^T = 0 (mod 2)` over exact `int` / `GF(2)`.
2. Verify exact row weights (`max(row_sum(H_X)) <= w`, `max(row_sum(H_Z)) <= w`) and exact `k = n - rank_F2(H_X) - rank_F2(H_Z)` via independent Gaussian elimination over `GF(2)`.
3. **EXACT Distance Certification (CRITICAL!):**
   - **NEVER** claim `d_X` or `d_Z` from BP+OSD / random sampling alone!
   - If you find an upper bound (explicit non-trivial logical `v` with `H_Z v = 0 mod 2` and `v not in rowspace(H_X)`), store the EXACT binary witness vector `v` and verify `wt(v)` and `v not in rowspace(H_X)`!
   - To claim a **lower bound `d_X >= D` and `d_Z >= D`**, you MUST run an **EXACT solver** (e.g., exact MILP via `scipy.optimize.milp` / HiGHS, exact SAT/MaxSAT / CryptoMiniSat / PySAT / CaDiCaL / Z3, or exact compiled C++ branch-and-bound / Brouwer-Zimmermann over `GF(2)`!) certifying **UNSAT / infeasible** for weight `< D`, AND verify a tight weight-`D` witness exists (or explicitly tag `d_exact` vs `d_upper_bound_only` — NEVER inflate an upper bound into an exact distance!).
4. Export any verified record / exact obstruction witness in clean JSON + exact Lean-importable sparse parity-check format (`H_X`, `H_Z`, `logical_witnesses`) so our pure-math Lean prover (`CodingHomology`) can certify it formally!

## Deliverables Required
1. Clean zero-weights deliverable at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/deliverable/`:
   - `src/` (C++/Python search engine + independent zero-shared-code exact `GF(2)` rank/orthogonality/distance verifier)
   - `codes/` (verified sparse `H_X`, `H_Z`, logical witnesses, solver optimality proofs/receipts)
   - `tests/` (CPU-only tests passing under `-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s in `src/`)
   - `README.md` & `RESULTS.md` (`apros --dupes --strict` `0/0`, ZERO em dashes, ZERO internal IDs, ZERO `[REDACTED_SECRET:unix_home_path]` paths)
   - `SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK, `0` `__pycache__`).
2. Concise, exact report at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/ASTRA_PLAY2_QLDPC_REPORT.md` reporting exact `[[n, k, d_X, d_Z]]`, `kd²/n`, solver certification method (`exact` vs `upper_bound`), and exact resolution of `P=127` / `Break-150` / `Break-65`.
