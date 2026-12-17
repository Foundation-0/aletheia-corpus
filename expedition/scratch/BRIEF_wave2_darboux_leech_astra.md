# BRIEF: Wave-2 Frontier Strike D — Chandrasekhar-Darboux Isospectrality & Ising-Pell Braid (`Foundation-0/physics0`) + Leech 11-Design Niven Irrationality & Sibling Walls (`Foundation-0/continuum`)

You are executing **Wave-2 Frontier Strike D** under **The Aletheia Method** (Laws 1-5, `SOP-11b`, `SOP-22`, `SOP-24` `apros`, `SOP-27`, `LPI-103`).

## Ground-Truth Inputs to Read First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/savant_cross/MATH_TO_PHYSICS_STRIKE_MATRIX.md` (focus on `P-3`, `P-4`, `C-4`, `C-1`)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/recon/OPEN_WALLS_CATALOG.json` (filter for `WALL-PHYS0-07`, `WALL-PHYS0-16`, `WALL-CONT-*`, and `point-charges` / `incentre-lattices` walls)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_fractals_physics0_receipt.txt` (do NOT duplicate `Foundation-0/physics0#23`!)
4. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (MANDATORY for ALL external writing — GitHub READMEs, PR bodies, ANALYSIS.md!)

## Exclusive Local Output Scope
- Working archive: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/wave2_darboux_leech/`
- Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_darboux_leech_receipt.txt` (<=25 lines)
- Temp git clones ONLY in: `$HOME/.cache/aletheia-work/wave2-darboux-leech/` — **MUST delete cleanly via Python `shutil.rmtree` before exit!**

## Target 1: `Foundation-0/physics0` (100% File- & Branch-Disjoint from PR #23!)
- **Branch:** `feat/darboux-ising-cab6-exact`
- **Directory:** `studies/darboux-ising-exact/` (do NOT touch `studies/pell-tsirelson-chandrasekhar/`!)
- **Prove & Certify:**
  1. **Theorem P-4 (Exact Rational Chandrasekhar-Darboux Intertwining & Schwarzschild Regge-Wheeler / Zerilli Isospectrality Certificate):**
     - Inspect the existing Schwarzschild / Chandrasekhar-Darboux files in `Foundation-0/physics0` (`main` + open PRs via `gh pr list -R Foundation-0/physics0 --state open`).
     - Over the exact rational function field `Q(r, M, ell)` (with `lambda_L = (ell - 1)(ell + 2)/2`, tortoise derivative `d/dr_* = (1 - 2M/r) d/dr`), prove symbolically and certify via exact rational polynomial arithmetic:
       - Exact Chandrasekhar superpotential `W(r)` and exact algebraic factorization `V_pm(r) = W(r)^2 +- dW/dr_* + beta_0` matching Regge-Wheeler (`V_-`) and Zerilli (`V_+`) potentials IDENTICALLY for ALL `ell >= 2` (and verify the exact rational parameter `beta_0 = -lambda_L^2 (lambda_L + 1)^2 / (9 M^2)`!),
       - Exact Darboux intertwining identity `L_+ L_- = H_- - beta_0` and `L_- L_+ = H_+ - beta_0`, proving exact isospectrality & identical reflection/transmission moduli (`|R_+| = |R_-|`, `|T_+| = |T_-|`) plus the exact rational phase-shift factor `(beta_0 + i omega ...)`!
       - Matched negative control: perturb the superpotential coefficient by `epsilon = 1/100` (or shift `ell -> ell + 1` in one term) and verify the intertwining commutator fails to vanish identically!
  2. **Theorem P-3 (Exact `Q(sqrt(2))` Ising-Pell Mobius Involution Braid + Honest Audit of `WALL-PHYS0-07` & `WALL-PHYS0-16`):**
     - Prove exact algebraic properties of the Kramers-Wannier Mobius involution `M(t) = (1 - t)/(1 + t)` (`M^2 = id`, `det M = -2`, unique positive fixed point `t_c = sqrt(2) - 1` satisfying `t_c^2 + 2 t_c - 1 = 0`, `sinh(2 K_c) = 1`), and derive the **exact rational Pell convergent braid**: every Pell convergent `p_k / q_k` to `sqrt(2) - 1` maps under `M` to the exact dual point with explicit `O(1/q_k^2)` self-duality defect `|t - M(t)| = 2 / (q_k (p_k + q_k))` governed by the exact same Pell norm equation `L^2 - 2 D^2 = +-1` proved in PR `#23`!
     - Inspect `WALL-PHYS0-07` (`CaB_6` statistical mechanics) and `WALL-PHYS0-16` (calibration gauge in the galaxy proxy) at their exact `file:line` in `Foundation-0/physics0`: prove any clean exact-`Q` algebraic invariant or exact gauge/obstruction lemma that holds rigorously; if either wall requires empirical data outside pure algebra, record an honest exact scope/obstruction boundary (`Law 4`, zero hand-waving!).
- **Deliverables in `studies/darboux-ising-exact/`:** `README.md`, `ANALYSIS.md` (with `SOP-27` Why-Peel + `LPI-95` Neighbor Excavation), `FUTURE_BACK_UNLOCKS.md`, `verify.py` (exact `Z`/`Q`/`Q(sqrt(2))` polynomial arithmetic, `0` floats for core proofs, `0` bare asserts, matched nulls, `3x` R4 parity byte-identical), `CERT.json`, `SHA256SUMS`.
- Push `feat/darboux-ising-cab6-exact` and open PR on `Foundation-0/physics0` in `apros` voice (`Ahraz Arifuddin <shahid@askaconsult.com>`, `0` internal IDs, `0` host paths, `0` vendor names, `0` `Co-Authored-By`, honest `N0`/`N1` citing Chandrasekhar 1975, Kramers-Wannier 1941).

## Target 2: `Foundation-0/continuum` (100% File- & Branch-Disjoint from `feat/gain-realizability-hagedorn-tail`!)
- **Branch:** `feat/leech-niven-covering-defect`
- **Directory:** `studies/leech-niven-covering-defect/` (do NOT touch `studies/gain-realizability-hagedorn-tail/`!)
- **Prove & Certify:**
  1. **Theorem C-4 (Exact Algebraic Irrationality Certificate for the Leech 11-Design Covering Angle via Niven's Theorem & Cyclotomic Bounds):**
     - Inspect the existing Leech 11-design / covering files in `Foundation-0/continuum` (`main` + open PRs via `gh pr list -R Foundation-0/continuum --state open`).
     - Certify via exact integer/rational polynomial arithmetic (ZERO floats!):
       - From the exact Leech covering-radius / spherical 11-design inner-product enclosure `1 < 4 cos^2(theta_cov) <= 3/2 < 2` (verify the exact rational endpoints from the repo's exact Leech deep-hole / 11-design certificate!), prove using exact minimal polynomials of `2 cos(pi r)` (`r in Q`) — Niven's / Lehmer's theorem that `4 cos^2(pi r) in {0, 1, 2, 3, 4}` for ALL algebraic integers of degree `<= 1` (and characterize ALL higher-degree cyclotomic values `4 cos^2(pi k / n)` falling inside `(1, 3/2]` via exact algebraic-integer norm / degree obstructions if `4 cos^2(theta_cov) in Q`!!).
       - **CRITICAL RIGOR CHECK (Law 2 & Law 3!):** Be 100% mathematically airtight! Niven's theorem says `cos(theta) in Q` with `theta in pi Q` implies `2 cos(theta) in {-2, -1, 0, 1, 2}` (so `4 cos^2(theta) in {0, 1, 4}`), and `4 cos^2(theta) in Q` with `theta in pi Q` implies `cos(2 theta) in Q`, hence `2 cos(2 theta) in {-2, -1, 0, 1, 2}`, hence **`4 cos^2(theta) = 2 + 2 cos(2 theta) in {0, 1, 2, 3, 4}`!!**
       - Therefore, IF `4 cos^2(theta_cov) in Q` lies STRICTLY in `(1, 2)` (e.g., `4 cos^2(theta_cov) in (1, 3/2] cap Q`), then **`theta_cov notin pi Q` is an ABSOLUTE, UNCONDITIONAL EXACT THEOREM**! Verify from the repo whether `4 cos^2(theta_cov)` is exact rational (e.g. `4/3` or `3/2` or exact algebraic) — if `theta_cov` is only bounded in an interval without rationality of `cos^2(theta_cov)`, catch that honestly (`Law 3/4`) and prove the EXACT sharp hypothesis (`4 cos^2(theta) in Q cap (1, 2) => theta notin pi Q`) + check the EXACT Leech lattice deep-hole distance (`R_cov = sqrt(2)` in `Lambda_24` with norm-4 minimal vectors -> `cos(theta) = ...` exact rational/algebraic value!).
  2. **Cross-Check Sibling Obstruction (`C-1` Kron-Schur Foster Identity):** Include a crisp exact verification of `C-1` (Kron-Schur two-terminal Laplacian reduction + Foster's theorem `sum c_e R_e = n - 1` on exact rational weighted graphs, with negative-conductance null breaking the Foster-positivity bound) if not already certified in `continuum`.
- **Deliverables in `studies/leech-niven-covering-defect/`:** `README.md`, `ANALYSIS.md` (with `SOP-27` Why-Peel + `LPI-95` Neighbor Excavation), `FUTURE_BACK_UNLOCKS.md`, `verify.py` (`0` floats for core proofs, `0` bare asserts, matched nulls, `3x` R4 parity byte-identical), `CERT.json`, `SHA256SUMS`.
- Push `feat/leech-niven-covering-defect` and open PR on `Foundation-0/continuum` in `apros` voice (`Ahraz Arifuddin <shahid@askaconsult.com>`, `0` internal IDs, `0` host paths, `0` vendor names, `0` `Co-Authored-By`, honest `N0`/`N1` citing Conway-Sloane, Niven 1956, Foster 1948).

## Hard Operational Constraints
- **ZERO** `lake build`, **ZERO** `leanchecker`, **ZERO** GPU/heavy-RAM jobs (`MemAvailable` is tight!).
- Do NOT block-poll repo-wide GitHub Actions >90s.
- **MANDATORY CLEANUP:** Delete `$HOME/.cache/aletheia-work/wave2-darboux-leech` via Python `shutil.rmtree` before finishing (`CLEANUP_OK=YES`).
- Write compact receipt (<=25 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_darboux_leech_receipt.txt` with exact PR URLs, commit SHAs, theorem summaries, exact check counts, `R4_PARITY=PASS`, `HYGIENE_SCAN=PASS`, `CLEANUP_OK=YES`.
