# BRIEF: Wave-2 Frontier Strike A — Kerr Superradiance Caustic (`Foundation-0/fractals`) + Pell Tsirelson Gap & Chandrasekhar H-Function (`Foundation-0/physics0`)

You are executing a **Frontier Mathematical-Physics Breakthrough Strike** under **The Aletheia Method** (Laws 1-5, `SOP-11b`, `SOP-22`, `SOP-24` `apros`, `SOP-27`, `LPI-103`).

## Ground-Truth Inputs to Read First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/savant_cross/MATH_TO_PHYSICS_STRIKE_MATRIX.md` (especially `F-1`, `P-1`, `P-2`, `P-3`, `P-4`)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/savant_cross/probes/probe_fractals.py`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/savant_cross/probes/probe_physics0.py`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/recon/OPEN_WALLS_CATALOG.json` (filter for `repo in ("fractals", "physics0")`, especially `WALL-FRAC-02`, `WALL-FRAC-04`, `WALL-PHYS0-07`, `WALL-PHYS0-16`)
5. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (MANDATORY for ALL external writing — GitHub READMEs, PR bodies, ANALYSIS.md!)

## Exclusive Local Output Scope
- Working summary & receipts: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/wave2_fractals_physics0/`
- Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_fractals_physics0_receipt.txt` (<=25 lines)
- Temp git clones ONLY in: `$HOME/.cache/aletheia-work/wave2-fractals-physics0/` — **MUST delete cleanly via `python3 -I -B` `shutil.rmtree` before exit!**

## Target 1: `Foundation-0/fractals` — `F-1` Exact Kerr Superradiance Cubic Caustic & Algebraic Boundary Classification
1. Inspect `Foundation-0/fractals` (`main` + open PRs via `gh pr list -R Foundation-0/fractals --state open`) to verify exact existing files, theorems, and ensure 100% disjoint branch (`feat/kerr-superradiance-cubic-caustic`) and directory (`studies/kerr-superradiance-caustic/`).
2. **Prove & Certify Exact Algebraic Theorems:**
   - Analyze the exact superradiance threshold cubic `P_{n,m,chi}(alpha) = alpha^3 - 2 n^2 alpha + 2 n^2 m Omega_H(chi) = 0`, where `Omega_H(chi) = chi / (2 (1 + sqrt(1 - chi^2)))` (the Cayley transform of `sqrt(1 - chi^2)`!).
   - Derive the **exact closed-form cubic discriminant caustic** `Delta(n, m, chi) = 0` and exact rational/algebraic critical spin curve `chi_*(n, m)` where two real superradiant branches coalesce (double-root caustic cliff!).
   - Prove the complete **exact algebraic branch-count classification** across all `(n, m, chi) in Z_{>0}^2 x (0, 1]` (Sturm/discriminant proof over exact algebraic numbers, zero floating-point guesses!).
   - Classify **ALL low-degree quadratic algebraic boundary points** (explaining why `(n, m, chi) = (1, 1, 1)` uniquely collapses onto the golden ratio `alpha^2 + alpha - 1 = 0`, and determining ALL `(n, m)` pairs at extremal spin `chi = 1` or rational `sqrt(1 - chi^2) in Q` where the cubic factors over `Q` into a rational root times a quadratic!).
   - **Bonus wall check (`WALL-FRAC-04` / `WALL-FRAC-02`):** Check in 1 exact algebraic lemma whether our Faddeev-LeVerrier / Legendre-Fenchel hull operator yields a clean exact identity or tight obstruction on `WALL-FRAC-04` (`q != 2` galaxy-count moments); include ONLY if exact and verified, otherwise state honest obstruction/scope (`Law 4`).
3. **Standalone Exact Verifier + Negative Controls + `3x` R4 Parity:**
   - Write `studies/kerr-superradiance-caustic/{README.md, ANALYSIS.md, FUTURE_BACK_UNLOCKS.md, verify.py, CERT.json, SHA256SUMS}` (plus mutation test if helpful).
   - `verify.py` uses ONLY exact integer / `fractions.Fraction` / exact polynomial & resultant arithmetic (ZERO float tolerance checks for core theorems, ZERO bare `assert`s — use explicit `if not cond: raise ValueError(...)`).
   - Include explicit **matched nulls / negative controls** (e.g., doubled-spin / super-caustic non-existence, non-physical branch sign flips).
   - Verify `3x` R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical output, `0` `__pycache__`).
   - Include concise `SOP-27` Why-Peel (`L0->L5`) + `LPI-95` Neighbor Excavation (`U-1..U-5`) in `ANALYSIS.md` and `FUTURE_BACK_UNLOCKS.md`.
4. **Ship Public PR (`SOP-11b`, `SOP-24` `apros`):**
   - Check git author (`Ahraz Arifuddin <shahid@askaconsult.com>`), `0` internal IDs (`LPI-*`, `EXP-*`, `SOP-*`, `WALL-*`, `K-*`, `Track S*`), `0` host paths (`[REDACTED_SECRET:unix_home_path]`), `0` AI vendor/model names, `0` `Co-Authored-By`, `0` secrets, `N0`/`N1` honest novelty tagging (note prior art: Detweiler 1980, Brito-Cardoso-Pani, Cardano/Vieta cubic discriminant — claim novelty ONLY for the exact algebraic classification/factorization certificate if new, default `N0`/`N1` honestly!).
   - Push branch `feat/kerr-superradiance-cubic-caustic` and open PR on `Foundation-0/fractals` using `apros` prose. Do NOT block-poll slow repo-wide CI >90s.

## Target 2: `Foundation-0/physics0` — `P-1` Pell-Number Tsirelson Defect Theorem & `P-2` Chandrasekhar H-Function Exact Moment Defects in `Q(sqrt(3))`
1. Inspect `Foundation-0/physics0` (`main` + open PRs via `gh pr list -R Foundation-0/physics0 --state open`) to verify exact existing files/structure and ensure 100% disjoint branch (`feat/pell-tsirelson-chandrasekhar-exact`) and directory (`studies/pell-tsirelson-chandrasekhar/`).
2. **Prove & Certify TWO Exact Mathematical-Physics Theorems:**
   - **Theorem P-1 (Exact Pell-Number Tsirelson Defect & Faddeev-LeVerrier Inertia Boundary):**
     - Starting from the CHSH 4x4 Gram matrix `G(r)` and its exact Faddeev-LeVerrier characteristic polynomial `(-4, 6-2r^2, -4+4r^2, (1-r^2)^2)`, prove algebraically why rational unit-circle / Pell-convergent measurement angles produce the **exact rational Tsirelson defect sequence** `8 - S^2 = 4 / D_k^2` with `D_k` satisfying the Pell recurrence `D_{k+1} = 6 D_k - D_{k-1}` (`5, 29, 169, 985, ...`, odd-index Pell numbers `P_{2k+1}` where `D_k^2 - 2 B_k^2 = (-1)^{...}` — derive and prove the EXACT Diophantine identity!).
     - Prove the exact **Descartes / Sylvester principal-minor inertia criterion**: `G(r)` is PSD iff `|r| <= 1` (Tsirelson boundary `S <= 2 sqrt(2)`), whereas the PR-box correlator (`S = 4`) exhibits an exact negative 3x3 principal minor (`det = -1 < 0`), providing an exact rational witness of quantum-vs-no-signaling separation!
   - **Theorem P-2 (Finite-Quadrature Chandrasekhar H-Function Exact Moment Defects in `Q(sqrt(3))`):**
     - For the conservative (`varpi_0 = 1`) and general albedo (`varpi_0 in Q cap (0,1]`) Chandrasekhar H-function nonlinear integral equation with exact zeroth/first moment laws `(varpi_0/2) a_0^2 - 2 a_0 + 2 = 0` and `a_1^2 = 4/3` (exact in `Q(sqrt(3))`!), derive exact algebraic formulas for the finite Gauss-Legendre / discrete-ordinate quadrature moment defects (`n = 1, 2, 3, 4` ordinates, exact algebraic/rational defect expressions `S_2, S_4, S_8` and exact asymptotic / monotonic defect law vs the continuum `Q(sqrt(3))` limit!).
     - Check whether `a_1 = 2/sqrt(3)` and `H`-function rational-quadrature invariants connect cleanly to `WALL-PHYS0-07` or `WALL-PHYS0-16` (only include if exact & verified!).
3. **Standalone Exact Verifier + Matched Nulls + `3x` R4 Parity + `SOP-27` + `FUTURE_BACK_UNLOCKS.md`:**
   - Write `studies/pell-tsirelson-chandrasekhar/{README.md, ANALYSIS.md, FUTURE_BACK_UNLOCKS.md, verify.py, CERT.json, SHA256SUMS}`.
   - Exact arithmetic over `Z`, `Q`, and explicit `Q(sqrt(2))` / `Q(sqrt(3))` ring classes (ZERO floats for core proofs, ZERO bare `assert`s, `3x` R4 parity byte-identical, `0` `__pycache__`).
   - Push branch `feat/pell-tsirelson-chandrasekhar-exact` and open PR on `Foundation-0/physics0` in clean `apros` prose (`Ahraz Arifuddin <shahid@askaconsult.com>`, `0` internal IDs, `0` host paths, `0` vendor names, `0` `Co-Authored-By`, honest `N0`/`N1` tagging with prior art cited: Tsirelson 1980, Popescu-Rohrlich 1994, Chandrasekhar 1950).

## Hard Operational Constraints
- **ZERO** `lake build`, **ZERO** `leanchecker`, **ZERO** GPU/heavy-RAM jobs (`MemAvailable` is tight!).
- **MANDATORY CLEANUP:** Delete `$HOME/.cache/aletheia-work/wave2-fractals-physics0` via Python `shutil.rmtree` before finishing and verify absence (`CLEANUP_OK=YES`).
- Write compact receipt (<=25 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_fractals_physics0_receipt.txt` with exact PR URLs, commit SHAs, theorem summaries, exact check counts, `R4_PARITY=PASS`, `HYGIENE_SCAN=PASS`, `CLEANUP_OK=YES`.
