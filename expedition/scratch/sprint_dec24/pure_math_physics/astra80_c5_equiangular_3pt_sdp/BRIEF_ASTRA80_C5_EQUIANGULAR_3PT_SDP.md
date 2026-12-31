# Task: Exact Rational 3-Point / Terwilliger SDP vs. Equiangular-Line Parity Obstructions at `a = 7` (`d = 31, 36, 38` and `14 <= d <= 40`)

## Context & Problem Anchor (Savant #12 `C-5`)
Read-only reference anchors on disk (DO NOT edit any file outside your working directory):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus65_equiangular_2dist/MANUSCRIPT.md` (equiangular lines at angle `arccos(1/7)`, cubic parity + algebraic integrality obstructions proving `N_{1/7}(29) <= 68`, `N_{1/7}(31) <= 81`, `N_{1/7}(32) <= 88`, `N_{1/7}(36) <= 131`, `N_{1/7}(38) <= 164`, and 11 other rows in `14 <= d <= 40`; note: fixed-angle `N_{1/7}(d)` bounds ONLY — NEVER claim a fixed-angle bound improves unrestricted `N(d)` unless every angle is covered!).
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra41_spherical_codes_sdp/` (exact rational Bachoc-Vallentin 3-point SDP + SOS certificate pattern, if present).
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra53_classical_codes_terwilliger_sdp/` (exact rational 3-point Terwilliger SDP certificate & `LDL^T` verification pattern).

Your working directory is:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra80_c5_equiangular_3pt_sdp`

## Core Research Question & Falsifiable Kill Gate
Consider equiangular lines in `R^d` at fixed angle `alpha = 1/7` (equivalently antipodal spherical codes with pairwise inner products in `{+1/7, -1/7, -1}`, or Seidel matrices `S` of order `n` with `S + 7 I >= 0` and `rank(S + 7 I) <= d`).

For the headline dimensions **`d = 31` (`82 -> 81`), `d = 36` (`132 -> 131`), `d = 38` (`165 -> 164`)** — and as a systematic sweep across **`14 <= d <= 40` at `alpha = 1/7`** (including `d = 29` `68`, `d = 32` `89 -> 88`, and `d = 21, 25, 28, 35` sharp controls where the relative bound IS attained!):

1. **Formulate the exact 3-point Bachoc-Vallentin / Yu / Barg-Yu / Terwilliger SDP for equiangular lines at `alpha = 1/7`:**
   - Carefully formulate the **exact** 3-point semidefinite program on `S^{d-1}` restricted to pairwise inner products `t in {-1, -1/7, +1/7, +1}` (equivalently, switching-invariant 3-point / Terwilliger hierarchy on Seidel matrices / two-graphs with `lambda_min(S) >= -7` and `rank(S + 7 I) <= d`, AND Bachoc-Vallentin 3-point spherical code SDP with antipodal symmetry `X = -X` at `t in {-1/7, +1/7}`, degree `D_max` up to the highest tractable exact degree `D_max = 4, 6, 8, ...` — check BOTH the unconstrained spherical 3-point SDP on `{-1, -1/7, +1/7}` AND the explicit finite-set / Seidel-two-graph Terwilliger SDP!).
   - **Watch carefully for exact equivalence vs difference** between:
     - (i) 2-point Delsarte / relative bound `R(d, 7) = d(49 - 1) / (49 - d) = 48 d / (49 - d)`,
     - (ii) 3-point Bachoc-Vallentin SDP for antipodal codes with `t in {-1/7, +1/7}` (degrees `2, 4, 6, 8, ...`),
     - (iii) Yu's / Okuda-Yu's / Greaves-Koolen-Munemasa-Szollosi's / Balla-Draxler-Keevash-Sudakov's semidefinite / switching-class Terwilliger constraints (explicitly checking whether the 3-point SDP sees `a = 7` odd/even Seidel parity or whether it collapses to the relative bound!).
   - **Known Controls (MUST REPLAY EXACTLY):**
     - `d = 21` (`R = 36`, attained by 36 lines)
     - `d = 25` (`R = 50`, attained by 50 lines)
     - `d = 28` (`R = 64`, attained by 64 lines)
     - `d = 35` (`R = 120`, attained by 120 lines)
     - Any valid SDP upper bound MUST be `>= 36, 50, 64, 120` at `d = 21, 25, 28, 35` respectively (if any upper bound ever falls below a known construction, your SDP formulation has a sign/normalization bug — halt and fix!).

2. **Resolve the Exact Separation vs. Domination Question with Exact Rational Certificates (`Fraction` / `int`, ZERO float reliance in verification!):**
   - You may use floating-point SDP solvers (e.g., `scipy`, `cvxpy`, `scs`, `clarabel`, `highs`, etc. inside `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` or system python) for *discovery* of primal/dual candidates, **BUT EVERY FINAL CERTIFICATE (primal OR dual) MUST BE ROUNDED TO EXACT RATIONALS (`fractions.Fraction` / `int`) AND VERIFIED WITH ZERO FLOATS BY EXACT `LDL^T` CHOLESKY / EXACT RATIONAL ARITHMETIC!**
   - **Outcome A (SDP Matches or Beats Parity):** Produce exact rational PSD dual certificates proving `N_{1/7}(d) <= 81` (`d=31`), `<= 131` (`d=36`), `<= 164` (`d=38`) — or even strictly lower (`<= 80`, `<= 130`, `<= 163`, or ANY new record upper bound for `N_{1/7}(d)` in `14 <= d <= 40` beating `MANUSCRIPT.md`!).
   - **Outcome B (Exact Separation Theorem — EQUALLY VALUABLE!):** If the 3-point Bachoc-Vallentin / Terwilliger SDP CANNOT beat (or strictly trails) `OPUS-65`'s `81 / 131 / 164` (and/or `d=29` `68`, `d=32` `88`), **DO NOT STOP AT NUMERIC SOLVER OUTPUT!** Construct and certify an **EXACT RATIONAL PRIMAL FEASIBLE SOLUTION** (exact rational 3-point moment matrix / Terwilliger block matrices verified PSD via exact rational `LDL^T`!) with objective strictly exceeding `81`, `131`, `164` (for instance, attaining the exact relative bound `82`, `132`, `165` — or explicitly proving a closed-form algebraic theorem that EVERY degree-`2k` 3-point Bachoc-Vallentin / Seidel-Terwilliger SDP admits an exact feasible moment functional achieving the relative bound `48 d / (49 - d)` whenever a single exact algebraic condition holds!). That gives a **PROVEN STRUCTURAL SEPARATION THEOREM** (`T3` bedrock, proving integrality/parity is strictly beyond the 3-point SDP hierarchy!).
   - **Outcome C (Hybrid Braid — SOP-22b):** Test whether adding exact switching-class / two-graph parity or Seidel spectral integrality cuts ON TOP OF the 3-point SDP yields any strictly sharper bound in `14 <= d <= 40` (or at `a = 9, 11`) that NEITHER standalone method reaches alone!

3. **Strict SOP-27 Peel & Honest Novelty Accounting (`N0`/`N1`/`N2`):**
   - Explicitly separate what is classical/known (`N0`, e.g., Bachoc-Vallentin 2008/2009, Okuda-Yu 2016, Greaves et al., Glazyrin-Yu 2018, Barg-Yu 2013/2014) from what is genuinely new (`N1`/`N2_provisional`).
   - Run a concise T1–T4 false-bedrock peel on why the 3-point SDP succeeds or fails at `d = 31, 36, 38`.
   - NEVER claim any fixed-angle `N_{1/7}(d)` bound improves general `N(d)`.

## Required Deliverables in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra80_c5_equiangular_3pt_sdp`
1. `ASTRA80_C5_EQUIANGULAR_3PT_SDP_REPORT.md` — concise, publication-grade mathematical report with exact theorems, proofs, exact rational primal/dual tables for `d = 21, 25, 28, 29, 31, 32, 35, 36, 38` (and full `14 <= d <= 40` summary), SOP-27 T1–T4 peel, and `N0`/`N1`/`N2` accounting.
2. `verify_c5_3pt_sdp.py` — 100% zero-float, zero-bare-assert exact rational (`int` / `fractions.Fraction`) standalone verifier checking every primal/dual PSD certificate (`LDL^T`), known sharp constructions (`d = 21, 25, 28, 35`), and every claimed inequality/separation theorem. Must run cleanly under `-I -B`, `-I -O -B`, and `-I -B -W error` with byte-identical stdout and empty stderr, and reject invalid CLI flags with exit code 2.
3. `mutate_c5_3pt_sdp.py` — adversarial mutation suite (>= 30 distinct semantic + certificate-tamper + pinned-count mutations) with strict expected-ID matching (`0` survivors, `0` misattributed).
4. `run_r4.py` + `R4_RECEIPT.json` + `SHA256SUMS.txt` — self-verifying R4 parity runner (`--write` and `--check`), checking 3-mode parity, AST audit (0 bare asserts, 0 float literals/casts in `verify_c5_3pt_sdp.py`), mutation kills, and `SHA256SUMS.txt`.
5. Zero `__pycache__` directories, zero edits outside your working directory, CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`).
6. **Hard Time Budget Rule:** Seal all files, run `run_r4.py --write` & `--check`, `mutate_c5_3pt_sdp.py`, and `sha256sum -c SHA256SUMS.txt` by minute 30 so you finish cleanly well inside the 40-minute timeout!
