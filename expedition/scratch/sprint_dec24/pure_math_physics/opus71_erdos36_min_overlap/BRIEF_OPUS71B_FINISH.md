# OPUS-71B Continuation Finish (`LPI-440` SOP-10 — Erdős Problem #36 Minimum Overlap Constant $\mu$)

Workdir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus71_erdos36_min_overlap`
Read `BRIEF_OPUS71_ERDOS36.md` for full scope, clean-room rules (`100%` clean-room — ZERO code/data copied from any unlicensed repo!), and exact-`Fraction` / R4 requirements.

## Current State on Disk (95% Complete!)
Your prior session timed out right near the finish line after creating:
- `erdos36_certificates.json` (`98,537 B`)
- `verify_erdos36.py` (`35,199 B` — **`53/55` checks ALREADY PASSING!**)
- `mutate_erdos36.py` (`13,208 B` — **`95/96` mutants ALREADY KILLED**, `0` misattributed, `0` exception-only, `0` invalid!)

Only TWO checks failed on replay:
1. `FAIL [localisation] localisation: the threshold is above the upper bound for mu`
2. `FAIL [upper] upper bound: the maximum over all shifts is below the claim`
And ONE mutant survived in `mutate_erdos36.py` (likely tied directly to those two checks!).

## Finish Checklist (Pure CPU Only: `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`)
1. **Fix the 2 failing checks & 1 surviving mutant honestly and rigorously:**
   - Diagnose why `[upper] upper bound: the maximum over all shifts is below the claim` failed (either refine the upper-bound step witness cleanly OR set the exact verified upper-bound claim honestly to the true exact rational maximum — NEVER fudge or relax a mathematical inequality!).
   - Fix `[localisation] localisation: the threshold is above the upper bound for mu` consistently with the true exact verified upper bound (e.g., if the witness beats `0.38086`, confirm exact `Fraction` inequality; if the witness is slightly above `0.38086`, either sharpen the localisation threshold cleanly above the exact upper bound OR tighten the upper witness below `0.38086`!).
   - Confirm **`100%` checks PASS (`0` failed)** AND **`100%` mutants KILLED (`0` survivors, `0` misattributed, `0` exception-only, `0` invalid)** with zero floats in assertions/oracles and zero bare `assert`s!
2. **Write `run_r4.py`** (following our gold-standard pattern in `../opus70_hodge_motives_convergence/run_r4.py`):
   - Supports `--write --jobs N` and `--check --jobs N` (`1 <= N <= 4`, default `2`).
   - Runs `verify_erdos36.py` across ALL 3 interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`) confirming byte-identical stdout, runs `mutate_erdos36.py --jobs N`, runs usage-error tests, runs a clean-room scan (zero `/home/<user>` paths, zero internal audit/tracker IDs, zero model/vendor/CLI names across `MANUSCRIPT.md`, `OPUS71_ERDOS36_REPORT.md`, and code), enforces `0` `__pycache__`/`*.pyc`, writes `R4_RECEIPT.json`, and writes/checks `SHA256SUMS.txt` covering all final deliverables!
3. **Write `MANUSCRIPT.md` and `OPUS71_ERDOS36_REPORT.md`:**
   - Complete, rigorous, publication-grade pure-math proofs & exact rational tables covering:
     - Clean-room branch-and-bound lower bound ($\mu \ge 0.3806$, 45 certs / 203 leaves) & antisymmetric-class obstruction ($\ge 0.41 > \mu$),
     - Clean-room non-even vs. even upper-bound witnesses & localisation theorem,
     - Exact finite-$n$ mixture relaxations ($n=2..8$) with dual optimality certificates,
     - Exact 2-point vs. 3-point correlation relaxation separation ($n=5$: `27/17`, $n=6$: `111/59 < 411/218`, same-sign vs. opposite-sign subadditivity),
     - Exact 3-Moment Convexity Wall strictly below `0.38076031` (structural obstruction on 3-moment linear-functional lower bounds!),
     - Honest novelty tags (`N0` / `N1_prov` / `N2_prov`), explicit clean-room statement, and explicit dependency/prior-art calibration (White 2022 `0.379005`, Haugland, AlphaEvolve / public `0.38085857...` & `0.38076031...` without copying any unlicensed code/data).
4. **Clean up `.scratch/`** if any temporary scratch scripts remain (never ship temporary files in `SHA256SUMS.txt`), then run:
   - `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --write --jobs 2`
   - `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 2`
   - `sha256sum -c SHA256SUMS.txt` (100% OK)
   - Confirm `PYCACHE=0`.
