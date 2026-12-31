# Surgical Pure-Math Micro-Fix (`OPUS-71E`) — Close Delta-2 Findings `P1-21`, `P1-22`, `P2-09`

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus71_erdos36_min_overlap`
Execution mode: **STRICTLY CPU-ONLY** (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `--jobs 2`).

## Context
Blinded delta-2 re-audit (`AUDIT_OPUS71D_DELTA2_VERDICT.md`, SHA `e6163c7822d9`) confirmed **`P0: 0`** and confirmed **ALL 8 prior repairs (`P1-16..P1-20`, `P2-06..P2-08`) PASSED** their regression tests. Only **2 tiny verifier test additions (`P1-21`, `P1-22`) and 1 source-attribution tag fix (`P2-09`)** remain. Read `AUDIT_OPUS71D_DELTA2_VERDICT.md` lines 1-35 and close all 3 cleanly so delta-3 returns **`PASS | P0: 0 | P1: 0 | P2: 0`**.

## STRICT CUSTODY INVARIANT (FAIL-CLOSED)
`erdos36_certificates.json` MUST remain **100% BYTE-IDENTICAL**:
- `84a6e2f584bb0e1ed5739ed8451238701512c8958b706076e2aa4be7a6f9a401`

## Exact 3 Surgical Fixes

1. **`P1-21` — Cosine charge test in `bath_floor_exact` (`verify_erdos36.py` + `mutate_erdos36.py`):**
   - Add the exact analytic cosine case specified in `AUDIT_OPUS71D_DELTA2_VERDICT.md`: 256 cells, `ms = S = [2]`, zero `u, p, q, z, c`, and `g = [0, -(1 << 30), 0]` in stored units (so $\lambda - \Phi = \cos(\pi x)$, selected 128 cells cover $[-1/2, 1/2]$, exact integral $= 2/\pi$).
   - Verify the returned bath lower bound equals exactly `Q(1 << 101, PI) - Q(128, 1 << 86)` (strictly catching the cosine-omission `abs(a) + abs(b) -> abs(b)` mutant at V673!).
   - Add the cosine-only omission mutant (`abs(a) + abs(b)` -> `abs(b)` at the charge line) to `mutate_erdos36.py` and confirm it is killed cleanly at `bath_floor_exact`!

2. **`P1-22` — Nonzero-centre case in `allowance_exact` (`verify_erdos36.py` + `mutate_erdos36.py`):**
   - Add the exact nonzero-centre case specified in `AUDIT_OPUS71D_DELTA2_VERDICT.md`: three-coordinate version with weights `(0, 1, 1)`, centre `(0, 1/2, 0)`, computed coordinates and slopes all zero, $\epsilon = 2^{-80}$ -> verify exact allowance equals `eps + 2 * eps**2` (and single-coordinate `g=0, w=1, c=1/2, t=0, eps=2**-80` -> `eps + eps**2`), rejecting BOTH replacing `abs(t - Q(c, 1 << COEF))` with `abs(t)` AND inserting `c = 0` inside the loop!
   - Add an explicit nonzero-centre / `c = 0` omission mutant to `mutate_erdos36.py` and confirm it is killed cleanly at `allowance_exact`!

3. **`P2-09` — Separate `source [6]` entry for Sonny's `|h| < 0.006` at M223 (`run_r4.py`):**
   - Reserve `hull_e` (`3/512`) strictly for the study's own localization hull.
   - Give M223's Sonny `|h| < 0.006` statement its own attributed `source [6]` entry (`6/1000` with relation `is 3`) in `run_r4.py`.
   - Confirm the text gate passes with `0` errors and all values + refused changes verified cleanly!

## Sync Counts & Seal (Strict Post-Write Receipt Discipline!)
- If `MANUSCRIPT.md` or `OPUS71_ERDOS36_REPORT.md` mentions the exact mutant count (was `199`) or check count (was `106`), update ONLY those exact numbers cleanly (keeping `run_r4.py`'s text gate happy and preserving clean-room zero-dash / zero-ID / `STUDY_REPORT.md`-rename compatibility!).
- Run in exact order:
  1. `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2`
  2. `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2`
  3. `sha256sum -c SHA256SUMS.txt` (`7/7 OK`) + confirm `erdos36_certificates.json` byte-identical (`84a6e2f5...`) + `PYCACHE=0`.
  4. On a `/tmp/opus71e_check/` copy, verify: (a) cosine-omission `abs(b)` fails, (b) `c = 0` inside V718 fails, (c) renamed `STUDY_REPORT.md` passes `--write --jobs 2` & `--check --jobs 2`, then DELETE `/tmp/opus71e_check/` completely!
  5. **LAST**, write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus71_erdos36_min_overlap/REPAIR_OPUS71E_RECEIPT.md` copying the EXACT final verbatim `SHA256SUMS.txt` contents, exact `run_r4.py --check --jobs 2` line, and `/tmp` kill confirmations.
