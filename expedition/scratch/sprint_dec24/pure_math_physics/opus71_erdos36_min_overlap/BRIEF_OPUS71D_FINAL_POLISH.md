# Surgical Pure-Math Final Polish (`OPUS-71D`) — Close Delta Findings `P1-16..P1-20` + `P2-06..P2-08`

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus71_erdos36_min_overlap`
Execution mode: **STRICTLY CPU-ONLY** (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `--jobs 2`).

## Context
Blinded independent delta re-audit (`AUDIT_OPUS71C_DELTA_VERDICT.md`, SHA `5072a764f92b`, 145 lines) confirmed **`P0: 0`**, independently re-verified ALL mathematical theorems and ALL 45 lower-tree certificates (with an independent 70-digit Machin formula), confirmed ALL 13 prior mutations (`P1-03..P1-15`) are now rejected cleanly, and surfaced **5 fresh adversarial P1 verifier/text-gate findings (`P1-16..P1-20`) + 3 P2 precision items (`P2-06..P2-08`)** plus a note that the prior repair receipt recorded pre-final manifest digests.

Read the **entire** `AUDIT_OPUS71C_DELTA_VERDICT.md` (145 lines) before editing, and close EVERY SINGLE item cleanly so the delta-2 audit achieves **`PASS | P0: 0 | P1: 0 | P2: 0`**.

## STRICT CUSTODY INVARIANT (FAIL-CLOSED)
You MUST NOT modify `erdos36_certificates.json`. Its SHA-256 digest MUST remain **100% BYTE-IDENTICAL** before and after:
- `erdos36_certificates.json`: `84a6e2f584bb0e1ed5739ed8451238701512c8958b706076e2aa4be7a6f9a401`

## Exact Fixes Required

1. **`P1-16` — Bath lower bound sign test (`verify_erdos36.py` + `mutate_erdos36.py`):**
   - Add the exact analytic case specified in `AUDIT_OPUS71C_DELTA_VERDICT.md`: one odd mode, all Fourier coefficients, centres, slopes, and other polynomial coefficients zero, $\lambda = 1$, 256 cells (exact integral $= 2$). Verify the bath lower bound is strictly $\le 2$ (catching the upward-pointing $2 + 2^{-57}$ mutant) and require the full charge on the selected cells.
   - Add the corresponding adversarial mutant (`F06`-style sign flip) in `mutate_erdos36.py` and verify it is killed cleanly at the exact expected check.

2. **`P1-17` — Inward wall error / negative radius (`verify_erdos36.py` + `mutate_erdos36.py`):**
   - Extract the proximity calculation into a helper, test displacement $10^{-7} - \epsilon/2$ with $\epsilon = 64 \cdot 2^{-86}$ (verifying it fails BOTH strict comparisons under uncertainty $\epsilon$), AND independently require the radius to be at least the positive accumulated error (rejecting negative-radius mutations).
   - Add the corresponding adversarial mutant (`F08`-style negative radius) in `mutate_erdos36.py` and verify it is killed cleanly.

3. **`P1-18` — Reference cosine working-precision check (`verify_erdos36.py` + `mutate_erdos36.py`):**
   - Check `fine_cos` / `fine_sin` at the full working precision ($2^{160}$): exact axis values (`fine_cos(0, 1) == 2**160`, etc.), exact rational cosine values (e.g. $1/3$ of a half-turn $= 1/2$), and verify errors stay strictly within the nominal 256-unit radius at working precision (catching `fine_cos(0, 1) - 2**160 == 1024`).
   - Add the corresponding adversarial mutant (`F09`-style cosine offset) in `mutate_erdos36.py` and verify it is killed cleanly.

4. **`P1-19` — Post-selection lower/upper endpoint check on consumed `FINE_PI` (`verify_erdos36.py` + `mutate_erdos36.py`):**
   - Check the returned/actually-consumed `FINE_PI` value `P` against independently computed rational endpoints with `P <= low <= high < P + 2` (catching `FINE_PI + 3` even when width passes). Apply directly to the value consumed by coefficient and primitive comparisons.
   - Add the corresponding adversarial mutant (`F10`-style `FINE_PI + 3`) in `mutate_erdos36.py` and verify it is killed cleanly.

5. **`P1-20` — Per-occurrence / per-statement decimal & bound gate (`run_r4.py` + `MANUSCRIPT.md` + `OPUS71_ERDOS36_REPORT.md`):**
   - Harden `run_r4.py`'s text/decimal gate so EVERY printed numerical bound in BOTH `MANUSCRIPT.md` and the report (`OPUS71_ERDOS36_REPORT.md` or renamed `STUDY_REPORT.md`) is parsed and validated **in its own row or statement** against its assigned rational or attributed source — checking direction, precision, and presence separately!
   - Specifically verify that changing ONLY the study upper comparator on line S26 (`0.380882362` -> `0.380882360`, even while `0.380882362` remains elsewhere in the report) makes `run_r4.py`'s text gate FAIL cleanly!
   - Cover Georgiev et al. (`0.380924`) and Sonny (`0.3806434808813632`) and Haugland 1996 (`[382002/10^6, 382003/10^6)` -> `0.382003`) explicitly, and narrow/align the claim at M246 to accurately match what is verified.
   - Add an `F13`-style negative test (single-occurrence downward alteration of `0.380882362` -> `0.380882360` on one row while leaving other occurrences intact) inside the self-test / mutator or `run_r4.py` verification suite and confirm it fails cleanly!

6. **`P2-06` — Theorem 6 objective-specific wording (`MANUSCRIPT.md` & `OPUS71_ERDOS36_REPORT.md`):**
   - Update M20 (and any matching summary in `OPUS71_ERDOS36_REPORT.md`) to specify clearly that triple conditions give a strictly stronger lower bound **for this objective at $n = 5$** (not feasible-set inclusion).

7. **`P2-07` — Haugland printed upper decimal wording & 1996 citation (`MANUSCRIPT.md` & `OPUS71_ERDOS36_REPORT.md`):**
   - Update M220 (and matching report text) to describe `0.3809268534330870` as a "reported upper bound" / strict upper inequality rather than exact equality, and cite both `[3]` and `[4]` for the 1996 prefix (`0.382002...` -> upper bound `0.382003`).

8. **`P2-08` — Propagate moment error allowance through remaining diagnostic quadratic comparisons (`verify_erdos36.py`, `MANUSCRIPT.md`, `OPUS71_ERDOS36_REPORT.md`):**
   - Propagate the exact trigonometric moment error allowance $(|\gamma| + 2|w||d|)\epsilon + |w|\epsilon^2$ (weighted in wall average) into the remaining diagnostic comparisons (`V1204-1214`, `V1389-1400`), AND clarify in M213/M240 that these allowances are propagated explicitly. Verify all checks still pass with comfortable slack!

## Clean-Room & Typography Discipline
- Keep `MANUSCRIPT.md` and `OPUS71_ERDOS36_REPORT.md` completely free of host paths, model/vendor/CLI names, internal tracking IDs (`LPI-*`, `OPUS-*`, `ASTRA-*`, `EXP-*`, `SOP-*`, `AUDIT-*`, `PREREG-*`), and em/en dashes (`—`, `–` -> use plain ASCII `-` or commas/parentheses/semicolons). Make sure `run_r4.py` still passes cleanly when `OPUS71_ERDOS36_REPORT.md` is renamed to `STUDY_REPORT.md` (as used in both blinded audit snapshots and the final PR!).

## Final Verification & Receipt Discipline
1. Make ALL code and prose edits FIRST.
2. Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2`
3. Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2`
4. Run `sha256sum -c SHA256SUMS.txt` (`7/7 OK`) and confirm `erdos36_certificates.json` matches `84a6e2f584bb0e1ed5739ed8451238701512c8958b706076e2aa4be7a6f9a401`.
5. Verify `find . -name __pycache__ -o -name "*.pyc"` is empty (`PYCACHE=0`).
6. On a temporary `/tmp/opus71d_selfcheck/` copy, independently inject and verify rejection of ALL 5 fresh delta mutations (`F06` bath sign, `F08` negative radius, `F09` cosine offset, `F10` `FINE_PI+3`, and `F13` single-row S26 `0.380882362 -> 0.380882360` with `run_r4.py`), plus confirm renamed `STUDY_REPORT.md` passes `run_r4.py --write --jobs 2` & `--check --jobs 2`. Delete `/tmp/opus71d_selfcheck/` completely afterwards!
7. **AFTER** the final `run_r4.py --write` (never before!), write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus71_erdos36_min_overlap/REPAIR_OPUS71D_RECEIPT.md` copying the EXACT verbatim final `SHA256SUMS.txt` contents, exact itemized closure of `P1-16..P1-20` and `P2-06..P2-08`, exact `run_r4.py --check --jobs 2` line, and `/tmp` kill-test confirmations.
