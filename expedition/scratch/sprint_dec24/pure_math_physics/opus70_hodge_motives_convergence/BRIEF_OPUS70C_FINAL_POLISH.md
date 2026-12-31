# OPUS-70C Final Surgical Polish (`LPI-441` — Closing Last 4 P1 + 4 P2 to Zero-Defect)

Workdir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus70_hodge_motives_convergence`
Read the complete blinded delta re-audit verdict at `AUDIT_OPUS70B_DELTA_VERDICT.md` (all 18 prior findings are CLOSED; `P0: 0 | P1: 4 | P2: 4` remain).

## Task (Surgical Fixes ONLY — Do NOT break any of the 139 passing checks or 197 killed mutants!)
Close ALL **4 remaining P1 items** and ALL **4 remaining P2 items** cleanly and completely:

### P1 Closures
1. **P1-1 (`OPUS70_HODGE_MOTIVES_REPORT.md` line 12):** Add the explicit range `a > 1`, `i ≠ j`, and `2 ≤ d < a²` to the first line of result 3 (matching `MANUSCRIPT.md:171–173`, so the $d \ge a^2$ / $R \le 0$ regime is excluded right in the summary statement). Keep the subsequent bullet for the narrower SDP range.
2. **P1-2 (`verify_hodge_motives_bridge.py` lines 594–620 + `mutate_hodge_motives_bridge.py`):** Test Hessian homogeneity away from $\ell(E) \in \{0, 1\}$ (e.g., add `-off` and `2*off` / an explicit $\ell(E)=2$ test where `ell(E)^2` diverges from `ell(E)` as `diag(16,8)` vs `diag(12,4)`). Add a dedicated mutation in `mutate_hodge_motives_bridge.py` squaring `ell(E)` in that term and confirm it is cleanly killed!
3. **P1-3 (`verify_hodge_motives_bridge.py` lines 1366–1377 + `mutate_hodge_motives_bridge.py`):** Test exponential linearity away from `v_0 ∈ {0, 1}` (e.g., add scaled and mixed vectors such as `v = (2, 0, 0)` at `z = 1` where `z^2 v_0^2` gives `(2, 4, 4)` vs true `(2, 4, 2)`). Add a dedicated mutation replacing `z^2 v_0` with `z^2 v_0^2` and confirm it is cleanly killed!
4. **P1-4 (`verify_hodge_motives_bridge.py` lines 1173–1185 + `mutate_hodge_motives_bridge.py`):** Compare `Q` entrywise against `-(S - cI)M_1` (not just diagonal/parity residues) so replacing `S - cI` with `S - (c-2)I` in the last factor of `Q` is caught immediately. Add a dedicated mutation for `S - (c-2)I` in the last factor of `Q` and confirm it is cleanly killed!

### P2 Closures
5. **P2-1 (`MANUSCRIPT.md` lines 226–232):** For real (possibly non-integer) $d$ in Lemma 2, define the normalized Gegenbauer polynomial with parameter $(h-2)/2$ ($h = d-1$) and take $V$ on $[-1, 1]$ with density proportional to $(1 - v^2)^{(h-4)/2}$ (citing DLMF 18.10.4 / Beta moments giving exact M:230), supplying the rigorous step for non-integral $h$ while keeping the integer-sphere geometric interpretation clear.
6. **P2-2 (`OPUS70_HODGE_MOTIVES_REPORT.md` lines 7–9):** Use `"closed positive cone"` in line 7 (matching `MANUSCRIPT.md:99`) and specify `"for each positive integer m, after clearing denominators"` and call the classes `"integral"` (matching `MANUSCRIPT.md:111–115`).
7. **P2-3 (`MANUSCRIPT.md` line 312):** Change `"exact optimum in every degree"` to `"exact optimum with all degrees imposed"` (since degrees 0 and 1 alone do not force the upper bound).
8. **P2-4 (`run_r4.py` lines 74–87):** Add `report_name()` to the clean-room host-path and tracker scan loop (and keep `run_r4.py` working cleanly whether the report is named `OPUS70_HODGE_MOTIVES_REPORT.md` or `STUDY_REPORT.md` in a snapshot!). Ensure the clean-room gate passes cleanly on BOTH `MANUSCRIPT.md` and `OPUS70_HODGE_MOTIVES_REPORT.md` (verify zero synthetic leaks and zero false positives).

## Verification & Receipt (Mandatory)
1. Pure CPU (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
2. Run:
   - `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --write --jobs 4`
   - `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 4`
   - `sha256sum -c SHA256SUMS.txt` (all 6 files OK!)
   - Confirm `find . -name "__pycache__" -o -name "*.pyc"` is empty (`0`).
3. Write `REPAIR_OPUS70C_RECEIPT.md` summarizing the exact 4 P1 + 4 P2 closures (with line refs), exact new check & mutant totals (confirming `0` survivors, `0` misattributed, `0` exception-only), and exact `SHA256SUMS.txt` entries.
