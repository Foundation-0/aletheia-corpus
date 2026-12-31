# Blinded Final Delta-2 Audit Brief — F_4 81D->29D Reduction & Glennie G_8 Vector Supremum

## Scope & Protocol (Read-Only Snapshot)
- Working directory (read-only snapshot, DO NOT modify any snapshot file; use `/tmp` for temporary scripts and delete all `/tmp` scratch files before exiting):
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/f4_glennie_reduction_delta2_audit`
- Files in snapshot:
  - `MANUSCRIPT.md`, `REPORT.md`, `verify_f4_glennie_reduction.py`, `mutate_f4_glennie_reduction.py`, `run_r4.py`, `R4_RECEIPT.json`, `SHA256SUMS.txt`
- Output verdict file (ONLY file you should write outside `/tmp`):
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/f4_glennie_reduction_delta2_audit_verdict.md`

## Focused Delta-2 Verification Scope
The prior independent delta audit closed 15/19 earlier items (`P0.1` $\kappa$ criterion passed `314/314` trials, all sharp constants and `81D->29D` reduction confirmed, `P1: 0`) and left ONLY 4 specific items (`P0.5`, `P2.3`, `P2.7`, `P2.10`). Verify rigorously that ALL 4 are cleanly closed with ZERO regressions:
1. **`P0.5` (`MANUSCRIPT.md` §6 & `REPORT.md`):** Confirm `max(0, r - 2)` is qualified as exact for unrestricted binary residuals using homogeneity and divisibility alone, and an upper bound for invariant restrictions at a fixed pair `(A, B)` and frame (with the `F(A,B,C) = disc(C) + Q_8(A,B,C) det(C_0)` witness at `A = B = 0`, `n = 6, m = 1, r = 3`, invariant nullity `0`, verified independently in `/tmp` Python with zero shared code!).
2. **`P2.3` (`REPORT.md`):** Confirm boundary injectivity wording matches Theorem 6 (`injective on the open stratum and potentially redundant elsewhere`, accurately handling the simultaneous diagonal stratum with simple ordered `C`).
3. **`P2.7` (`verify_f4_glennie_reduction.py`, `mutate_f4_glennie_reduction.py`, `run_r4.py`):**
   - Independently run `sha256sum -c SHA256SUMS.txt` before & after replay and `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 4`.
   - Confirm `83/83` checks (`2,682` items) and **`162/162` official mutants killed** (`0` survivors, `0` misattributed, `0` exception-only).
   - Independently test BOTH previously surviving fresh mutations (`d(Re delta)` replacing `d(Im delta)` and `b - c` replacing `a - c` in `Delta`) plus **4 additional fresh adversarial mutations** on temporary `/tmp` copies of `verify_f4_glennie_reduction.py` (6 fresh mutations total) to confirm `6/6` killed and zero regressions!
4. **`P2.10` (`MANUSCRIPT.md` §8 & `REPORT.md`):** Confirm both Fox (`arXiv:2211.01073v3`) references cite `Theorem 6.3, equation (6.11), p. 18` and retain the conservative `N1` tag.
5. **Host Hygiene:** `--jobs 4` max, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`, confirm zero `__pycache__`, snapshot untouched, delete all `/tmp` scratch files before writing the verdict.

## Required Verdict Format
Start `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/f4_glennie_reduction_delta2_audit_verdict.md` with EXACT header lines:
```
VERDICT: PASS | PASS_WITH_FIXES | FAIL
P0: <int> | P1: <int> | P2: <int>
```
