# Focused Blinded Micro-Delta Verification: `langlands_shtuka_x_hg` (7 Final Items)

You are performing a fast, focused blinded verification of the read-only mathematical bundle in the current working directory. A prior full audit confirmed zero mathematical errors across all four axes (A, B, C, D) and left 1 attribution item (P1-1) plus 6 precision/packaging items (P2-1 through P2-6).

## Verification Checklist
Verify BOTH the read-only directory directly AND a writable copy in `/tmp` (remove your `/tmp` copy before exiting):
1. **Integrity & Read-Only Replay (`P2-6`):**
   - Run `sha256sum -c SHA256SUMS.txt` (8/8 OK).
   - Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2` **directly inside the read-only snapshot directory** -> confirm exit 0, zero permission errors, `PYCACHE=0`, 3-mode parity, zero survivors/misattributed/exception-only.
2. **`P1-1` (Hajdu & Tijdeman 2001 Prior Art & Scope Split on Theorem D):**
   - Confirm `MANUSCRIPT.md` Section 6, `STUDY_REPORT.md`, and the References section properly cite L. Hajdu and R. Tijdeman, *Algebraic aspects of discrete tomography*, J. reine angew. Math. 534 (2001), 119-128 (Theorem 1 & Remark 1), classify the unrestricted rectangular-grid kernel ideal and sharp-width mechanism as `N0`, and narrow `N1_prov` to the symmetric `(y-x)` refinement, symmetric threshold rank, and tensor-calibrated loss bridge.
3. **`P2-1` (Axis A Wording):**
   - Confirm `MANUSCRIPT.md` now says `"matrix units inside the diagonal blocks"` rather than `"diagonal matrix units"`.
4. **`P2-2` (Derived vs Input Fields + Exact Rank Tests):**
   - Confirm both `verify_langlands_hg.py` and `independent_checks.py` (with zero shared arithmetic helpers) independently compute the exact over-Q rank-29 Jacobian test (dropping to 28 on single deletions) AND representative integral facet-rank check (`26` linear / `25` affine), and that `STUDY_REPORT.md` honestly distinguishes computed mathematical fields (`55`) from specification fields (`11`).
5. **`P2-3` (Coordinated Edit Boundary & Minimum-Subset Binding):**
   - Confirm `STUDY_REPORT.md` explicitly states that internal digests detect uncoordinated edits only and that external manifest pinning provides tamper-evidence against coordinated re-sealing.
   - On the writable `/tmp` copy, verify changing `"Four"` to `"Five"` in the minimum-subset prose is rejected by `--check` AND refused on fresh `--write` (seals untouched).
6. **`P2-4` (Mutation Split & Observed Zero Counters) & `P2-5` (Bibliography & Traceable Public Sources):**
   - Confirm `mutate_langlands_hg.py`, `R4_RECEIPT.json`, and `STUDY_REPORT.md` report the explicit mutation split (`json`, `prose`, `math_code`, `fresh_write_refusal_probes`) and compute zero counters from observed runs rather than literal `0`s.
   - Confirm `MANUSCRIPT.md` has a traceable bibliography (Hajdu & Tijdeman, Coxeter, Conway & Smith, Jacobson, Springer & Veldkamp, Lemmens & Seidel, Delsarte-Goethals-Seidel) and zero vague unnamed local-report citations or internal tracking IDs.

## Output
Write a concise verdict (`<= 45 lines`) to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/langlands_hg_micro_verdict.md` starting on line 1 with:
`VERDICT: PASS | P0:0 | P1:0 | P2:0` (or `PASS_WITH_FIXES` / `FAIL` with exact counts).
Include a compact 7-row closure table (`P1-1`, `P2-1..P2-6`) plus the exact SHA-256 of `SHA256SUMS.txt`.
