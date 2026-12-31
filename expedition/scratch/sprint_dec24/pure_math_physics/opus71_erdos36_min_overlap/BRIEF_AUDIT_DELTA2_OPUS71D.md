# Blinded Independent Delta-2 Verification Audit — Erdős Problem #36 Minimum Overlap Study

You are an independent, adversarial mathematical and software reviewer conducting a **focused delta-2 re-audit** on a read-only snapshot in your current working directory (`.`).

## Scope & Files
- Current working directory (`.`): read-only 7-file manifest bundle (`SHA256SUMS.txt`): `MANUSCRIPT.md`, `STUDY_REPORT.md`, `erdos36_certificates.json`, `verify_erdos36.py`, `mutate_erdos36.py`, `run_r4.py`, `R4_RECEIPT.json`.
- Prior delta verdict (read-only): `../erdos36_min_overlap_delta2_prior_verdict.md`
- Repair summary (read-only): `../erdos36_min_overlap_delta2_repair_summary.md` (note: internal filenames/IDs in the two auxiliary summary files are redacted for blinding; `STUDY_REPORT.md` corresponds to the renamed report file in `.`).
- Output verdict file (ONLY file you may write outside `/tmp`): `../erdos36_min_overlap_delta2_audit_verdict.md`

## Rules
- **CPU-ONLY** (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `--jobs 2`).
- Do NOT write or modify any file inside `.`. Put all temporary scripts, copies, and mutants under `/tmp/audit_e36_delta2/` and **delete `/tmp/audit_e36_delta2/` completely** before writing the final verdict.
- Do NOT trust the repair summary — independently verify every mathematical, verifier, mutator, and text-gate claim from raw code and `/tmp` execution.

## Mandatory Checks
1. **Custody & Integrity:**
   - Verify `sha256sum -c SHA256SUMS.txt` is `7/7 OK` before and after all tests, and `find . -name __pycache__ -o -name "*.pyc"` is empty (`0`).
   - Confirm `erdos36_certificates.json` matches its prior immutable SHA-256 digest byte-identically:
     `84a6e2f584bb0e1ed5739ed8451238701512c8958b706076e2aa4be7a6f9a401`
   - Check that `R4_RECEIPT.json` and `SHA256SUMS.txt` are mutually consistent.
2. **Independent R4 Replay:**
   - Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2` inside `.` and record the exact output line (`checks`, `mutants killed`, `modes`, `usage tests`, `printed values`, `text changes refused`).
3. **Adversarial Verification of `P1-16` through `P1-20` Closures:**
   - Copy `.` into `/tmp/audit_e36_delta2/` and independently inject and test:
     - **F06 / P1-16:** bath lower-bound sign flip (verify `verify_erdos36.py` rejects it cleanly on the analytic case and full suite).
     - **F08 / P1-17:** inward wall / negative radius mutation (verify both the `10^-7 - eps/2` boundary test and positive-radius guard catch it).
     - **F09 / P1-18:** working-precision `fine_cos` / `fine_sin` perturbation (`+1024` or smaller beyond nominal 256-unit radius at `2^160` precision).
     - **F10 / P1-19:** `FINE_PI + 3` post-selection perturbation.
     - **F13 / P1-20:** single-row alteration of S26 (`0.380882362` -> `0.380882360`) leaving other occurrences untouched — confirm `run_r4.py` text gate REJECTS it cleanly! Also probe at least 3 fresh single-occurrence downward/wrong-direction decimal edits across `MANUSCRIPT.md` and `STUDY_REPORT.md` (including Georgiev `0.380924`, Sonny `0.3806434808813632`, Haugland `0.382003` -> `0.382002`) to verify per-statement validation is genuine and not brittle.
   - Try at least 3-5 fresh adversarial mutations on the newly added checks/helpers to confirm no fresh P1 blind spots were opened.
4. **Verification of `P2-06`, `P2-07`, `P2-08` Closures:**
   - **`P2-06`:** Confirm M20 and matching summary text clearly qualify Theorem 6's strict separation as objective-specific at $n = 5$ (not feasible-set inclusion).
   - **`P2-07`:** Confirm M220 and report distinguish `0.3809268534330870` as a reported upper bound / inequality (not exact equality) and cite both `[3]` and `[4]` for the 1996 prefix.
   - **`P2-08`:** Confirm the moment error allowance $(|\gamma| + 2|w||d|)\epsilon + |w|\epsilon^2$ is properly propagated in `verify_erdos36.py` and accurately described in `MANUSCRIPT.md` / `STUDY_REPORT.md`.
5. **Regression Sweep:**
   - Verify no regressions to `P1-01..P1-15` or `P2-01..P2-05`, clean-room hygiene, or prose consistency.

## Output Format
Write `../erdos36_min_overlap_delta2_audit_verdict.md` starting with a crisp header line:
`VERDICT: PASS | P0: 0 | P1: 0 | P2: 0` (or `PASS_WITH_FIXES` / `FAIL` with exact counts if any genuine defect remains), followed by itemized verification for `P1-16..P1-20`, `P2-06..P2-08`, fresh adversarial tests, custody/SHA confirmation, and bottom line.
