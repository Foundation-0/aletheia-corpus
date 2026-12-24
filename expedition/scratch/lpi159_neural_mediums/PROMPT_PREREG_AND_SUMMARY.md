# LPI-159 Mechanical Preregistration Logging + Stage-1 R4 Verification & Summary

## Tasks
1. **Compute exact SHA-256 & Log Preregistration (`SOP-12`):**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi159_neural_mediums/PREREG_LPI159_NEURAL_MEDIUMS.md` and compute its exact `sha256sum`.
   - Append a clean, properly formatted `LPI-159` preregistration entry (`PREREG-LPI-159-V1`, timestamp, exact SHA-256, hypotheses H1-H4 & kill gates K1-K4, novelty `N0`, strictly non-Claude `H4`) into:
     * `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` (follow existing formatting at the tail of the file)
     * `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (register `LPI-159` as `ALIVE` following existing format)
     * `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (add `LPI-159` Stage-1/Stage-2 entry while preserving WIP <= 25)
2. **Verify `3x R4` Parity & Summarize `STAGE1_MEDIUMS_VERDICT.json`:**
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi159_neural_mediums/probe_lpi159_mediums.py` to confirm `0` bare `assert` statements (use Python AST check).
   - Run `3x R4` verification with `CUDA_VISIBLE_DEVICES=""` using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3`:
     * `-I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi159_neural_mediums/probe_lpi159_mediums.py`
     * `-I -O -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi159_neural_mediums/probe_lpi159_mediums.py`
     * `-I -B -W error [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi159_neural_mediums/probe_lpi159_mediums.py`
     (Confirm all 3 exit 0 and check if outputs match; note runtime and any warnings/errors honestly.)
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi159_neural_mediums/STAGE1_MEDIUMS_VERDICT.json` and write a crisp, honest **<=30-line** summary to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi159_neural_mediums/SUMMARY_VIBE_STAGE1.md` containing:
     * Exact parameter counts for every model in Exp 1, Exp 2, Exp 3
     * Exact OOD metrics (mean +/- std across seeds) for Exp 1A, 1B, 2A (all 3 arithmetic tasks + `ValuationOnlyAblation` negative control), 3A (OOD depth, asymmetry, cycle contradiction), and 3B (exact-Q Tripod wall)
     * Explicit PASS / PARTIAL / FALSIFIED verdict against each preregistered kill gate `K1`, `K2`, `K3`
     * `3x R4` exit codes, bare-assert count, and SHA-256 of `probe_lpi159_mediums.py` and `STAGE1_MEDIUMS_VERDICT.json`.
3. **Run Ledger Sanity Check:**
   - Run `PYTHONDONTWRITEBYTECODE=1 [REDACTED_SECRET:unix_home_path]/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md --safety-max-file-bytes 33554432` (and verify clean exit 0).
   - Write a <=10-line completion receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi159_neural_mediums/PREREG_LOGGING_RECEIPT.md`.
