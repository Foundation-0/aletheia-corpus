Complete the disk-backed ledgering, SHA-256 preregistration, and executive receipt for `LPI-205` (28-portal ML & CompSci wave + Master SOP-27 Why-Peel).

Inputs (all already complete on disk under `$HOME/Projects/expedition/scratch/portals/ml_wave_dec20/`):
- `SOP27_WHY_PEEL_ML_WAVE_DEC20.md` (347 lines, complete 6-section Master Why-Peel + Law-5 Math↔ML Convergence Matrix + Top 6 Stage-1 Experiments `EXP-ML205-01..06`)
- `RECEIPT_BATCH_A.md`, `RECEIPT_BATCH_B.md`, `RECEIPT_BATCH_C.md`, `RECEIPT_BATCH_D.md`, `RECEIPT_COPS_RECOVERY.md`

Steps:
1. Compute `sha256sum` and `wc -l` of `scratch/portals/ml_wave_dec20/SOP27_WHY_PEEL_ML_WAVE_DEC20.md`.
2. Write a crisp `<=35`-line executive receipt to:
   `$HOME/Projects/expedition/scratch/portals/ml_wave_dec20/RECEIPT_MASTER_SOP27_ML_WAVE.md`
   containing:
   - Exact line count & SHA-256 of `SOP27_WHY_PEEL_ML_WAVE_DEC20.md`
   - Verified T1–T4 bedrocks for Surprises A (`muat`), B (`siliglimmer`/`weird-silicon`/`REINFORCE-K`/`Nibbling`), C (Verification/Provers/`cops`), D (Looped LMs: `FERN`/`Inkling-2-Mini-Base`/`inky`)
   - Exact `EXACT_MAP` / `STRUCTURAL_OBSTRUCTION` / `NO_MAP` verdicts from Section 5 (verbatim operator names)
   - Concise 1-line summary of each Stage-1 experiment `EXP-ML205-01..06` (hypothesis, kill gate, compute cost)
3. Update `$HOME/Projects/expedition/cartography/frontier_portals.md`:
   - Append a structured `LPI-205` section logging ALL 28 excavated portals (URL/repo, primary verified finding, oracle/scope tag, link to batch report + `SOP27_WHY_PEEL_ML_WAVE_DEC20.md`).
4. Update `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`:
   - Count current open rows first! Enforce the **`<=25` open WIP cap** (`SOP-12`/`K-09`) by archiving/closing completed or superseded math rows (e.g., rows shipped in `math0#294..#297` or `formal-conjectures#10924`) 1-for-1 BEFORE adding `EXP-ML205-01` through `EXP-ML205-06`! Verify final open WIP count `<= 25`.
5. Append a clean SHA-256 Preregistration + `SOP-27` Why-Peel closure entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` recording:
   - `LPI-205` 28/28 portal excavation + `SOP27_WHY_PEEL_ML_WAVE_DEC20.md` SHA-256 (explicitly closing the 4 `SOP-25`/`SOP-27` surprise triggers across Batches A/B/C & `cops`)
   - SHA-256 preregistration of `EXP-ML205-01..06`
   - `Foundation-0/math0#297` (`c5b02621`, 268 Lean 4.36.0 theorems, `qwen/qwen4-max` Round-3 blinded audit `VERDICT=PASS`, shipped live)
6. Run `$HOME/.local/bin/aletheia audit-check $HOME/Projects/expedition/verification/AUDIT_LOG.md --safety-max-file-bytes 33554432` (remember: 1 path, no `--include-host-hygiene` on `AUDIT_LOG.md`, no `-I`) and verify `PASS` / exit 0!
7. Write a `<=15`-line ledger receipt to `$HOME/Projects/expedition/scratch/portals/ml_wave_dec20/RECEIPT_LEDGER_PREREG_ML205.md` with exact WIP count before/after, `AUDIT_LOG.md` SHA-256, and `audit-check` status.
