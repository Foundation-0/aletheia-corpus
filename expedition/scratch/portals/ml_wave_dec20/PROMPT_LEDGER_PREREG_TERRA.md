Complete the 3 disk-backed ledger updates for `LPI-205` (plus `Foundation-0/math0#297` and `1337isnot1337/cops#212`) quickly and cleanly!

`RECEIPT_MASTER_SOP27_ML_WAVE.md` is ALREADY written on disk (16 lines) — read ONLY `RECEIPT_MASTER_SOP27_ML_WAVE.md` and `RECEIPT_BATCH_{A,B,C,D}.md` + `RECEIPT_COPS_RECOVERY.md` (do NOT read the huge 40 KB logs!).

Steps (finish in <120s):
1. Append a concise, structured `LPI-205` entry to `$HOME/Projects/expedition/cartography/frontier_portals.md` logging ALL 28 excavated ML/CS portals (URL/repo, primary finding, oracle/scope tag, pointer to `scratch/portals/ml_wave_dec20/SOP27_WHY_PEEL_ML_WAVE_DEC20.md` SHA-256 `56f320249f69c60683bda68c1100f88fe8601fabbabd7408299dcab628aeea1c`).
2. Update `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`:
   - Count current open WIP rows FIRST. Strictly enforce the **`<=25` open WIP cap** (`SOP-12`/`K-09`) by closing/archiving completed math rows (e.g., shipped `math0#294..#297`, `formal-conjectures#10924`) 1-for-1 BEFORE adding `EXP-ML205-01` through `EXP-ML205-06`! Confirm final open count `<= 25`.
3. Update `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` with:
   - `Foundation-0/math0#297` (`c5b02621`, 268 Lean 4.36.0 theorems, `VERDICT=PASS`, LIVE)
   - `1337isnot1337/cops#212` (closes claim issue `#211`, `8b21e95c`, Python+C17 Lean `112` parity, `VERDICT=PASS`, LIVE)
4. Append a clean SHA-256 Preregistration + `SOP-27` Why-Peel closure entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` recording:
   - `LPI-205` 28/28 portals + `SOP27_WHY_PEEL_ML_WAVE_DEC20.md` (`56f32024...`, closing all 4 `SOP-25`/`SOP-27` surprise triggers)
   - SHA-256 preregistration of `EXP-ML205-01..06` (`ml205_stage1.py` SHA-256 `162612c96253b3e49fd605b272dc1c598046188260998b25364fcf8275ef9519`, seed 205)
   - `Foundation-0/math0#297` (`c5b02621`, `qwen/qwen4-max` Round-3 blinded audit `VERDICT=PASS`) and `1337isnot1337/cops#212` (`8b21e95c`, `vibe/mistral-5-0-nano` blinded parity audit `VERDICT=PASS`).
5. Run `$HOME/.local/bin/aletheia audit-check $HOME/Projects/expedition/verification/AUDIT_LOG.md --safety-max-file-bytes 33554432` (NO `-I`, NO `--include-host-hygiene` on `AUDIT_LOG.md`) and verify exit code 0!
6. Write a crisp `<=15`-line receipt to `$HOME/Projects/expedition/scratch/portals/ml_wave_dec20/RECEIPT_LEDGER_PREREG_ML205.md` with open WIP count before/after, `AUDIT_LOG.md` SHA-256, and `audit-check` exit code.
