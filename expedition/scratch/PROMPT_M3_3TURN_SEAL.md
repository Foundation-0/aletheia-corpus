# Task: 3-Turn Fast Seal for M3 (`aletheia-operator-fingerprint`) — ZERO Retrain!

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only, ZERO model retraining, `WEIGHTS=0` & `ELF=0` in `expedition/`, zero raw `/home/` paths.

## Context
The prior run ALREADY promoted the genuine `val` winner and regenerated `track-s254-aletheia-micromodels/m3_operator_fingerprint/STAGE_M3_VERDICT.json` (`6c7e90206b22`, `6,019 B`)!

## STRICT 3-TURN PLAN (Finish in < 120s!)
- **Turn 1 (ONE single shell command):** Print `STAGE_M3_VERDICT.json`, run `test_build_operator_corpus.py` & `test_operator_fingerprint.py` **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error` via `$HOME/.venvs/aletheia-gpu/bin/python3`), run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m3_operator_fingerprint --safety-scan`, and run `(cd $HOME/hf-releases/aletheia-micromodels/m3-operator-fingerprint && sha256sum -c SHA256SUMS)`!
- **Turn 2 (Parallel writes/edits):** Fix ONLY what failed in Turn 1 (e.g., if `test_operator_fingerprint.py` needs syncing to the promoted winner schema — NEVER weaken or fake any check!), AND write BOTH `track-s254-aletheia-micromodels/m3_operator_fingerprint/STAGE_M3_REPORT.md` (matching `STAGE_M3_VERDICT.json` verbatim!) AND `scratch/M3_SEAL_RECEIPT.md` (`<= 14 lines`: exact 4-model held-out `test` table including `hard_auroc`/`hard_f1`/`Recall@5`, promoted winner name + params + INT8 MiB + p50/p99 ms + parity err, honest `KG-1..KG-3`, `3x -I` + `audit-check` + `SHA256SUMS` PASS, SHA-256s)!
- **Turn 3:** If you edited any test/code in Turn 2, re-run `3x -I` + `audit-check` once, append 1-line `S254-M3-VERIFIED` to `verification/AUDIT_LOG.md`, and stop immediately!
