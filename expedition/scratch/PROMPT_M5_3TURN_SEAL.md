# Task: 3-Turn Fast Seal for M5 (`aletheia-lean-triage`) — ZERO Retrain!

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only, ZERO model retraining, `WEIGHTS=0` & `ELF=0` in `expedition/`, zero raw `/home/` paths.

## STRICT 3-TURN PLAN (Reuse edits already on disk!)
- **Turn 1 (ONE shell command):** Inspect `git diff --stat track-s254-aletheia-micromodels/m5_lean_triage/ || ls -la track-s254-aletheia-micromodels/m5_lean_triage/`, grep `config.json` SHA check in `lean_triage_infer.py` / `train_lean_triage.py`, run `test_build_lean_corpus.py` & `test_lean_triage.py` **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error` via `$HOME/.venvs/aletheia-gpu/bin/python3`), run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m5_lean_triage --safety-scan`, and run `(cd $HOME/hf-releases/aletheia-micromodels/m5-lean-triage && sha256sum -c SHA256SUMS)`!
- **Turn 2:** Close ONLY any remaining P1/P2 item from `verification/reports/M5_BLIND_AUDIT_SUMMARY.md` that wasn't already closed in Turn 1 (config.json SHA-256 verification against `SHA256SUMS` at load time, file-level split disjointness check, report notes) AND write `scratch/M5_SEAL_RECEIPT.md` (`<= 12 lines`: P1/P2 fixes verified, exact `3x -I` counts, `audit-check` PASS, `SHA256SUMS` OK, SHA-256s)!
- **Turn 3:** If you edited any code/tests in Turn 2, re-run `3x -I` + `audit-check` once, append 1-line `S254-M5-VERIFIED` to `verification/AUDIT_LOG.md`, and stop immediately!
