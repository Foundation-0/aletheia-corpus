# Task: Close M5 (`aletheia-lean-triage`) Blinded Audit P1 & P2 Items — ZERO Retrain (<= 6 Turns!)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only, ZERO model retraining, `WEIGHTS=0` & `ELF=0` in `expedition/`, zero raw `/home/` paths.

## Steps (<= 6 turns!)
1. Read `verification/reports/M5_BLIND_AUDIT_SUMMARY.md` (`4.1 KB`) in Turn 1 to inspect every P1 & P2 finding verbatim.
2. Fix EVERY P1 & P2 finding cleanly in `track-s254-aletheia-micromodels/m5_lean_triage/` (including verifying `config.json` SHA-256 against `SHA256SUMS` at load time in `lean_triage_infer.py` + any `O_NOFOLLOW` / file-level split-disjointness assertion in `test_lean_triage.py` + doc rigor notes in `STAGE_M5_REPORT.md` — NEVER retrain or alter exported weights!).
3. Run ALL verification gates:
   - `test_build_lean_corpus.py` & `test_lean_triage.py` **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error` via `$HOME/.venvs/aletheia-gpu/bin/python3`) — ALL PASS (`0` bare `assert`s)!
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m5_lean_triage --safety-scan` — PASS!
   - `(cd $HOME/hf-releases/aletheia-micromodels/m5-lean-triage && sha256sum -c SHA256SUMS)` — ALL OK!
4. Append 1-line `S254-M5-VERIFIED` to `verification/AUDIT_LOG.md` & write `<= 12 line` receipt `scratch/M5_SEAL_RECEIPT.md` listing each P1/P2 closed, exact `3x -I` test counts, `audit-check` PASS, `SHA256SUMS` OK, and SHA-256s of modified files.
