# Task: M4 Seal Finisher — Complete `STAGE_M4_REPORT.md`, `3x -I`, & `audit-check` (<= 6 turns, ZERO retrain!)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only, ZERO model retraining, `WEIGHTS=0` & `ELF=0` in `expedition/`, zero raw `/home/` paths.

## Steps (<= 6 turns — reuse edits from prior run!)
1. In ONE shell command inspect `ls -la track-s254-aletheia-micromodels/m4_steelman_lens/` and verify:
   - zero raw `/home/` paths in `STAGE_M4_VERDICT.json` (and `KG-3` updated from `pending_test_run` once verified!)
   - no `weights_only=False` in `steelman_infer.py` (safe JSON/INT8 or `weights_only=True` load with SHA-256 + `O_NOFOLLOW`!).
2. Write `track-s254-aletheia-micromodels/m4_steelman_lens/STAGE_M4_REPORT.md` matching `STAGE_M4_VERDICT.json` verbatim (`599,560` params, `0.6277 MiB` INT8 `agree=1.0`, `0.230/0.315 ms` p50/p99 CPU, real `n=551` L2/L5 `0.7658/0.8243`, overall `n=589` `0.7569/0.8355`, beating `B0`/`B1`/`B2` on BOTH heads; honest caveats on `L5-overall 0.8355` vs `0.8726` stretch, real-only `L5_SMUGGLING support=1`, and `acc_confident=0.798`).
3. Run **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error` via `$HOME/.venvs/aletheia-gpu/bin/python3`) on BOTH `test_build_steelman_corpus.py` and `test_steelman_lens.py` + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m4_steelman_lens --safety-scan` + `(cd $HOME/hf-releases/aletheia-micromodels/m4-steelman-lens && sha256sum -c SHA256SUMS)` — ALL PASS!
4. Append `S254-M4-VERIFIED` row to `verification/AUDIT_LOG.md` & write `<= 12 line` receipt `scratch/M4_SEAL_RECEIPT.md` with exact `3x -I` count, `audit-check` PASS, `SHA256SUMS` OK, exact metrics, and SHA-256s.
