# Task: Close M2-v2 Blinded Audit Defects, Run `3x -I` + `audit-check`, & Emit Receipt (`aletheia-vacuity-radar`)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=4`), `WEIGHTS=0` & `ELF=0` in `expedition/`, zero raw `/home/` paths.

## Steps (<= 12 turns!)
1. Read `verification/reports/M2_V2_BLIND_AUDIT_SUMMARY.md` (`5.1 KB`) and `track-s254-aletheia-micromodels/m2_vacuity_radar/STAGE_M2_VERDICT.json` (`4.1 KB`) in Turn 1!
2. Address EVERY P0/P1/P2 defect listed in `M2_V2_BLIND_AUDIT_SUMMARY.md` honestly (fix `test_vacuity_radar.py`, `vacuity_infer.py`, `STAGE_M2_REPORT.md`, and ONLY re-run fast `train_vacuity_v2.py` if a genuine P0 training/export bug was identified; NEVER fake or weaken a check or hide a weak slice!).
3. Run ALL verification gates:
   - `test_build_vacuity_corpus.py` & `test_vacuity_radar.py` **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error` via `$HOME/.venvs/aletheia-gpu/bin/python3`) — ALL PASS (`0` bare `assert`s, aligned re-derivation `<= 1e-4`!)
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m2_vacuity_radar --safety-scan` — PASS!
   - `(cd $HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar && sha256sum -c SHA256SUMS)` — ALL OK!
4. Update `STAGE_M2_REPORT.md` to match `STAGE_M2_VERDICT.json` cleanly, append M2-v2 status row to `verification/AUDIT_LOG.md` & `cartography/EXPERIMENTATION_QUEUE.md`, and write `scratch/M2_V2_VACUITY_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
   - Blinded audit verdict & exact P0/P1/P2 defects found + closed.
   - Full 4-model held-out `test` table (`B0_regex`, `B1_tfidf_linear`, `B2_struct_mlp`, `M2_vacuity_radar`): overall macro-F1/AUROC, `obfuscated` recall/F1, **aligned `real_audit_catch` (`n=64`) recall/F1**, `real_clean` FPR, line Top-3 hit.
   - Promoted model params, INT8 MiB, CPU p50/p99 ms, INT8 agreement, honest `KG-1..KG-3`, `3x -I` + `audit-check` + `SHA256SUMS` PASS, and SHA-256s.
