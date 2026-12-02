# Task: Extract M3 Blinded Audit, Close Defects, Verify `3x -I` + `audit-check`, & Emit Receipt (`aletheia-operator-fingerprint`)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=4`), `WEIGHTS=0` & `ELF=0` in `expedition/`, zero raw `/home/` paths.

## Steps (<= 10 turns!)
1. Run ONE short Python script (`python3 -I -B`) parsing `scratch/M3_BLIND_AUDIT_vibe.log` (JSON array → extract final assistant message text verbatim), saving to `verification/reports/M3_BLIND_AUDIT_SUMMARY.md` (normalizing raw home paths to `$HOME`) and printing it to stdout.
2. Read `track-s254-aletheia-micromodels/m3_operator_fingerprint/STAGE_M3_VERDICT.json` (`7bf9119422ca`).
3. Close EVERY P0/P1/P2 defect reported in `M3_BLIND_AUDIT_SUMMARY.md` cleanly (`test_operator_fingerprint.py`, `operator_infer.py`, `STAGE_M3_REPORT.md` — ONLY re-run `train_operator_v2.py` if a genuine P0 training/export bug was identified; NEVER fake or weaken a check!).
4. Run ALL mechanical gates:
   - `test_build_operator_corpus.py` & `test_operator_fingerprint.py` **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error` via `$HOME/.venvs/aletheia-gpu/bin/python3`) — ALL PASS (`0` bare `assert`s, aligned re-derivation `<= 1e-4`!)
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m3_operator_fingerprint --safety-scan` — PASS!
   - `(cd $HOME/hf-releases/aletheia-micromodels/m3-operator-fingerprint && sha256sum -c SHA256SUMS)` — ALL OK!
5. Update `STAGE_M3_REPORT.md` if needed, append M3 status row to `verification/AUDIT_LOG.md` & `cartography/EXPERIMENTATION_QUEUE.md`, and write `scratch/M3B_OPERATOR_TRAIN_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
   - Blinded audit verdict & exact P0/P1/P2 defects found + closed.
   - Full 4-model held-out `test` table (`B0_bm25_tfidf`, `B1_linear_siamese`, `B2_domain_adv_mlp`, `M3_operator_fingerprint`): overall AUROC/PR-AUC, **hard Law-5 smuggling slice AUROC/F1** (vs BM25 `0.0517`), unseen anchor `Recall@1`/`Recall@5`/`MRR`, neg Pearson `r`.
   - Promoted model params, INT8 MiB, CPU p50/p99 ms, INT8 cosine parity, honest `KG-1..KG-3`, `3x -I` + `audit-check` + `SHA256SUMS` PASS, and SHA-256s.
