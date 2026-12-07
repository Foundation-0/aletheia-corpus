# Task: Fast M2c Verification & Receipt — `aletheia-vacuity-radar` (<120s, <10 turns)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero raw `/home/` paths. Do NOT retrain models or edit shared ledgers.

## Steps
1. Run `test_vacuity_radar.py` **`3x -I`** using `$HOME/.venvs/aletheia-gpu/bin/python3` (or system `python3` if stdlib-only):
   - `-I -B`, `-I -O -B`, `-I -B -W error` (fix ONLY trivial test/code bugs if any fail; never fake or weaken any metric!).
2. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m2_vacuity_radar --safety-scan` — verify PASS (`0` bare asserts, `0` leaks).
3. Verify `sha256sum -c SHA256SUMS` inside `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/` and confirm `WEIGHTS=0` inside `track-s254-aletheia-micromodels/m2_vacuity_radar/`.
4. Read `track-s254-aletheia-micromodels/m2_vacuity_radar/STAGE_M2_VERDICT.json` and write a crisp **`<= 18 line`** receipt to `scratch/M2B_VACUITY_TRAIN_RECEIPT.md` containing:
   - Exact 4-model test metrics (`B0_regex`, `B1_tfidf_linear`, `B2_struct_mlp`, `M2_vacuity_radar`): overall macro-F1/AUROC, **`obfuscated` recall/precision/F1**, **`real_audit_catch` recall**, and **Top-3 line-span hit rate**.
   - Promoted model params, INT8 size (`MiB`), CPU p50/p99 latency (`ms`), INT8 agreement, exact `KG-1..KG-3` verdicts (`PASS`/`PARTIAL`/`FAIL` honestly!).
   - `3x -I` test count & PASS/FAIL, `audit-check` PASS/FAIL, `SHA256SUMS` PASS/FAIL, and SHA-256s of `STAGE_M2_VERDICT.json`, `STAGE_M2_REPORT.md`, `vacuity_infer.py`, and INT8 checkpoint.
