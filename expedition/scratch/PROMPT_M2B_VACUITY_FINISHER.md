# Task: Stage M2b Finisher — Verify, Run `3x -I` + R5 + `audit-check`, & Write Report/Receipt for `aletheia-vacuity-radar`

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero raw `/home/` paths, `WEIGHTS=0` in `expedition/`, do NOT modify shared ledgers yet.

## Context
The previous run already trained all 4 models and wrote:
- `track-s254-aletheia-micromodels/m2_vacuity_radar/STAGE_M2_VERDICT.json`
- `track-s254-aletheia-micromodels/m2_vacuity_radar/vacuity_infer.py`
- `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/` checkpoint files (check what is already exported!)

## Steps (Finish in <240s, <15 turns!)
1. Inspect `track-s254-aletheia-micromodels/m2_vacuity_radar/` and `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/` + `STAGE_M2_VERDICT.json`.
   - Check every metric honestly (overall F1/AUROC, `ast_mutant_obfuscated` recall/precision/F1 vs `B0_regex`'s `0.099` and `B1_tfidf_linear`, `real_audit_catch` recall, Top-3 line-span hit rate, INT8 size `<=20 MiB`, CPU p50/p99 latency, INT8 vs FP32 agreement).
   - Do NOT retrain unless a file/artifact is genuinely missing or broken! If `STAGE_M2_VERDICT.json` shows an honest `PARTIAL` or `FAIL` on any sub-gate, report it with 100% Law-3 honesty (never massage metrics!).
2. Ensure `track-s254-aletheia-micromodels/m2_vacuity_radar/test_vacuity_radar.py` exists (`0` bare `assert`s) and tests:
   - Live `vacuity_infer.py` CLI smoke on clean verified script vs injected obfuscated `V01` (`alias_eq`), `V05` (`float_in_Q`), & `V10` (`lean_sorry`)
   - `R5` corrupted checkpoint SHA fail-closed
   - `R5` shuffled-label null check (either verified in `STAGE_M2_VERDICT.json` or live probe)
   - Zero-path / schema checks on `STAGE_M2_VERDICT.json` and `SHA256SUMS` verification on `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/`
   - Run **`3x -I`** (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `-I -O -B`, `-I -B -W error` — or system `python3` if `vacuity_infer.py` is stdlib/pure!) — ALL PASS!
3. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m2_vacuity_radar --safety-scan` — fix any hygiene/safety issues (`0` bare asserts, `0` `/home/` leaks) until PASS!
4. Write `track-s254-aletheia-micromodels/m2_vacuity_radar/STAGE_M2_REPORT.md` (clean Law-4/Law-5 technical report, exact 4-model comparison table, honest strengths & limits).
5. Write `scratch/M2B_VACUITY_TRAIN_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
   - Exact 4-model test table (`B0_regex`, `B1_tfidf_linear`, `B2_struct_mlp`, `M2_vacuity_radar`) on overall, `obfuscated`, `real_audit_catch`, and Top-3 line-span hit rate.
   - Params, INT8 size (`MiB`), CPU p50/p99 latency (`ms`), INT8 agreement, `KG-1..KG-3` exact verdicts.
   - `3x -I` + `R5` + `audit-check` results + SHA-256s of `STAGE_M2_VERDICT.json`, `STAGE_M2_REPORT.md`, `vacuity_infer.py`, and INT8 checkpoint.
