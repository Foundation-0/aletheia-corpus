# Task: Fast Vectorized CPU Training & Aligned Verification — M2-v2 (`aletheia-vacuity-radar`)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher.
**STRICT HARDWARE GUARD:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=8`, `MKL_NUM_THREADS=8`) via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`. Keep `WEIGHTS=0` & `ELF=0` in `expedition/` (all weights in `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/`). Zero raw `/home/` paths. Do NOT edit shared ledgers yet.

## Speed Engineering Directive (WHY prior run timed out at 900s — FIX THIS FIRST!)
The upgraded v2 corpus (`vacuity_corpus_v2.jsonl`, `1,915` examples, `143` track groups, clean real catches stratified `192 / 64 / 64`) is ALREADY on disk!
The prior run timed out because `train_vacuity_radar.py` ran slow per-sample loops on CPU.
**MANDATORY SPEEDUP:**
1. Pre-tokenize & tensorize ALL `1,915` examples ONCE into padded PyTorch tensors `(N, max_lines, max_toks)` + `(N, max_lines, struct_dim)` BEFORE the epoch loop!
2. Set `torch.set_num_threads(8)`, `batch_size=64`, `epochs=15` (with cosine LR & early stopping on `val` macro-F1), compact fast architecture (`~0.8M–1.5M` params, `<= 3 MiB` INT8!) — verify with a quick print that 1 epoch takes **`<= 3 seconds`** on CPU so ALL 3 seeds (`[42, 137, 2026]`) + `B0`/`B1`/`B2` finish in **`< 150 seconds` total**!!

## Strict Alignment & Verification Requirements
1. Compute EVERY held-out `test` metric (`overall` macro-F1/AUROC, `ast_mutant_direct`, `ast_mutant_obfuscated` recall/precision/F1, **`real_audit_catch` (`n=64`) recall/precision/F1**, `real_clean` FPR, and Top-3 line-span hit rate) strictly from **explicit `(example_id -> y_true, y_pred, p_vacuous)` aligned dicts**!
2. Save `test_predictions_aligned.jsonl` + INT8 weights + `config.json` + `SHA256SUMS` to `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/`.
3. Update `test_vacuity_radar.py` (`0` bare `assert`s) to independently re-derive ALL `STAGE_M2_VERDICT.json` metrics from `test_predictions_aligned.jsonl` (`<= 1e-4` tolerance) PLUS live `vacuity_infer.py` INT8 smoke checks, `R5` shuffled-label null, `R5` corrupted checkpoint SHA fail-closed!
4. Run **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error`) on BOTH `test_build_vacuity_corpus.py` and `test_vacuity_radar.py` + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m2_vacuity_radar --safety-scan` + `sha256sum -c SHA256SUMS` — ALL PASS!
5. Update `STAGE_M2_REPORT.md` & write `scratch/M2_V2_VACUITY_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
   - Full 4-model held-out `test` table (`B0_regex`, `B1_tfidf_linear`, `B2_struct_mlp`, `M2_vacuity_radar`) covering overall F1/AUROC, `obfuscated` recall/F1, **aligned `real_audit_catch` (`n=64`) recall/F1**, `real_clean` FPR, and line Top-3 hit.
   - Params, INT8 MiB, CPU p50/p99 ms, INT8 agreement, train wall-clock seconds, honest `KG-1..KG-3`, `3x -I` + alignment re-derivation + `audit-check` PASS, and SHA-256s.
