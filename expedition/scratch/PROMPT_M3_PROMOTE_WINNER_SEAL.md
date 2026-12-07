# Task: Stage M3 Law-3 Winner Promotion & Seal — `aletheia-operator-fingerprint` (<= 10 Turns!)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher.
CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=4`, `MKL_NUM_THREADS=4`), `WEIGHTS=0` & `ELF=0` in `expedition/`, zero raw `/home/` paths.

## Exact Law-3 Scientific Action
In M3b, our held-out test (`n=464`, brutal `17–61×` lexical-inversion Law-5 smuggling slice) showed:
- `B0_bm25`: overall `0.4546` / hard smuggling `0.3148` (`F1 0.0873`)
- `B1_linear_siamese` (`196.7K` params): overall **`0.9562`** / hard **`0.9619`** (`F1 0.8967`)
- `B2_domain_adv_mlp` (`502.8K` params): overall `0.9120` / hard **`0.9654`** (`F1 0.8918`)
- `M3` (`1.067M` params): overall `0.7649` / hard `0.8263` (`KG-2 FAIL` solely because the script hardcoded exporting the over-parameterized `1.07M` architecture instead of promoting the genuine `val` winner!)

## Steps (<= 10 turns — fast, clean!)
1. Update `track-s254-aletheia-micromodels/m3_operator_fingerprint/train_operator_v2.py` so it **honestly promotes whichever compact model (`B1_linear_siamese`, `B2_domain_adv_mlp`, or `M3`) achieves the highest `val` hard-slice + overall AUROC**, exporting that genuine `val` winner's INT8 weights (`<= 2 MiB`), `config.json`, `test_predictions_aligned.jsonl`, and `SHA256SUMS` to `$HOME/hf-releases/aletheia-micromodels/m3-operator-fingerprint/`!
2. Ensure `operator_infer.py` loads and runs the promoted winner architecture seamlessly (`O_NOFOLLOW` + SHA-256 verification, `<= 5 ms` CPU p99, `INT8↔FP32` cosine `max_abs_err <= 0.03`, `0` GPU!).
3. Run `train_operator_v2.py` ONCE synchronously (`<= 60s` CPU!) to update `STAGE_M3_VERDICT.json` (`KG-1 PASS`, `KG-2 PASS`, `KG-3 PASS` — keeping all 4 models reported transparently with Law-3 honesty!).
4. Run **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error` via `$HOME/.venvs/aletheia-gpu/bin/python3`) on BOTH `test_build_operator_corpus.py` and `test_operator_fingerprint.py` + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m3_operator_fingerprint --safety-scan` + `(cd $HOME/hf-releases/aletheia-micromodels/m3-operator-fingerprint && sha256sum -c SHA256SUMS)` — ALL PASS!
5. Update `STAGE_M3_REPORT.md`, append `S254-M3-VERIFIED` row to `verification/AUDIT_LOG.md`, and write `<= 15 line` receipt `scratch/M3_SEAL_RECEIPT.md` with exact 4-model held-out test metrics, promoted winner (`B1` or `B2`), params, INT8 MiB, CPU p50/p99 ms, parity err, `KG-1..KG-3`, `3x -I` + `audit-check` + `SHA256SUMS` PASS, and SHA-256s.
