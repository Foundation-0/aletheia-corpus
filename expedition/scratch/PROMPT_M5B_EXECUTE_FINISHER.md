# Task: M5b Execute & Verify Finisher — `aletheia-lean-triage` w/ Ergo `ReLU²` Micro Sigmoid-MoE (<= 10 Turns!)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher.
CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=4`, `MKL_NUM_THREADS=4`) via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`. Keep `WEIGHTS=0` & `ELF=0` in `expedition/` (all weights/preds in `$HOME/hf-releases/aletheia-micromodels/m5-lean-triage/`). Zero raw `/home/` paths. Do NOT edit `build_lean_corpus.py` or shared ledgers yet.

## Steps (<= 10 turns — reuse whatever the prior run already wrote!)
1. In ONE shell command inspect `ls -la track-s254-aletheia-micromodels/m5_lean_triage/ $HOME/hf-releases/aletheia-micromodels/m5-lean-triage/` (reuse existing `train_lean_triage.py`, `lean_triage_infer.py`, `test_lean_triage.py` if present!).
2. Ensure `train_lean_triage.py` runs fast (`<= 60s` total CPU! `batch_size=64`, `epochs=16`, 3 seeds `[42, 137, 2026]`) comparing:
   - `B0_length_heur`, `B1_tfidf_linear`, `B2_dense_mlp`, and **`M5_ergo_micro_moe`** (`ReLU²` 8 micro-experts top-2 sigmoid + `sqrt(2)` scale + aux-free `router_bias` + shared `ReLU²` expert + per-expert output RMSNorm!).
   - Honestly promote whichever model wins `val` `proof_tier` + `tactic_family` macro-F1 (zero cherry-picking!), export `<= 4 MiB` INT8 + `config.json` + `test_predictions_aligned.jsonl` + `SHA256SUMS` + `STAGE_M5_VERDICT.json` (including same-architecture `R5` shuffled-label null fit on `train`!).
3. Run `train_lean_triage.py` ONCE synchronously if `STAGE_M5_VERDICT.json` is not yet generated.
4. Run **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_build_lean_corpus.py` & `test_lean_triage.py` (exact aligned re-derivation `<= 1e-4`, INT8 parity `>= 98%`, live CLI `--lean-file` smoke, corrupted-SHA fail-closed!) + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m5_lean_triage --safety-scan` + `(cd $HOME/hf-releases/aletheia-micromodels/m5-lean-triage && sha256sum -c SHA256SUMS)` — ALL PASS!
5. Write `STAGE_M5_REPORT.md` & `scratch/M5B_LEAN_TRIAGE_RECEIPT.md` (`<= 18 lines`, terse, zero bloat) with full 4-model held-out `test` table (`proof_tier` macro-F1/AUROC, `tactic_family` macro-F1, `proof_lines` MAE), promoted winner, params, INT8 MiB, CPU p50/p99 ms, INT8 agreement, honest `KG-1..KG-3`, `3x -I` + `audit-check` PASS, and SHA-256s.
