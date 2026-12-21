You are **RESUMING Wave 1B-2 (`Qwen3-0.6B-diffusion-mdlm-v0.1` Paper 2 x Paper 3 Braided Surgical Quantization + Non-Pad Long-Horizon DSSC)** right where your previous run timed out at `1800s` inside `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/qwen3-0.6b-braid-exp/`.

### Critical Resume Instructions (DO NOT Recompute Finished Work!)
1. Inspect `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/qwen3-0.6b-braid-exp/` (`finish.sh`, `audit.py`, `kl_*.json`, `layers.json`, `FP.jsonl`, `Base.jsonl`, `*.safetensors`, `kernel.so`, etc.) and see exactly which artifacts and generation runs are ALREADY completed vs remaining!
2. Keep ALL valid already-completed files (`gram.safetensors`, `layers.json`, `kl_*.json`, `FP.jsonl`, `Base.jsonl`, `kernel.so`, checkpoints) untouched — ONLY run the remaining uncompleted evaluation arms, scoring, packed-kernel runtime speed/RSS audit, R4 parity checks (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s), and `SHA256SUMS`!
3. Original full specification (in case you need to cross-check any kill gate): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/PROMPT_W21_HF_WAVE1B2_BRAID_QWEN3.md`.
   - Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=4`, `MKL_NUM_THREADS=4`.
   - Remember: keep `WEIGHTS=0` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`!
   - If BOTH `KG-BRAID-1` AND `KG-BRAID-2` PASS: stage the clean, self-contained candidate bundle in `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/Qwen3-0.6B-diffusion-dssc-q4-mlabs/` (weights `.safetensors`, `config.json`, standalone `dssc_infer.py` + `kernel.cpp` if real speedup, `NOTICE_UPSTREAM_LICENSE.txt` with Apache-2.0 text & upstream link, `SHA256SUMS`, raw receipts), WITHOUT running `hf upload` yet!
   - If any gate FAILS: report honestly, do NOT stage a release, and include a concise SOP-27 root-cause diagnosis.

Write the final crisp, numbers-first report (`<= 65` lines, zero em dashes!) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_HF_WAVE1B2_BRAID_QWEN3.md`
with exact tables, 28-layer Paper 2 tomography findings, `KG-BRAID-1` & `KG-BRAID-2` verdicts, real packed kernel vs FP32 speed/RSS, staging status, and R4/SHA-256 receipts.
