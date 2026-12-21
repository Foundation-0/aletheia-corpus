# LPI-258 Stage 1 (Network-Only Download + Calibration + GGUF Tensor Name Audit): `nvidia/Nemotron-Labs-Cascade-3-30B-A3B`

## Strict Rules
- **DO NOT BACKGROUND `hf download` OR EXIT EARLY:** Run `hf download` (or `huggingface_hub.snapshot_download`) in the **FOREGROUND** so it blocks until 100% of all 13 shards (`63,156,689,416` bytes) finish downloading (resuming any partial files already in `[REDACTED_SECRET:unix_home_path]/hf-releases/cache/nemotron-cascade-3-30b-a3b`). Do NOT conclude your run until ALL 6 tasks below are 100% complete and `RECEIPT_NEMOTRON_STAGE1_DOWNLOAD.md` is written!
- **ZERO heavy CPU conversion or quantization right now** (a timed CPU benchmark is active in parallel). Only network download + lightweight Python/text inspection (`<1s` CPU)!
- **STRICT `WEIGHTS=0` IN `expedition/`:** Download ALL weights and calibration text ONLY into `[REDACTED_SECRET:unix_home_path]/hf-releases/cache/`. NEVER touch `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` with weights or `.gguf` files.
- **NO PUBLIC HF UPLOAD (`SOP-13`)!**
- **ZERO em dashes (`\u2014`)** in receipt!

## Exact Tasks
1. Check `df -h /home` (`>= 200 GiB` free required). Download `nvidia/Nemotron-Labs-Cascade-3-30B-A3B` into `[REDACTED_SECRET:unix_home_path]/hf-releases/cache/nemotron-cascade-3-30b-a3b` using `hf download nvidia/Nemotron-Labs-Cascade-3-30B-A3B --local-dir [REDACTED_SECRET:unix_home_path]/hf-releases/cache/nemotron-cascade-3-30b-a3b`.
2. Verify all 13 safetensors shards (`63,156,689,416` bytes total), `config.json`, `tokenizer.json`, `tokenizer_config.json`, and `LICENSE` (`OpenMDW-1.1`).
3. Inspect `[REDACTED_SECRET:unix_home_path]/hf-releases/tools/llama.cpp/src/convert_hf_to_gguf.py` (`NemotronHModel` / `nemotron_h_moe`) to list the EXACT GGUF output tensor names that `convert_hf_to_gguf.py` maps those `5,888` routed experts (`backbone.layers.*.mixer.experts.*`) vs `355` spine tensors (`ssm_*`, `attn_*`, `ffn_gate_inp`, `ffn_*_shexp`, `token_embd`, `output`, norms) into!
4. Prepare a clean calibration corpus (`[REDACTED_SECRET:unix_home_path]/hf-releases/cache/calib_wikitext2_mixed.txt`, `~128 KiB` clean WikiText-2 train + code/math slice using existing local HF datasets in `$HOME/hf-datasets` or `hf` download of `wikitext` test/train split, ZERO weights in `expedition/`) and a separate held-out WikiText-2 test file (`[REDACTED_SECRET:unix_home_path]/hf-releases/cache/wikitext2_test.txt`) for honest head-to-head `llama-perplexity` evaluation!
5. Update `[REDACTED_SECRET:unix_home_path]/hf-releases/_build_scripts/build_nemotron_cascade3_r3080_gguf.sh` with the exact verified `GUARD=[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py`, exact `convert_hf_to_gguf.py` command (using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or verifying `gguf`/`torch`/`safetensors` import works!), exact `llama-imatrix` command, and exact `--tensor-type` rules for:
   - **`Nemotron-Labs-Cascade-3-30B-A3B-R3080-8GB-mlabs.gguf`** (`Q8_0` spine + `IQ1_M` routed experts, target `< 8.0 GiB` for 8 GiB VRAM cards!)
   - **`Nemotron-Labs-Cascade-3-30B-A3B-R3080-10GB-mlabs.gguf`** (`Q6_K` spine + `IQ2_XXS` routed experts, target `< 9.5 GiB` for 10 GiB RTX 3080!)
   - **`Nemotron-Labs-Cascade-3-30B-A3B-uniform-baseline.gguf`** (matched-size uniform baseline for honest PPL comparison!)
   Test `--dry-run` cleanly (`exit 0`), and verify `python3` imports (`torch`, `safetensors`, `numpy`, `gguf`) work for `convert_hf_to_gguf.py`!
6. Write concise receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3/RECEIPT_NEMOTRON_STAGE1_DOWNLOAD.md` (`<=25L`, `0` em dashes!) confirming shard byte total, exact GGUF expert vs spine tensor regexes, calibration & WikiText-2 test file paths/sizes, converter python readiness, and script `--dry-run` PASS.
