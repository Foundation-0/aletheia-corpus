# LPI-258 Stage 1B (Pure Code/Script Audit, NO Download): `nvidia/Nemotron-Labs-Cascade-3-30B-A3B`

## Strict Rules
- **DO NOT download weights** (a separate dedicated background downloader is already fetching all 13 shards into `[REDACTED_SECRET:unix_home_path]/hf-releases/cache/nemotron-cascade-3-30b-a3b`).
- **ZERO heavy CPU conversion or quantization right now** (a timed CPU benchmark is active in parallel). Only lightweight Python/text inspection (`<2s` CPU)!
- **STRICT `WEIGHTS=0` IN `expedition/`** and **NO PUBLIC HF UPLOAD (`SOP-13`)!**
- **ZERO em dashes (`\u2014`)** in receipt!

## Exact Tasks
1. Verify calibration & held-out WikiText-2 test files already staged:
   - `[REDACTED_SECRET:unix_home_path]/hf-releases/cache/calib_wikitext2_mixed.txt`
   - `[REDACTED_SECRET:unix_home_path]/hf-releases/cache/wikitext2_test.txt`
   Confirm both are non-empty, clean UTF-8 text, and disjoint (no test text leaked into calibration).
2. Inspect `[REDACTED_SECRET:unix_home_path]/hf-releases/tools/llama.cpp/src/convert_hf_to_gguf.py` (`NemotronHModel` / `nemotron_h_moe`) and enumerate the EXACT GGUF output tensor names for:
   - Routed MoE experts (e.g. `blk.<bid>.ffn_up_exps.weight`, `blk.<bid>.ffn_down_exps.weight`, and check if `ffn_gate_exps` exists for NemotronH since NemotronH uses squared-ReLU non-gated MLP!).
   - All spine tensors (`token_embd`, `output`, `output_norm`, `blk.*.attn_*`, `blk.*.ssm_*`, `blk.*.ffn_gate_inp`, `blk.*.ffn_*_shexp`, `blk.*.*_norm`).
3. Check Python environment `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (and also verify if `[REDACTED_SECRET:unix_home_path]/hf-releases/tools/llama.cpp/src/gguf-py` needs to be on `PYTHONPATH`) so that `convert_hf_to_gguf.py --help` runs cleanly with `rc=0` (`torch`, `safetensors`, `numpy`, `gguf`, `sentencepiece`/`transformers` all importable).
4. Update `[REDACTED_SECRET:unix_home_path]/hf-releases/_build_scripts/build_nemotron_cascade3_r3080_gguf.sh` with:
   - Exact `GUARD=[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py`,
   - Exact `PYTHONPATH=[REDACTED_SECRET:unix_home_path]/hf-releases/tools/llama.cpp/src/gguf-py` + `$HOME/.venvs/aletheia-gpu/bin/python3 -B` command for `convert_hf_to_gguf.py --outtype bf16`,
   - Exact `llama-imatrix` command using `[REDACTED_SECRET:unix_home_path]/hf-releases/cache/calib_wikitext2_mixed.txt`,
   - Exact `llama-quantize --imatrix ... --tensor-type ...` rules (verified against the exact NemotronH GGUF tensor names from Task 2!) for:
     - `Nemotron-Labs-Cascade-3-30B-A3B-R3080-8GB-mlabs.gguf` (`Q8_0` spine + `IQ1_M` routed experts, target `< 8.0 GiB`),
     - `Nemotron-Labs-Cascade-3-30B-A3B-R3080-10GB-mlabs.gguf` (`Q6_K` spine + `IQ2_XXS` routed experts, target `< 9.5 GiB`),
     - `Nemotron-Labs-Cascade-3-30B-A3B-uniform-baseline.gguf` (matched-size uniform baseline, e.g., `IQ2_XXS` or `IQ1_M`, for honest WikiText-2 PPL comparison!),
   - Exact `llama-perplexity` command using `[REDACTED_SECRET:unix_home_path]/hf-releases/cache/wikitext2_test.txt`.
   Run `[REDACTED_SECRET:unix_home_path]/hf-releases/_build_scripts/build_nemotron_cascade3_r3080_gguf.sh --dry-run` and verify `rc=0`!
5. Write concise receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3/RECEIPT_NEMOTRON_STAGE1B_SCRIPT_READY.md` (`<=25L`, `0` em dashes!) confirming calibration/test verification, exact GGUF expert vs spine tensor names/regexes, `convert_hf_to_gguf.py --help` `rc=0`, and build script `--dry-run` PASS.
