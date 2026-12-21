# LPI-258 Priority-1 Model Prep: `nvidia/Nemotron-Labs-Cascade-3-30B-A3B` RTX 3080 GGUF Toolchain & Build Plan (ZERO CPU Contention Phase)

## Strict Rules
- **ZERO heavy CPU quantization or compiling right now** (another timed CPU benchmark is running!). Do ONLY lightweight network/API checks, downloading a prebuilt official `ggml-org/llama.cpp` Linux x64 binary release (if available), checking `convert_hf_to_gguf.py` support for `nemotron_h_moe` (`Nemotron-Labs-Cascade-3-30B-A3B`), inspecting exact HF safetensors shards, and generating a ready-to-run build script!
- **STRICT `WEIGHTS=0` IN `expedition/`:** Stage ALL tools, repos, scripts, and model cache strictly inside `[REDACTED_SECRET:unix_home_path]/hf-releases/` (`tools/llama.cpp/`, `_build_scripts/`, `cache/nemotron-cascade-3-30b-a3b/`). NEVER download weights into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
- **NO PUBLIC HF UPLOAD (`SOP-13`):** Do NOT push or upload anything to Hugging Face!
- **ZERO em dashes (`\u2014`)** in reports/receipts! ZERO `sili-` prefixes! Naming uses `-mlabs` suffix!

## Read First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3/EXCAVATION_LPI258_2612_27713_NEMOTRON_CASCADE3.md` (specifically the `Nemotron-Labs-Cascade-3-30B-A3B` architecture tensor map, `R3080-C` `7.52 GiB` / `R3080-B` `8.74 GiB` / `R3080-D` specs, and license `OpenMDW-1.1`).

## Exact Tasks (Finish in <4 Minutes!)
1. Query GitHub API (`gh api repos/ggml-org/llama.cpp/releases/latest`) to inspect the latest `ggml-org/llama.cpp` release tag and check whether an official prebuilt Linux x64 (`ubuntu-x64` / `linux-x64`) archive exists with `llama-quantize`, `llama-imatrix`, `llama-perplexity`, and `llama-cli`, AND check whether `llama.cpp` `convert_hf_to_gguf.py` supports `NemotronHForCausalLM` / `nemotron_h_moe` (specifically `nvidia/Nemotron-Labs-Cascade-3-30B-A3B`'s `config.json` architecture fields!).
2. Download and unpack the official prebuilt `llama.cpp` Linux x64 binaries + `convert_hf_to_gguf.py` (and `gguf-py` if needed) cleanly into `[REDACTED_SECRET:unix_home_path]/hf-releases/tools/llama.cpp/` (test `llama-quantize --help | head -n 5` and check tensor-type override flags like `--tensor-type` for hybrid spine vs routed-expert quantization!).
3. Inspect `nvidia/Nemotron-Labs-Cascade-3-30B-A3B` on Hugging Face (via `hf` CLI or lightweight HF API — do NOT download the 63 GB safetensors yet unless verifying shard count & total bytes!): record exact `config.json` `architectures`, exact shard count/size, license (`OpenMDW-1.1`), and exact tensor name regexes matching the `6.98%` sensitive spine (`Mamba-2` `ssm_*`/`in_proj`/`out_proj`/`conv1d`, GQA `attn`, MoE router `gate`, embeddings, `lm_head`, norms) vs the `93.02%` routed experts (`experts.*` / `ffn_*_exps`) so `--tensor-type` overrides hit 100% of intended tensors!
4. Write `[REDACTED_SECRET:unix_home_path]/hf-releases/_build_scripts/build_nemotron_cascade3_r3080_gguf.sh` (executable, `set -euo pipefail`, `host_resource_guard.py` wrapped, dry-run tested!) implementing the exact 4-step pipeline:
   - Step 1: Download `nvidia/Nemotron-Labs-Cascade-3-30B-A3B` to `[REDACTED_SECRET:unix_home_path]/hf-releases/cache/nemotron-cascade-3-30b-a3b`
   - Step 2: Convert HF -> BF16 GGUF via `convert_hf_to_gguf.py`
   - Step 3: Compute calibration `imatrix` (on WikiText-2 / mixed code+math calibration set)
   - Step 4: Quantize hybrid architecture-aware `-mlabs` builds (`Nemotron-Labs-Cascade-3-30B-A3B-R3080-8GB-mlabs.gguf` [`Q8_0` spine + `IQ1_M` experts, `~7.52 GiB`], `Nemotron-Labs-Cascade-3-30B-A3B-R3080-10GB-mlabs.gguf` [`Q6_K` spine + `IQ2_XXS` experts, `~8.74 GiB`], plus matched uniform baseline for head-to-head WikiText-2 PPL & KL verification!)
5. Write concise receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3/RECEIPT_NEMOTRON_GGUF_TOOLCHAIN_PREP.md` (`<=25L`, **ZERO em dashes!**) confirming release tag, `nemotron_h_moe` converter support (`SUPPORTED` vs `NEEDS_PATCH`), `llama-quantize --tensor-type` verification, exact shard total GiB, and exact script path.
