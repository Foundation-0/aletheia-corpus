# Mission (Option 3): Zero-Download Pre-Flight Tensor & Compatibility Audit for #2 Glimmer 1.5 and #3 Inkling 2 Mini

You are auditing the exact tensor shapes, architecture layouts, and prior Moissanite-Labs learnings for our next two RTX 3080 (`8-10 GiB` VRAM) + Apple Silicon M1 Max flagship targets:
- **#2 Priority:** Muse **Glimmer 1.5** (check our existing repos `Moissanite-Labs/glimmer` and local `scratch/` notes to confirm the exact upstream HF repo ID!)
- **#3 Priority:** Thinking Machines **Inkling 2 Mini** (check `Moissanite-Labs/inkling` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/w34_inkling_base_config.json`, `portal_inkling2_mini_base`, `stage1_inkling2_tomography`, etc., to confirm exact upstream HF repo ID!)

## Strict Rules
- **ZERO multi-GB model downloads!** Fetch ONLY small JSON metadata (`config.json`, `model.safetensors.index.json`, or safetensors header bytes / HF API `siblings` & `safetensors` metadata via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or lightweight HTTP metadata calls).
- **ZERO heavy local GPU/RAM usage** (do NOT load weights into PyTorch or run quantizers).
- **ZERO em dashes (`U+2014`), ZERO en dashes (`U+2013`), ZERO bare `assert`** in any Python script.
- Verify everything directly against real upstream metadata and our existing `Moissanite-Labs` repos / `scratch/` receipts (never guess dimensions!).

## Exact Checks Required for BOTH #2 Glimmer 1.5 and #3 Inkling 2 Mini
1. **Confirm Upstream HF Repo IDs & Total/Active Parameter Counts:**
   - Check local `scratch/` and `gh repo list Moissanite-Labs` / `Moissanite-Labs/{glimmer,inkling,quant}` to find exact upstream HF repo IDs, license terms, and what past experiments/optimizations we ALREADY ran (so we build on every proven win and NEVER repeat mistakes like oversized custom formats!).
2. **Exact Tensor Dimension Audit (`mod 256` AND `mod 64` AND `mod 32`):**
   - For every major linear/MoE/attention/Mamba/MLP tensor family in each model, extract the exact `[out, in]` (or 3D expert `[out, in, n_experts]`) shapes from upstream `config.json` + safetensors metadata!
   - Explicitly compute `dim % 256` (`QK_K` required by stock `llama.cpp` `IQ1`/`IQ2`/`IQ3`/`Q2_K`/`Q3_K`), `dim % 64` (MLX `group_size=64`), and `dim % 32` (`IQ4_NL`/`Q4_0`/`Q8_0`).
   - Flag IMMEDIATELY whether stock `llama.cpp` will support sub-4-bit K/IQ quants with **ZERO silent fallback**, OR whether any tensor shape forces a fallback (like Nemotron's `1856/2688` did!).
3. **Stock-Compatible Target Footprint Calculator (`RTX 3080 8-10 GiB VRAM` vs `M1 Max MLX`):**
   - Compute exact realistic GGUF sizes (including protected `Q6_K`/`Q8_0` spine + KV cache at 4k/8k context) for `IQ2_XS`, `IQ2_S`, `IQ3_XXS`, `IQ3_S`, `Q4_K_M`, `IQ4_XS`, `IQ4_NL`!
   - Identify the **exact best consumer flagship build** for each model that:
     - Runs 100% out of the box in **stock `llama.cpp` / Ollama / LM Studio** (ZERO custom kernels or broken compatibility!),
     - Fits comfortably in **8 GiB / 10 GiB RTX 3080 VRAM** (or clearly states exact VRAM tier if larger, e.g., 12/16/24 GB) AND pairs cleanly with an **Apple Silicon M1 Max MLX** build (`group_size=64`),
     - Incorporates our verified past wins (imatrix calibration, mixed high-precision spine/attention/router protection, PC-WSC `H_a` / quantization sensitivity lessons from `Moissanite-Labs/quant`),
     - Uses clean `-mlabs` HF naming (`<Original-Model-Name>-<tag>-mlabs`, ZERO `sili-` prefixes!).
4. **Check `llama.cpp` Architecture Support:**
   - Check our local `llama.cpp` build (look in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3/RECEIPT_NEMOTRON_GGUF_TOOLCHAIN_PREP.md` for the exact local `llama.cpp` path!) to verify whether `convert_hf_to_gguf.py` ALREADY supports Glimmer 1.5's and Inkling 2 Mini's exact `architectures` class out of the box!

## Deliverables (ZERO em/en dashes)
Write two clean files under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3/`:
1. `REPORT_OPT3_GLIMMER15_INKLING2_PREFLIGHT.md`: Full verified tensor-shape tables (`mod 256`, `mod 64`, `mod 32`), `llama.cpp` support check, exact GGUF & MLX size projections, prior Moissanite-Labs wins to carry forward, and exact go/no-go build recipe for both models.
2. `RECEIPT_OPT3_GLIMMER15_INKLING2_PREFLIGHT.md` (`<= 18` lines): Exact upstream HF repo IDs, param counts, `mod 256` & `mod 64` verdict (`ZERO_FALLBACK_OK` vs `FALLBACK_DETECTED`), `llama.cpp` arch support (`YES`/`NO`), exact RTX 3080 `<8-10 GiB` target quant + size + M1 Max MLX target for BOTH `#2 Glimmer 1.5` and `#3 Inkling 2 Mini`, and exact next command recommendation.
