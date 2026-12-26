# SOP-27 Why-Peel: Modern Frontier MoE Dimensions (mod 64) vs Stock llama.cpp QK_K = 256 Superblock Wall

## Surprise Event (SOP-25 Trigger)
Two of the three frontier MoE models we audited (`nvidia/Nemotron-Labs-Cascade-3-30B-A3B` with `ne0 in {1856, 2688}` and `thinkingmachines/Inkling-2-Mini` with down-expert `ne0 = 1152`) hit silent stock `llama.cpp` `IQ4_NL` demotion across 30-100% of routed experts under every sub-4-bit IQ/K quant, whereas `meta-models/Muse-Glimmer-1.5-30B` (`ne0 in {6656, 19968, 4096, 256}`) passed `mod 256` cleanly with zero fallback.

## Recursive Layer Peel (L1 -> L4)
- **L1 (Observation):** `1856 % 256 = 64`, `2688 % 256 = 128`, `1152 % 256 = 128`, yet ALL three satisfy `ne0 % 64 == 0` (`1856 = 29*64`, `2688 = 42*64`, `1152 = 18*64`).
- **L2 (Hardware-Tile Root Cause):** Modern GPU training & inference kernels (Hopper/Blackwell WGMMA FP8/NVFP4/BF16 tiles, Tensor Core MMA `m16n8k16` / `k64` / `k128`, and Apple Silicon MLX `group_size = 64`) align inner matrix dimensions to multiples of `64` or `128`, NOT `256`. By contrast, legacy `llama.cpp` K-quants and IQ1/IQ2/IQ3 superblocks pack `QK_K = 256` weights per superblock with no tail-padding kernel.
- **L3 (Asymmetric Impact Across Models):** Models that choose `d_ff` for MoE granularity (many small experts with `d_ff = 1152` or `1856`) systematically violate `256 | ne0`, creating an unavoidable `IQ4_NL` (`4.5 bpw`, block `32`) floor in stock `llama.cpp` while remaining 100% native in `MLX group_size=64` (2/3/4-bit) and `NVFP4`/`MXFP8` (block `16`/`32`). Dense-like or 256-aligned architectures (`Muse-Glimmer-1.5-30B`) avoid this wall completely and fit 8 GiB VRAM in stock `llama.cpp` (`IQ2_XS = 7.50 GiB`, `IQ2_XXS = 6.69 GiB`).
- **L4 (Operational Policy Unlocks):**
  1. **Zero-download header audit is now a mandatory Gate 0** before any multi-GB model download (`ne0 % 256`, `ne0 % 64`, `ne0 % 32`).
  2. **Platform-matched routing:** Route `mod 256 == 0` models (`Glimmer 1.5`) directly to 8 GiB stock `llama.cpp` RTX 3080 flagships + M1 Max MLX; route `mod 64 == 0, mod 256 != 0` MoE models (`Nemotron-Cascade-3`, `Inkling-2-Mini`) to native 2/3/4-bit Apple Silicon MLX (`group_size=64`) + realistic stock GGUF tiers (`10 GiB` / `18 GiB` hybrid) with zero custom compatibility-breaking GGUF forks.

## T1-T4 False-Bedrock Sieve
- **T1 (Not a prototype bug):** Confirmed directly from upstream safetensors headers (`4bc2b405`, `5703cc20`, `gguf_tensor_audit.txt`) and `llama.cpp b13578` `ggml_type_traits` (`QK_K = 256`, `IQ4_NL` block `32`). PASS.
- **T2 (Basis/representation check):** Divisibility by `256` vs `64` is an intrinsic integer property of the row-major contraction axis `ne0` in `ggml` / `MLX` quantized block layouts (cannot be fixed by rescaling or imatrix). PASS.
- **T3 (Counterfactual flip):** Zero-padding `ne0` to a multiple of `256` would alter tensor shapes and break stock `llama.cpp` model-loader shape assertions unless patched upstream; MLX `group_size=64` natively resolves the wall without changing tensor shapes. PASS.
- **T4 (Exact certificate):** `gcd(1856, 256) = 64`, `gcd(2688, 256) = 128`, `gcd(1152, 256) = 128`, `gcd(6656, 256) = 256`, `gcd(19968, 256) = 256`, `gcd(4096, 256) = 256`. Certified exact bedrock (`TRUE_BEDROCK`).
