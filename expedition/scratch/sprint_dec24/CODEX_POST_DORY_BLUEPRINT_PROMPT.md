You are preparing our **Post-Dory Frontier Model Quantization Blueprint** for laptop-runnable models (`<= 8 GiB` RTX 3080 VRAM + Apple Silicon M1 Max Metal/ANE) following our completed `Dory 2.0 4B` Unified Cross-Silicon Release (`2.6391 GiB`, `Tier 1 ANE/sm86` `20.566 dB` + `Tier 2 CUDA/Metal IH-4` `22.5452 dB`).

**STRICT RULES:**
1. **CPU-ONLY & `WEIGHTS=0`!** Do NOT touch the GPU (`CUDA_VISIBLE_DEVICES=""`) and do NOT download ANY model weights (`.safetensors`, `.bin`, `.gguf`). Fetch ONLY tiny metadata (`config.json`, `README.md`, HF API JSON, file list/sizes, license tags).
2. Check exact local caches first if any exist (e.g. `$HOME/.cache/huggingface/hub` or `$HOME/hf-releases`) without loading weights, and query Hugging Face public API (`curl -s` / `hf` CLI metadata only) for exact live availability, repo IDs, revisions, architectures, parameter counts, licenses, and `config.json` specs of these candidate cutting-edge models:
   - **`Inkling-2-Mini`** (`thinkingmachines/...` base if public on HF + `Ash-Eriga/Inkling-2-Mini-Thinkingless` + any official/pruned sibling repos)
   - **`Muse-Glimmer-1.5`** (`mkurman/muse-glimmer-1.5-pruned-14336` + official base `Muse-Glimmer-1.5` repo if public on HF)
   - **`Qwen4`** laptop-runnable sizes (dense 4B/8B/9B + MoE `Qwen4-35B-A3B` / `3B-Reasoning-Core` if public)
   - **`Gemma 4`** laptop-runnable sizes (`4B`, `9B`/`12B` if fits W4 on 8 GiB VRAM)
   - **`Mistral 5 Nano` / newest Mistral Small/Nano** (verify honestly what exists publicly on HF as of Dec 2026 — ZERO hallucinated repo IDs! Tag `NOT_FOUND_PUBLIC` if absent.)
   - Any other standout Dec 2026 `<=14B` (or active-param MoE) frontier model with high demand / low supply that fits cleanly in `<= 6.5 GiB` under `SphereMap-v2` (`Tier 1 W4-H64 + Peel2` / `Tier 2 IH-4`) on RTX 3080 8 GiB + M1 Max!
3. For every verified public repo, compute exact math from its real `config.json` (and `model.safetensors.index.json` tensor shapes if available):
   - Total BF16 size, exact `SphereMap-v2` compressed size (`W4-H64`/`IH-4` + `W8` pinned embeddings/lm_head + BF16 norms/routers), expected KV-cache headroom on `8 GiB` RTX 3080 at `4K`/`8K`/`16K` context, and ANE `Q15.16` risk profile (hidden size, intermediate size, `down_proj` dimensions, MoE vs dense vs GDN/DeltaNet/SSM hybrid).
   - License compatibility for public HF derivative release under `ahrazzle/...` (`SOP-13`).
   - Concrete code delta needed from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory_v2_release/quantize_dory_v2_release.py` to quantize the #1 and #2 recommended next models cleanly!
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/POST_DORY_FRONTIER_BLUEPRINT.md` with:
   - Exact ranked recommendation table (exact HF repo IDs, commit SHAs, licenses, param counts, BF16 GiB, SphereMap-v2 GiB, RTX 3080 8 GiB fit verdict, M1 Max ANE/Metal fit verdict, why it wins on demand/supply/innovation).
   - Concrete next-target architecture spec for the #1 pick so we can launch its quantizer the moment `Dory 2.0 4B` publishes.
   - Verify every checked repo ID via live HTTP/HF API (zero guessed names) and save a compact JSON receipt `post_dory_metadata_receipt.json` + `SHA256SUMS` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/post_dory_blueprint/`.
