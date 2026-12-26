You are executing **Deep Portal Excavation Batch A (`LPI-215`, Text/Code/Multimodal Diffusion LLM Landscape — ZERO SKIMMING, `K-11`, `SOP-9/10/18/19`)**.

### Portals to Excavate in Full
1. `https://github.com/ai4s-research/awesome-diffusion-llm`
   - Fetch the FULL README, all repository files, non-`main` branches, open PRs (`SOP-9`), and scan the `ai4s-research` GitHub org public repos (`SOP-10`, `isPrivate==false`).
2. `https://presenc.ai/research/diffusion-language-models-landscape-2026`
   - Fetch the FULL article text (zero skimming!), extract every open-weight model, architecture, sampler/caching/quantization technique, benchmark number, and follow high-signal depth-1 outbound links (`SOP-18`, public-only, zero CAPTCHA bypass).

### Strategic Mission (PI Pivot: Focus on TEXT / CODE / MULTIMODAL Diffusion — NOT Image/Video!)
The PI explicitly pivoted our Hugging Face `Diffusion Models` collection (`https://huggingface.co/collections/ahrazzle/diffusion-models-6b28ca47b00bd45ef8a7a49f`) and Paper 3 v2 to **TEXT, CODE, and MULTIMODAL diffusion LLMs** (dropping pure image/video models like FLUX/Z-Image!).
1. Build a **Verified Ranked Top-10 Open-Weight Text / Code / Multimodal Diffusion LLM Target Matrix** using live HF metadata (`hf` CLI or HF API):
   - For each candidate (check e.g. `DiffuCoder`, `Dream-7B` / `Dream-Coder`, `LLaDA-8B` / `LLaDA-1.5` / `LLaDA-V` / `LLaDA-MoE`, `Fast_dLLM_v2_1.5B` / `Fast_dLLM_7B`, `MMaDA-8B` multimodal dLLM, `Qwen3-0.6B-diffusion`, `SDAR`, `TraDo`, `Show-o` / `Show-o2`, `Dimple`, `LaViDa`, `D2F`, `dKV-Cache`, `Mercury`-open-equivalents, and whatever new 2026 models appear in those two portals!):
   - Record exact HF repo ID, pinned commit SHA, modality (`text` / `code` / `multimodal`), parameter count, BF16 disk size, license, downloads, **whether 4-bit / GGUF / MLX / quantized or fast-sampler community releases already exist**, and hardware fit (`CPU/8GB-3080` vs `M1 Max 64GB` vs `cloud GPU`)!
   - Highlight the **TOP 3 immediate high-consumer-value HF release opportunities** where NO good quantized/fast-sampler/compatible release exists yet AND where our research (Paper 2 Value-Brake/PC-WSC + Paper 3 DSSC / bare-metal C++20 / block-diffusion caching) delivers genuine user value!
2. **Exact-Operator Extraction & `SOP-19` Domain-Stripped Interposition:**
   - Extract the deepest algorithmic breakthroughs across both portals (block diffusion, parallel decoding confidence/margin schedules, KV-cache / dKV-Cache / prefix caching, remasking/edit/order-invariant decoding, discrete flow matching, RL/GRPO post-training for dLLMs — specifically noting how they compare to our Wave 1B/1C findings on absorbing-mask mode-collapse and logit-EMA context jumps!).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "LPI-215 Diffusion LLM Landscape 2026" --text "<bare-operator summary>" --json` and report the top concrete Law-5 exact-operator hits/obstructions across our 7 pillars!
3. Save full link DAG & model inventory JSON to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/lpi215_dllm_landscape_dag.json`.

Write a crisp, high-signal report (`<= 65` lines, zero em dashes!) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI215_BATCH_A_DLLM.md`
with the ranked Text/Code/Multimodal Target Matrix, Top-3 HF release recommendations, key 2026 sampler/caching/quantization mechanisms, `SOP-19` interposition hits, and `SOP-9`/`SOP-10` findings.
