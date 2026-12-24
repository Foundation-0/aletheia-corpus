# W18-HF-BLUEPRINT-V2 — Dual-Target Consumer HF Flagship Roadmap: NVIDIA RTX 3080 (`8 GB`) + Apple Silicon M1 Max (`opencode/subq-savant-1.4-free`)

## Explicit PI Directive (`LPI-225`, 2026-12-20)
Read-only deep scouting & engineering blueprint (DO NOT mutate HF Hub, GitHub, or spend any cloud credits!).
Raz refined our drop-in consumer HF flagship lineup with crystal-clear hardware & model targets:
1. **Drop Gemma 3** — no need for both Gemma 3 and Gemma 4; keep **only Gemma 4**!
2. **Add `Inkling 2 Mini`** (Thinking Machines — `thinkingmachines/inkling-2-mini` / `inkling-2-mini-base`!).
3. **Add `Mistral 5 Nano` — Apple Silicon M1 Max ONLY!** Our RTX 3080 can't fit it, so get creative with Apple Silicon M1 Max unified memory quantization: **audit the existing M1 Max / MLX / GGUF quantizations already on Hugging Face** and design a concrete Moissanite-Labs quantization recipe inside stock `MLX` and/or `GGUF` Metal that **measurably beats those existing community quantizations** at matched or smaller memory footprint!
4. **Dual Hardware Target for Every Other Flagship:** For EVERY non-Mistral-5-Nano flagship, design BOTH:
   - an **NVIDIA RTX 3080** build (check exact local RTX 3080 VRAM in `expedition/` — our machine has an **8 GB RTX 3080** (`8192 MiB`, `sm_86`)! Explicitly target **`<= 7.2 GiB` peak VRAM** for pure-GPU zero-offload on 8 GB RTX 3080, AND where a 24B–35B model physically cannot fit purely in 8 GB VRAM even at 2-bit without severe degradation, state the EXACT honest byte/VRAM math for pure-8GB vs RTX 3080 10 GB / 12 GB vs MoE-experts-on-CPU hybrid GGUF `llama.cpp` `-ot` offload + real tok/s estimate!), AND
   - an **Apple Silicon M1 Max** build (cover `32 GB` & `64 GB` unified memory targets cleanly — check if Raz's exact M1 Max RAM is recorded in `expedition/cartography/` or `scratch/`! Default to showing exact fit for **both `32 GB` M1 Max (`~24 GB` safe wired Metal budget)** and **`64 GB` M1 Max (`~48 GB` safe wired Metal budget)**!).

## Exact Lineup to Audit & Blueprint
1. **Gemma 4** (newer Gemma 4 ONLY — inspect exact Hugging Face `google/gemma-4-*` variants: `E2B`, `E4B`, `26B-A4B`, `31B`! Recommend the exact RTX 3080 `8 GB` sweet spot + M1 Max `32/64 GB` sweet spot!).
2. **Muse Glimmer 1.5 (30B)** (`29.78B` exact census from `W18-GAP1`) — RTX 3080 (`8 GB` text-only / hybrid GGUF) + Apple Silicon M1 Max (`MLX` + `GGUF`).
3. **Inkling 2 Mini** — **Scout live public Hugging Face / Thinking Machines portal** (`https://thinkingmachines.ai/news/inkling-2-mini-base/` + `HfApi.list_models(search="inkling-2-mini")`, NO CAPTCHA bypass!): get exact parameter count, dense vs MoE architecture, hidden dim, layers, context length, license, existing community quants, and design both RTX 3080 (`8 GB`) + Apple Silicon M1 Max (`MLX` + `GGUF`) recipes!
4. **Mistral 5 Nano (Apple Silicon M1 Max ONLY!)** — **Scout live public Hugging Face** (`HfApi.list_models(search="mistral-5-nano")` / `"Mistral-5"` / `"mistral"` 2026 releases!):
   - Get exact parameter count, architecture (dense vs MoE, attention/MLP dims, SwiGLU/RMSNorm), license, and **list ALL existing MLX & GGUF quantizations already on HF** (file sizes, quant recipes like `4bit`/`3bit`/`Q4_K_M`/`IQ3_XXS`/`UD-Q2_K_XL`, download counts, group sizes)!
   - Identify **specifically WHERE existing community M1 Max quantizations leave quality/speed on the table** (e.g., uniform group-64/128 without PC-WSC Hessian conditioning, uncalibrated `W_down` late-layer clipping where we just proved `4.87×/5.07×` KL wins in `W18-A5C`, uniform bit allocation where our `W18-BRIDGE1` / Proposition 1 `4:1` criterion & full-$\Sigma_a$ Kronecker weighting tell us exactly which tensors deserve extra bits, un-folded RMSNorm scales, BF16 K/V vs quantized K/V!).
   - Design TWO concrete M1 Max builds (one targeting **32 GB M1 Max** wired budget `<= 24 GB`, one targeting **64 GB M1 Max** wired budget `<= 48 GB` — or exact fit matching Mistral 5 Nano's actual parameter count!), using **100% stock `mlx-lm` and/or `llama.cpp` GGUF Metal** (ZERO custom loader!), with a strict falsifiable head-to-head benchmark protocol against the top existing HF community M1 Max quant at matched bytes!
5. **Qwen4-35B-A3B** (MoE — inspect exact active/total params & RTX 3080 `8 GB` MoE-offload `llama.cpp` `-ot` vs M1 Max `MLX`/`GGUF` fit!).
6. *(Optional check)* **Devstral-Small-2-24B** — concise feasibility check for RTX 3080 `8 GB` vs M1 Max (keep or defer cleanly based on real 8 GB VRAM math!).

## Mandatory Verification & Engineering Rigor
- Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` for `huggingface_hub.HfApi` queries so every model ID, parameter count, file size, license, and existing community quant on HF is **100% grounded in live API data** (NEVER invent or guess a parameter count or HF repo slug — if a base checkpoint isn't publicly open-weight on HF yet, state that honestly and explicitly!).
- Compute exact byte budgets & KV-cache budgets at `4K` and `32K` context for EVERY build (`8 GB` RTX 3080, `32 GB` M1 Max, `64 GB` M1 Max) with a small exact arithmetic check script or verified table.
- Include exact compute/time cost for building each flagship (`$0` local on M1 Max / local CPU vs Modal H200 estimate) and the exact build order (highest consumer ROI + fastest win first!).

## Outputs
1. Write full engineering blueprint to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W18_HF_ROADMAP_V2_3080_M1MAX.md`.
2. Write strictly **`<= 18 lines`** receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_HF_ROADMAP_V2.md` summarizing: verified HF base-weight availability & exact param counts for Gemma 4, Glimmer 1.5, Inkling 2 Mini, Mistral 5 Nano, Qwen4-35B-A3B; existing Mistral 5 Nano M1 Max quants found & exact beating strategy; RTX 3080 `8 GB` vs M1 Max `32/64 GB` size table; recommended build order & compute cost; and report path.
