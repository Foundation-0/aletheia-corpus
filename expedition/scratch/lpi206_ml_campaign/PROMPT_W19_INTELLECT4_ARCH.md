# Task: W19-INTELLECT4-ARCH — Deep Architecture Study, Exact Sizing & Law-5 / SOP-27 Operator Peel of Prime Intellect `INTELLECT-4`

Someone requested a quantization of Prime Intellect's new **`INTELLECT-4`** model; our PI suspects it is too large for consumer RTX 3080 / M1 Max quantization, but flagged that **`INTELLECT-4`'s architecture looks genuinely interesting and worth studying deeply** for structural, mathematical, and systems insights that connect to (or challenge) our current interpretability, quantization, and training-operator stack.

## 1. Live Primary Excavation (Read Real Primary Sources — Zero Guessing!)
1. Use `hf` CLI / Python `huggingface_hub` (via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`) AND public web/GitHub inspection (`curl -sL` / `gh api` on `PrimeIntellect-ai` repos, Hugging Face `PrimeIntellect/...` models, technical blog/release post, arXiv/AlphaXiv paper if published) to find the **exact live primary artifacts** of `INTELLECT-4` (base, instruct, RL checkpoints, variants if any):
   - Exact HF repo ID(s), license, parameter counts (total & active), safetensors total bytes, weight precision (BF16/FP8/MXFP4/etc.).
   - Download/inspect **`config.json`**, **`modeling_*.py`** (if custom), `tokenizer_config.json`, model card README, and any Prime Intellect release blog / GitHub repo (`PrimeIntellect-ai/*`) describing `INTELLECT-4`'s architecture and training recipe!
   - **NEVER download multi-GB model weights!** Only fetch metadata, `config.json`, `model.safetensors.index.json`, modeling `.py` files, and README/docs!

## 2. Exact Sizing & Consumer Quantization Feasibility Verdict
Compute exact memory tables (weights + KV cache + Metal/CUDA activation overhead at 4K and 32K context, matching the methodology of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W18_HF_ROADMAP_V2_3080_M1MAX.md`):
- Does `INTELLECT-4` fit RTX 3080 (`8 GB`), M1 Max (`32 GB`), M1 Max (`64 GB`), or Apple Silicon `128 GB / 192 GB` / `256 GB+` at any non-degenerate bpw (`>= 1.5–2.0 bpw`)?
- Check `llama.cpp` / `mlx-lm` / `vLLM` / `sglang` stock support for `INTELLECT-4`'s exact architecture (`model_type` in `config.json`) and any existing community quants on HF!
- Give a crisp **FEASIBLE / TOO-BIG / TARGET-TIER** verdict so our PI can answer the quant requester accurately with exact numbers.

## 3. Deep Architectural Dissection + Law-5 Exact-Operator Extraction + SOP-27 Recursive Bedrock Peel
Strip all marketing labels (`Stage A -> Stage B`) to exact mathematical operators:
1. **Exact Layer & Block Anatomy:** Attention topology (MLA / GQA / linear / hybrid / sparse / sliding / sink / QK-norm / RoPE scaling / differential / value-residual?), FFN / MoE topology (expert count, top-k, shared experts, routing normalization, auxiliary-loss-free balancing, SwiGLU vs ReLU² vs gated linear?), normalization placement (pre/post-norm, RMSNorm $\varepsilon$, logit softcapping, Sandwich norm, residual scaling?), and any unusual depth/looping/recurrence/multi-token-prediction/reasoning-budget structures!
2. **Cross-Pollination Against Our Verified Operator Stack (Exact Matches vs Honest Obstructions!):**
   - **RMSNorm as Rank-1 Woodbury–Tikhonov Resolvent ($J_x = \rho^{-1}(I + xx^\top/(d\varepsilon))^{-1}$) & Radial Annihilation:** Does `INTELLECT-4` preserve the exact final-RMSNorm radial suppression and Softmax–Hellinger Fisher curvature $1/4$, or do logit softcaps / QK-norm / post-norm / parallel blocks break or modify it?
   - **Tangential–Kronecker (`TANG_KRON`) & Value-Brake (`quant#205`/`#207`) + `modded-nanogpt` (`train#6`):** How do its FFN/MoE down-projections, gating nonlinearities, and residual paths interact with 4:1 $S_1 > 4 S_2$ bit allocation, SwiGLU gate-switching vs PSD Jacobians, and interval-winner geometry?
   - **PC-WSC / Spectral Filtering / Looped / Hybrid Memory:** Any exact operator homomorphisms with our Woodbury–Tikhonov spectral filtering, Schur-complement elimination, or `epistemic_rag.sqlite` pillars? Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py"` on the bare stripped operator summary to check non-obvious cross-pillar hits!
3. **Mandatory `SOP-27` Recursive "Why?" Bedrock Peel (T1–T4 Sieve):**
   - For each genuinely novel architectural choice in `INTELLECT-4`, ask *Why did this choice win?* → peel surface justifications (T1/T2/T3) down to certified mathematical/hardware/information-theoretic bedrock (T4), flagging any unverified assumptions as `FALSE_BEDROCK_SUSPECT`!
   - If any novel operator admits a **small exact rational / zero-float verification check** (e.g., exact Jacobian, spectral filter bound, routing invariance, or norm conservation), write and `3×` multi-flag verify a tiny pure-Python check script `scratch/lpi206_ml_campaign/scripts/verify_intellect4_operators.py` (`0` bare `assert`s)!
4. **Actionable Takeaways (What We Can Steal / Test):**
   - Rank top 3 falsifiable experiments / architectural ideas we can transfer to our own quantizers, interpretability probes, or small-model training (`Moissanite-Labs/{quant,interp,train}`), each with an explicit kill gate!

## 4. Outputs & Hygiene
- Full report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W19_INTELLECT4_ARCHITECTURE.md`
- Compact receipt (`<=18L`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19_INTELLECT4_ARCH.md`
- Do NOT download model weights; do NOT push any PRs; zero bare `assert`s in any script.
