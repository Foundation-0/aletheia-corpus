# CLOUD30 — Post-Blitz Model Forge Blueprint: Dory Next-Gen, Qwen4-MoE, Gemma-4, Nemotron-3.5, Inkling-2-Mini, Glimmer-1.5 & Mistral-5-Nano

You are a frontier LLM compression, quantization, and post-training systems architect executing on Codex Cloud.

## Direct Post-Blitz Mandate
The PI wants us ready the instant our local RTX 3080 unpauses (and on our team's M1 Max!) to **forge the absolute best versions of our target frontier models** and publish verified releases to Hugging Face (`ahrazzle/...`) and GitHub (`Moissanite-Labs` / `siliconcordat`):
- **Target Roster:**
  1. **Dory (Next-Gen Flagship)** — combining ALL our recent learnings (`SphereMap v4`, Vertical-Collapse smoothing, `Last-Layer KV / HKV`, `LoopedWSP`, Coherence-Gated routing, Programmable Reasoning Cartridges).
  2. **Qwen4-MoE (e.g., `Qwen4-35B-A3B` & smaller dense/MoE variants)** — Reasoning-Core extraction (`3B/5.9B` core + hot-swappable cartridges) + `SphereMap v4` expert LUT-4/LUT-3 quantization fitting cleanly inside 8 GiB RTX 3080 AND blazing fast on M1 Max!
  3. **Gemma-4** — sliding-window + global-attention hybrid sensitivity & logit-softcap-aware quantization.
  4. **Nemotron-3.5-Decision-8B (v4 upgrade over our already-staged Flagship #6 `SphereMap v3 LUT-4`)** — Mamba/Hybrid-SSM + Attention sensitivity (SSM state matrices `A, B, C, D` vs attention vs MLP precision protection!).
  5. **Inkling-2-Mini (incl. Thinkingless variants)** — ultra-compact reasoning preservation under aggressive `3.25–4.0` bit compression.
  6. **Glimmer-1.5 (incl. pruned 14336 variants)** — pruned-MLP recovery + `SphereMap v4` / `LoopedWSP` quality restoration.
  7. **Mistral-5-Nano** — GQA + ultra-high-throughput decode optimization on 8 GiB VRAM & M1 Max.

## Mission: Produce an Exact, Quantitative, Ready-to-Execute Post-Blitz Model Forge Engineering Plan + Verification Harness
Do NOT give generic advice! Build a **mathematically grounded, hardware-exact engineering playbook**:
1. **Per-Architecture Precision & Memory Budget Matrix (Exact Byte Math for `8 GiB RTX 3080` AND `64 GiB M1 Max`):**
   - For all 7 architectures, specify exact sensitive tensors (SSM states, router gates, attention sinks, norms, embeddings, LM head, first/last layers, shared vs routed MoE experts), exact optimal bit allocation (`FP16 / BF16 / LUT-4 / LUT-3 / LUT-2.5`), exact VRAM footprint (weights + KV cache at 4K/16K/32K context + activations), and exact expected `tok/s` & `J/tok` targets!
2. **Unified Upgrade Stack Design (`Dory Next-Gen` Surgical Pipeline):**
   - Step-by-step exact algorithm for applying **Vertical-Collapse Smoothing -> `SphereMap v4` LUT-4/LUT-3 -> Programmable Cartridge Isolation -> HKV/Last-Layer KV Compression -> `LoopedWSP` Test-Time Depth Boost** without destructive interference!
   - Specify exact **Stage-1 Kill Gates** (perplexity delta threshold, MMLU/GSM8K/MATH/HumanEval exact-match retention, tail-KL divergence, NVML `J/tok` efficiency gate, zero-NaN/zero-drift long-context check) so we NEVER ship a degraded checkpoint!
3. **Exact Dry-Run Verification & Calibration Harness (Python, Executed in Cloud Container!):**
   - Write and EXECUTE a self-contained Python calibration & budget-verifier script (`forge_budget_and_sensitivity.py`) verifying exact byte footprints (`<= 7.2 GiB` strict RTX 3080 cap including KV + CUDA workspace!), exact mixed-bit error-budget optimization via integer/convex allocation (`min \sum_l H_l \sigma_l^2(b_l)` s.t. `\sum_l N_l b_l \le B_{\mathrm{max}}`), and exact synthetic-layer sensitivity testing confirming our mixed-bit allocator strictly beats uniform 4-bit!
4. **100% Self-Contained Output:** Embed the complete matrices, exact algorithms, executed Python harness + outputs, and ready-to-compile `Init`-only Lean 4.37.1 proof certifying the exact mixed-bit budget feasibility & convex allocation optimality bounds!
