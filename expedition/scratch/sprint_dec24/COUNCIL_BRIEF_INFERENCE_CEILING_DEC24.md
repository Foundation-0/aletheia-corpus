# Inference-Ceiling Breakthrough Council Brief (2026-12-24)

## Mission
Design the single highest-impact, genuinely groundbreaking ML inference & open-weights architecture/kernel breakthrough we can build, rigorously verify, and publish to Hugging Face (`ahrazzle/...`) using our secured compute war chest — shattering real wall-clock tokens/sec, energy (NVML J/tok), KV/memory, or Pareto quality-per-bit ceilings rather than incremental fine-tunes.

## Secured Compute War Chest (`~$129.19` total)
- **Nebius Token Factory (`$87.00`):** High-throughput open-weights teacher inference API (ideal for massive synthetic reasoning/code/text corpora, multi-teacher distillation traces, hidden-state/logit/acceptance targets, or speculative draft data generation).
- **Modal (`$35.00`, CLI `v1.7.0` logged in):** Per-second serverless GPU compute (`L40S`, `H100`, `H200`, `B200`) — ideal for `$1–$2` Stage-1 kill-gate probes followed by `$20–$30` flagship H200/B200 QAT/KD/MTP/hybrid training & kernel verification.
- **Hugging Face Jobs (`~$7.19` remaining, `l40sx1` `$1.80/hr` proven):** Secondary GPU eval/verification + final open-weights model & kernel release under `ahrazzle/...`.
- **Local RTX 3080 Laptop GPU (`8 GiB VRAM`, `31 GiB` RAM):** `$0` local micro-kernel prototyping & verification (never overlap with heavy CPU tasks).

## Certified T4 Bedrock Laws (From Our Verified Experiments — Do NOT Violate!)
1. **Verified Real-LLM Inference Winner In Hand (`LPI-325e` GPU V5 on real 28L `Qwen2.5-1.5B`):**
   - Fused Triton W4A16 + SwiGLU kernel achieves `3.034×` (`B=1`, **`9.78×` EDP**), `2.191×` (`B=2`), `1.995×` (`B=8`), `2.036×` (`B=32`) E2E projection speedup over FP16; `3.526×` fused SwiGLU (`B=1`); `600/600` Holm `p=0.009983`.
   - Zero-shot Cholesky-GPTQ 1.58-bit ternary + W4 sensitive layers `{L0, L26, L27}` rescued ternary PPL `10,562 -> 84.55` at **0 training steps**.
   - `_gemv` `BK=128` (4 warps) unlocks `250+ GB/s` bandwidth on consumer GPUs.
   - Codebase location: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (check `LPI-325e` / `SiliQuant` / `SiliKernels` files if needed, bounded slices only).
2. **Pretrained Dense FFN Isotropy & Coupon-Collector Wall (`LPI-325d` + `LPI-328b` + `LPI-329`):**
   - Individual FFN neurons in real `Qwen2.5-1.5B` are sparse (`RSE = 0.0268` at `40%`, `0.0016` at `71.4%`), yet their co-activation graph is expander-like/isotropic: exact co-activation permutation `Pi` at 64-channel tiles yields only `1.0342×` over energy sorting (`0/7` layers hit `2×`; `0.2264` vs `0.2341` RSE at `40%`), and batch union (`B=8/32`) hits `93.6% / 99.86%`.
   - **Implication:** Batch-universal (`B=1..32`) speedups CANNOT come from post-hoc FFN slicing, low-rank static predictors, or zero-shot neuron permutation.
3. **Diffusion-LM Parallel Remask Ceiling (`LPI-328a` `HARD KILL`):**
   - On `0.5B` discrete diffusion coders, pause-free `Conf8` beats `Conf10` on both wall (`-19.74%`) and accuracy, and a 65-round serial oracle adds only `+1.15 pp` (`< +2 pp` total headroom). Do not chase marginal remask schedulers.
4. **Coarse-Frame Haar / Un-Gated Linear Recurrence Traps (`LPI-328c` `HARD KILL`):**
   - Fixed coarse frames (`4`-byte Haar) cause exact causal query-blindness inside the current frame and `50%` frame-loss penalty vs full-resolution sliding attention; un-gated `beta=0.5` decays state to `1.16e-7` over `L=2048` (`erank=1.0`). Any recurrent/hybrid layer MUST use full-resolution token steps + learned input-dependent forget/update gates `(alpha_t, beta_t)`.
5. **Existing Open-Source Baselines We Must Actually Beat (No Toy Comparisons):**
   - Must benchmark head-to-head against real deployed baselines on the exact same GPU (`torch.compile` FP16/BF16, `AWQ`/`Marlin`/`GPTQ` W4, `BitNet`/`1.58-bit`, `vLLM`/`SGLang`/`EAGLE-3` speculative decoding, or `Gated DeltaNet`/`Mamba-2` hybrids) on **REAL end-to-end wall-clock tokens/sec (prefill + decode, `B=1, 4, 8, 32`), REAL NVML energy (`J/tok`, `tok/J`), VRAM, AND real benchmark accuracy (GSM8K, HumanEval/MBPP, MMLU-Pro/ARC, WikiText-2/C4 PPL, long-context needle/RULER where relevant)**.
6. **Hardware-Physics & Algorithmic Discipline:**
   - Every candidate MUST have a **`<= $2.00` Modal Stage-1 kill gate** (falsifiable, matched nulls, R4-hardened, exact measurement of whether the core mechanism works BEFORE spending `$20–$30` on Stage-2).

## Candidate Directions to Evaluate, Compare, Braid — OR Beat With a Superior 4th Architecture
Evaluate these 3 strong contenders AND propose a **4th genuinely novel mechanism** (or synergistic braid) if it strictly dominates them on `(breakthrough novelty × real-world tokens/sec & J/tok × benchmark quality × $129 feasibility)`:

- **Direction 1 — Batch-Universal Sub-2-Bit / 2-Bit Rotational + Cholesky-GPTQ + Mixed-Precision (`{L0,L26,L27}` W4) + Modal H200 KL-Distilled QAT + Fused Triton `BK=128` 2-bit/1.58-bit Kernel:**
  - Zero coupon-collector collapse (`B=1..32`); starts from our proven `84.55` 0-shot ternary PPL (or `W2A16` Hadamard/QuIP#/SpinQuant + Cholesky-GPTQ) and drives it to near-FP16 via `$87` Nebius TF teacher corpus + `$35` Modal H200 KD-QAT. Can it beat existing `QuIP#`/`AQLM`/`BitNet-b1.58-2B-4T`/`ParetoQ` on BOTH real Triton decode tok/s AND quality/bit? What is the exact theoretical + empirical innovation?
- **Direction 2 — Multiplicative Quantized-Native Speculative Decoding (W4/W2-Native Feature-Level Eagle-3 / Multi-Token Prediction + Tree Verification co-trained on quantized hidden states):**
  - Stacks multiplicatively on our verified `3.03×–3.53×` fused W4 `BK=128` kernel (`3.5× × 2.5–3.5× = 8×–11×` **EXACT LOSSLESS `KL=0.0000`** decode tok/s + `25×+` EDP!). Key scientific insight: standard Eagle-3 drafts are trained on FP16 target hidden states and suffer acceptance drop when paired with quantized targets (`W4`/`W2`), OR waste compute with an unquantized draft head. What if the draft head is co-adapted (or jointly quantized/residual-calibrated) to the exact quantized hidden manifold + fused draft-verify Triton kernel, powered by `$87` Nebius TF trajectories?
- **Direction 3 — Full-Resolution Gated DeltaNet / Attention-to-Recurrent Hybrid Distillation (or Trained Block-MoE Upcycling from Dense):**
  - Solves the KV-cache memory/bandwidth wall at long context (`32K–128K`) via Mohawks/RADLADS/LoLCATs-style layer-by-layer distillation into full-resolution gated state-space / DeltaNet layers (fixing every `LPI-328c` flaw), OR trains true block-structured routing so `LPI-329`'s isotropy wall is broken by training instead of post-hoc permutation.
- **Direction 4 — Your Wildcard / Braided Breakthrough (Open Slot):**
  - Is there a **4th paradigm** (e.g., braiding Direction 1 + Direction 2 into a **Single-Kernel Sub-2-Bit/W4 Self-Speculative / Coupled-Residual Architecture** where the same quantized matmul simultaneously feeds a zero-overhead multi-token tree draft + quantized-target exact verification, OR **Residual-Bit-Plane Progressive/Speculative Decoding** where a 1.58-bit/2-bit fast draft shares the top bit-planes of the exact W4 target weights so the verifier only reads the remaining 2 delta bit-planes — **ZERO extra weight memory, ZERO separate draft model, exact W4 distribution!** — or something even sharper)? Stress-test bit-plane self-speculation and any other wildcard ruthlessly against memory-bandwidth physics!

## Required Output Structure (Strict, Concrete, Engineering-Grade)
1. **Brutal Comparative Matrix:** Score Directions 1, 2, 3, and your Direction 4 (including Residual Bit-Plane / Progressive-Precision Self-Speculation if viable, or kill it mathematically if not!) on:
   - True scientific novelty (`N0/N1/N2`, honest check against `BitNet`, `ParetoQ`, `QuIP#`, `EAGLE-3`, `LayerSkip`, `SpecQuant`/`QSpec`, `RADLADS`, `LoLCATs`)
   - Exact roofline math (HBM bytes/token, arithmetic intensity, theoretical & realistic wall-clock tok/s on RTX 3080 8GB & L40S/H200 at `B=1, 4, 8, 32`)
   - Exact NVML energy & VRAM advantage
   - Exact Hugging Face release impact (what flagship model(s) + open-source Triton/CUDA kernel package we ship under `ahrazzle/...` that makes the ML community actually download and benchmark it)
2. **Winning Architecture + Exact Math Specification:** Full equations, weight/bit-plane packing layout, kernel tiling (`BK`, warp layout, shared-memory footprint), training/distillation objective, and exact base model choice (`Qwen2.5-3B`/`7B`, `Qwen3-4B`/`8B`, `Llama-3.2-3B`, etc. — justify!).
3. **Exact `$129.19` Budget Allocation:**
   - Exact `$87` Nebius Token Factory spend plan (which teacher model(s), exact token count, prompt mix, format, cost/M tokens).
   - Exact `$35` Modal GPU plan split strictly into:
     - **Stage-1 Kill Gate (`<= $2.00` total, `<= 25 min`):** Exact script inputs, matched null baselines, pass/kill numerical thresholds (`R4`-auditable).
     - **Stage-2 Flagship Run (`<= $28–$30`):** Exact GPU type (`H200`/`B200`/`H100`), batch/seq/steps, checkpointing, fail-safe budget cap.
     - **Stage-3 Eval & Packaging (`<= $3` Modal or `~$7.19` HF Jobs):** Real benchmarks + real E2E tok/s + real NVML J/tok vs `FP16`/`Marlin W4`/`EAGLE-3`.
4. **Top 3 Failure Modes & Pre-Mortem Kill Switches:** Where could this secretly fail (T1 bug or T4 physics wall), and how does Stage-1 catch it in `< $2`?
