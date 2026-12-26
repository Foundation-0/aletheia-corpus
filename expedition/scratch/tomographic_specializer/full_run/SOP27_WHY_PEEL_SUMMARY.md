# SOP-27 Why-Peel — EXECUTIVE SUMMARY (Full 1,244-Tensor Direction-1)

Receipt: Report `d64bad2d15d9e1d1…`, Audit 6/6 PASS, G4 27/27 CERTIFIED_LAW, 0 rejected. H4 strict, CPU-only.
Grounding fix (Law 4/5): measured MXFP8 **E8M0 unchanged = 0.2050** (20.5% unchanged / 79.5% changed), not "79.5% unchanged".

**S1 — Anti-concentration + universal router coupling.** NVFP4 L0–19 (2,560 experts): Gini **0.0091**, top10/bot10 **1.059**, router↔expert ρ **0.8040/0.8175**.
MXFP8 L20–23 (512 experts): Gini **0.0696** (**7.65× jump**), top10/bot10 **1.565**, dequant rel_frob **0.5800**, E8M0 unchanged **0.2050**, ρ **0.7665/0.8027**. Router coupling **24/24 layers**, p=0.000999.
Peel: uniform magnitude + tight rank coupling = first-order gradient adaptation, not converged specialization; router moved more than experts early (router_early **0.3172** vs late **0.1992**, ratio **1.5923**). Bedrock: **E8M0 block-FP conservation** (scale shift 0.0018 where changed).
Future-back: uniform per-expert quantization and router-last protection now look obviously wrong — information lives in routers + L20–23 mantissas/scales.

**S2 — Addressing > readout; loop-erasure dominance.** Q>K>O>V: **0.5946>0.5299>0.4389>0.4079** (val 0.5880>0.5232>0.4345>0.3960). forget>gain>down: **0.6108>0.5516>0.4613** (val 0.5943>0.5730>0.4655). Controllers PR **0.874**, inter-channel cos **−0.00021**; norms rank-1 (PR/min **0.0004**, top-1 **100%**).
Peel bedrock: **softmax exponential** makes Q/K/router error-intolerant vs linear V/O; **residual-stream conservation** (rank-1 norm deltas).
SiliQuant prediction: protect Q,K,forget,gain,routers,L20–23 mantissa+scales; aggressively quantize V,O,down,vision,multilingual-embed (0.2449) → recovers the SilInkling-3.0 **−5pp** reasoning cliff at matched bits. Blueprint mask already encodes this (forget/gain protect, down allow).

**S3 — Vision bitwise freeze + surgical projector + vocab repurposing.** 414 vision tensors (23L): **ΔW ≡ 0.00000 exactly**; llm_core **0.5920**; projector **0.0256** (cos **0.99972/0.99962**). embed↔lm_head ρ **0.8827**; `<|unused_200051|>` = **2.0457**; class means math **0.412** > digits **0.4037** > code **0.3972** > English **0.3499** > multilingual **0.2449** > special **0.0926**; bottom `<id:*>` = **0.0**.
Unlocks: **zero-byte vision elision** in diff-checkpoints; **sparse vocab delta** over top-shift control/math tokens; **full-precision control-plane delta** (routers/Q/K/forget/gain/projector-as-low-rank-rotation).

**S4 — FWHT Gaussian tail stability (B=256).** Attn BF16 excess kurt **−0.00158→−0.00535** (Δ−0.00377), max/RMS 1.3744→1.3765; MXFP8 experts **−0.00249→−0.00488** (Δ−0.00240).
Peel bedrock: **CLT/finite-sample concentration** — high-rank diffuse delta (cos −0.00021) cannot create heavy tails.
Unlock: **FWHT-domain quantization of the fine-tuned delta is safe** — incoherence guarantees transfer base→post; watch only the rank-1 norm family.

**U-1..U-5:** U-1 compose → model is *re-addressed*, not re-computed. U-2 invariant: norm deltas share one direction (58 scalars + 1 direction). U-3: N\* crossover bracketed at **L19/L20 format boundary** — BF16 re-measure decides depth-vs-format. U-4: KEY=addressing (LOCK high-precision) × LOCK=readout (FormB aggressive); transverse-interp = projector. U-5: kill-gated A/B quant experiment (protect-addressing vs protect-readout, matched bits) — kills the mask or validates it causally.

**Top 3 falsifiable unlocks:**
1. SiliQuant protection mask is causal (U-5 A/B vs −5pp cliff).
2. Zero-cost diff-checkpoint: vision elision + sparse vocab delta + control-plane full precision.
3. FWHT-domain delta quantization theoretically safe post-training (Δkurt ≤ 0.0038).
