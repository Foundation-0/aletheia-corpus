# BLUEPRINT L3 — Frontier Inference-Ceiling Architecture (Independent Adversarial Third-Perspective Review)

**Date:** 2026-12-24 · **Author perspective:** independent adversarial reviewer (Mistral Vibe), not the brief's author
**Inputs inspected:** `COUNCIL_BRIEF_INFERENCE_CEILING_DEC24.md` (full); verified artifacts in `gpu_async_hardware_mcp/`: `kernels_v5.py` (225 L, full read), `qwen_v5.py` (bounded slices: `inverse_factor`, `gptq`, `w4` lineage via `qwen_v4.py` header), `SUMMARY_LPI325E_GPU_V5.md`, `SUMMARY_LPI325D_GPU_V4.md`, `SUMMARY_LPI328_MASTER_SYNTHESIS.md`, `SUMMARY_LPI329_PERM_BLOCK_PROBE.md`, `BRIEF_LPI325E_GPU_V5_FUSED_UINT32.md`.
**External grounding:** arXiv 2502.02631 (ParetoQ), 2402.04396 (QuIP#), 2410.11305 (QSpec), 2503.01840 (EAGLE-3), 2505.03005 (RADLADS), 2505.22179 (Speculative Decoding Meets Quantization), 2306.00978 (AWQ), 2402.17764 (BitNet b1.58), 2404.16710 (LayerSkip), 2401.06118 (AQLM); Modal pricing (Dec 7 2026 update); Nebius Token Factory price range (Dec 2026 aggregators).

---

## 0. Executive Verdict (up front, adversarial)

| Item | Verdict |
|---|---|
| **Winner** | **MLS-W4 — Manifold-Locked Self-Speculation braided onto the verified W4A16_g128 fused Triton target** (braid of Direction 1's kernel + Direction 2's quantized-manifold draft, with Direction 1's KD-QAT quality recovery as the quality arm). Direction 4 open slot filled by this braid; pure D1, pure D2, D3 all score strictly worse on (novelty × tok/s × quality × $129 feasibility). |
| **Novelty** | **N2 (conditional)** — no published prior combines (a) draft head co-trained *exclusively on the frozen quantized target's hidden-state manifold*, (b) draft head itself W4 on the *same* fused kernel family, (c) regime-dispatched fused draft-verify Triton implementation, (d) release as weights + kernels + NVML-energy benchmark harness. Closest prior: arXiv 2505.22179 (evaluates quantization/speculative compatibility; does not co-train on the quantized manifold) and QSpec 2410.11305 (two *separate* full models, complementary quantization — different mechanism, 2× storage). **Honest downgrade clause:** if Stage-1 shows 2505.22179-style hierarchical training matches our α, downgrade to N1 and pivot the release claim to the kernel + energy-benchmark package (still a genuine contribution). |
| **Killed** | **Residual Bit-Plane Self-Speculation: mathematically dead** (Section 1.4). N0 and physics-wrong for lossless decoding. Also killed: pure D3 within $129 (RADLADS already holds SOTA and released 72B conversions; LPI-328c/329 walls), naive "3.5× × 2.5–3.5× = 8–11×" stacking claim (overcount; realistic 6.4–8.9×, Section 1.5). |
| **Realistic ceiling** | **≥7× E2E decode tok/s vs FP16 AR at B=1** (V5-measured 3.034× kernel × 2.1–2.9× speculative), **≥6× tok/J (NVML)**, Qwen3-4B W4 total footprint **~2.1 GiB** (fits the local RTX 3080 Laptop 8 GiB for $0 prototyping). |
| **Stage-1 kill gate** | **$0.85 planned, $2.00 hard cap, 22 min on one Modal L40S** — falsifies the entire speculative thesis (acceptance α on the quantized manifold) before any Stage-2 spend. |

---

## 1. Brutal Comparative Matrix (Required Section 1)

### 1.1 Scorecard

Scores: novelty N0 = no new mechanism / prior art covers it; N1 = novel combination, incremental mechanism; N2 = genuinely new mechanism with no direct prior. Roofline = theoretical B=1 decode tok/s (weight-bandwidth-bound, achieved-BW assumptions stated in 2.6). Energy = NVML J/tok vs FP16 AR at B=1.

| Direction | Novelty | B=1 decode roofline vs FP16 AR | Energy (tok/J) | VRAM (Qwen3-4B class) | HF release impact | $129 feasibility | Verdict |
|---|---|---|---|---|---|---|---|
| **D1** sub-2-bit + Cholesky-GPTQ + {L0,L26,L27}-style W4 protection + KD-QAT + fused kernel | **N1** (GPTQ Hessian feedback 2022; mixed-precision sensitive layers = AWQ/GPTQ lineage; KD-QAT standard; our boundary-rescue is an *empirical finding*, not a new mechanism) | W2 bytes = 0.5× W4 → theoretical 2× over W4 **but decode-kernel wall** (1.3): non-uniform codebooks (QuIP# E8, AQLM additive) need per-weight gather → bandwidth advantage evaporates at B=1; uniform 2-bit quality is bad (our verified 84.55 PPL vs 15.30 dense) | ~2× over W4 *if* a uniform-2-bit kernel with acceptable quality existed — it does not, at PTQ quality | 0.99 GiB (W2) — best | High *if* quality holds; ParetoQ/QuIP# already own the 2-bit quality narrative | Medium-high risk on quality; kernel wall is T4-physics | **Fold into winner as the quality arm (KD-QAT on W4), not as the speed headline** |
| **D2** quantized-native speculative (EAGLE-3-class draft on quantized manifold) — **as braided into MLS-W4** | **N2 conditional** (1.2) | 3.034× (V5-measured) × 2.1–2.9× = **6.4–8.9× E2E** | **~6–10×** | 1.93 GiB target + ~0.2 GiB W4 draft head ≈ **2.1 GiB** vs 7.5+ GiB for FP16-target EAGLE-3 | **Highest**: weights + draft + kernels + self-benchmark harness | Gated by Stage-1 α; cheap to falsify ($0.85) | **WINNER (as MLS-W4 braid)** |
| **D3** attention→recurrent distillation / trained block-MoE upcycling | **N0–N1** vs RADLADS (2505.03005: 3-step protocol, conversions up to 72B, QRWKV6/7 released) and LoLCATs; LPI-328c mandates full-res steps + learned input-dependent gates (RADLADS already complies); LPI-329 isotropy wall kills *post-hoc* routing (best permutation 1.0342×, 0/7 layers at 2×, B=8/32 union 93.6/99.86%) — only *trained* routing survives, at high risk | Long-context KV wall solved in principle, but B=1 decode tok/s gain is second-order vs weight bytes; quality recovery within $30 Modal vs RADLADS-scale compute is not credible | KV energy win at 32K–128K only | lowest at long context | RADLADS already released the ecosystem assets; we would be a fast-follower | **Low** — cannot out-spend RADLADS by 2 orders of magnitude | **Deprioritize; Stage-2 stretch only if Stage-1 passes early with budget left** |
| **D4a** Residual Bit-Plane Self-Speculation (brief's wildcard) | **N0 + physically wrong** (1.4) | **0.42–0.55× at realistic α** (table 1.4) — *slower than baseline* | negative | "zero extra memory" true but irrelevant | none | n/a | **KILLED mathematically** |
| **D4b = MLS-W4** (winner): manifold-locked W4 draft head + verified W4A16_g128 fused target + KD-QAT quality arm + regime dispatch | **N2 conditional** | **6.4–8.9× E2E B=1; ≥1.9× at B=32** (V5-measured 2.036× W4 alone at B=32) | **≥6×** | **~2.1 GiB total** | **Highest** (3.1) | **Yes, gated** | **WINNER** |

### 1.2 Prior-art audit (ruthless, per-mechanism)

| Prior | What it actually does | Why MLS-W4 is / is not novel vs it |
|---|---|---|
| **AWQ** (2306.00978) | W4A16 PTQ, activation-aware salient-weight protection, per-channel scales | We beat it on kernel (V5: 3.03× vs FP16 where Marlin/AWQ-class kernels get ~2–2.5× on consumer GPUs) and on scale optimization (train-weighted Hessian-diagonal clip search, verified `w4()`); quality arm is KD-QAT, which AWQ lacks. Novelty of *ours* vs AWQ: N1. |
| **Marlin** | Fast W4A16 CUDA kernel (the deployable baseline) | Our uint32 k-major packing + fp16-mantissa bit-trick dequant + fused SwiGLU epilogue is a different kernel design, verified 3.034×/2.191×/1.995×/2.036× at B=1/2/8/32 on a real 28-layer model with 600/600 Holm p=0.009983. Kernel-level N2 vs Marlin on consumer GPUs; must still beat Marlin on L40S/H200 head-to-head in Stage-3. |
| **BitNet b1.58** (2402.17764) | Ternary {-1,0,+1} trained *from scratch* (2B/4T tokens) | Different regime entirely: from-scratch training vs our PTQ+KD-QAT of an existing open model. Our verified zero-shot Cholesky-GPTQ ternary + {L0,L26,L27} W4 protection (PPL 10,562 → 84.55 at 0 steps) is a PTQ result BitNet cannot claim; but 84.55 vs 15.30 dense shows PTQ ternary is not deployable without QAT — hence D1's quality arm is KD-QAT, not PTQ. |
| **ParetoQ** (2502.02631) | Unified 1/1.58/2/3/4-bit PTQ+QAT scaling laws, Meta | Owns the extreme-low-bit *quality* narrative. We do not compete head-on at 1–2 bit; we compete at **deployable W4 + speculative**, where ParetoQ has no kernel and no speculative story. Honest: at 2-bit uniform, ParetoQ QAT likely beats our Cholesky-GPTQ+QAT; we cede that cell. |
| **QuIP#** (2402.04396) | Hadamard incoherence + E8 lattice codebooks; 2-bit C4 PPL ~8.22 (Llama2-7B class); 3-bit beats "lossless" 4-bit | Best 2-bit PTQ quality. But E8 lattice decode requires per-weight codebook gather → **no B=1 bandwidth win in practice** (the decode-kernel wall, 1.3). Our Hadamard use (verified `inverse_factor`, 128×128 block) is Hessian-metric incoherence for GPTQ feedback, a different role. |
| **AQLM** (2401.06118) | Additive codebooks (sum of M codebooks), SOTA 2-bit quality, slow decode | Closest prior to any "base+residual" factorization; confirms the kernel wall (additive VQ decode is gather-bound). Kills the hope that nested-residual *full-model* drafting (D4a salvage) is cheap. |
| **EAGLE-3** (2503.01840) | FP16 target; draft conditioned on low/mid/high hidden states; training-time test; τ 2.77–7.54, 3.0–6.5× vs FP16 AR | The draft *architecture* we adopt. Our novelty is the **manifold**: EAGLE-3 trains on FP16 hidden states; pairing it with a W4 target causes acceptance drop (the brief's Direction-2 insight, and the gap 2505.22179 documents). We co-train on the W4 manifold. |
| **QSpec** (2410.11305) | W4A4 draft vs W4A16 target, *two separate full models*, complementary quantization + error compensation | Different mechanism (activation-quantized full-model draft, 2× weight storage) and different goal (draft speed via A4). We use a *small head* on shared hidden states with **~1.1× total storage**, not 2×. |
| **SpecQuant** | Bit-width pair search for draft/target | Search over separate models; we fix the pair (W4 target + W4 head) and train the head on-manifold. |
| **LayerSkip** (2404.16710) | Self-speculation via early exit + layer dropout, FP16 | Shares weights like us, but exit-based drafting on FP16; no quantized-manifold co-training, no fused W4 kernel. |
| **arXiv 2505.22179** (Speculative Decoding Meets Quantization) | **Closest prior.** Evaluates quantization/speculative compatibility, proposes a hierarchical framework | Must be cited and differentiated in the release. Our differentiation: (a) objective = KL on the *frozen W4 target's own* hidden manifold + logits (self-distillation on-manifold), not a hierarchy of separately quantized models; (b) draft head W4 on the same kernel; (c) fused regime-dispatched Triton implementation; (d) NVML energy + acceptance transparency in the release. If Stage-1 shows their framework matches our α, downgrade N2→N1 (pre-registered in the Stage-1 protocol). |
| **RADLADS / LoLCATs** (2505.03005 / LoLCATs) | Softmax→linear/recurrent distillation at scale (RADLADS up to 72B, released QRWKV models; LoLCATs low-rank linear attention, needed hybrid sliding-window fix) | D3 cannot beat these within $129. Also bound by our own LPI-328c hard kill: any recurrent layer must use full-resolution token steps + learned input-dependent gates — RADLADS complies; a $30 Modal run does not beat their compute. |

### 1.3 The decode-kernel wall for sub-2-bit (adversarial finding against D1-as-speed-headline)

At B=1 decode, time ≈ weight_bytes / HBM_bw. W2 halves bytes vs W4 **only if dequant is free**. Uniform 2-bit packing is free (bit-trick like V5's) but quality is bad (verified: optimal 1.58-bit Cholesky-GPTQ ternary = PPL 136.33 unguarded / 84.55 protected vs 15.30 dense; ParetoQ 2-bit still trails FP16). Non-uniform codebooks (QuIP# E8, AQLM additive) restore quality but require per-weight gathers → the gather traffic *is* the bandwidth, so the 2× byte saving evaporates at B=1. **Conclusion: sub-2-bit is a quality story (ceded to ParetoQ/QuIP#), not a B=1 speed story. D1 contributes to the winner only as the KD-QAT quality arm on W4.**

### 1.4 Residual Bit-Plane Self-Speculation — mathematical kill (required stress test)

Setup, exactly as the brief proposes: W4 codes c ∈ {0..15} map to w = (c−7)·s (verified V5 unpack `(q.half()-7)*s`; kernel dequant bit-trick `(code|0x6400)` bitcast-fp16 − 1031.0 = code−7, since 0x6400 = 1024.0 and the mantissa step at that exponent is exactly 1.0). "Draft on top planes, verify on delta planes."

1. **Verify cannot read only delta planes.** Reconstruction needs base+delta; delta-only is meaningless. Verify-pass bytes are unchanged → the binding constraint (verify bandwidth) is untouched. Only the draft pass halves bytes → draft cost ratio **c = 0.5** (full-model forward on half the planes).
2. **The draft is a corrupted model, not a cheap good model.** Top-2-plane truncation maps c → 4·⌊c/4⌋: residual error e = (c mod 4) ∈ {0,1,2,3} codes — **mean 1.5, RMS 1.871 codes = 12.47% of the full 15-code scale, biased (never negative)**. Worse: in Cholesky-GPTQ the *low* planes carry the error-feedback residual — the highest-information bits. Truncation destroys exactly the compensation that makes GPTQ work. Our own **optimal** 1.58-bit ternary (full Hessian feedback) collapses PPL 15.30 → 136.33; a biased 2-bit plane truncation is strictly worse than optimal ternary → expected token acceptance **α ≈ 0.1–0.3**.
3. **Speculative math executes the kill.** Cycle: draft γ tokens (cost γ·c·T₁) + one weight-bound batched verify of γ+1 positions (cost ≈ 1·T₁, since weights are read once regardless of B). E[tokens/cycle] = (1−α^(γ+1))/(1−α); speedup vs AR = E[tokens]/(γc+1):

| α | γ | c | E[tokens] | cycle cost | speedup vs W4-AR |
|---|---|---|---|---|---|
| 0.20 | 4 | 0.50 | 1.25 | 3.0 | **0.42×** |
| 0.30 | 4 | 0.50 | 1.43 | 3.0 | **0.48×** |
| 0.40 | 4 | 0.50 | 1.65 | 3.0 | **0.55×** |
| 0.85 | 4 | 0.50 | 3.71 | 3.0 | 1.24× |
| 0.95 | 4 | 0.50 | 4.52 | 3.0 | 1.51× |

Even at an impossible α=0.95, a c=0.5 full-model draft yields only 1.51×. At realistic α it is **slower than not speculating**. The same table kills the "nested-residual full-model draft" salvage (base 2-bit + residual planes, draft = base only): c=0.5 regardless of how good the base is.
4. **"Zero extra weight memory" is true and irrelevant** — the binding constraint at B=1 is verify-pass bytes, which are unchanged; and losslessness (KL=0.0000) forbids accepting the draft's approximate distribution.

**Verdict: N0 and physics-wrong for lossless decode. Killed.** Bit-planes remain useful only as a *storage format*, never as a draft. The draft must be a **small head** (c ≈ 0.10–0.20), which is exactly what the winner does.

### 1.5 Adversarial corrections to the brief's own claims

- **"3.5× × 2.5–3.5× = 8–11× EXACT LOSSLESS"** overcounts. The speculative multiplier applies on top of *W4-AR*, not FP16-AR, and α drops on a quantized manifold unless co-trained (the very thing Stage-1 measures). Realistic stacked E2E vs FP16 AR at B=1: **3.034 × 2.08–2.93 = 6.3–8.9×** (α=0.80–0.90, γ=5, c=0.12–0.20); optimistic roofline 10.2× (α=0.90, γ=7, c=0.10). Plan and publish **≥7×**, not 8–11×.
- **Speculative decay with batch:** at B≥8 the verify pass is already batched, so the speculative multiplier decays toward 1. V5 measured W4-only speedups 2.191/1.995/2.036× at B=2/8/32. Winner therefore uses **regime dispatch: MLS at B≤2, dense W4 gemm at B≥8** — the same crossover pattern V5 already validated for sparse/dense.
- **D3 within $129 is not credible** against RADLADS (Section 1.1); proposing it as co-equal would be dishonest.

---

## 2. Winning Architecture — MLS-W4 Exact Specification (Required Section 2)

**Name:** MLS-W4 (Manifold-Locked Self-Speculation on W4). **Braid:** D1 kernel + D1 KD-QAT quality arm + D2 manifold-locked draft + regime-dispatched fused kernels.

### 2.1 Base model choice (justified)

**Primary: `Qwen/Qwen3-4B-Instruct-2507`** (4.02B params, dense, SwiGLU, GQA 32Q/8KV, RoPE, hidden 2560, intermediate 9728, 36 layers).
**Stretch headline: `Qwen3-8B`** (8.19B, hidden 4096, intermediate 12288) on H200/B200 only.

- **Kernel port is minimal:** same SwiGLU+GQA+RoPE family as the verified Qwen2.5-1.5B; `kernels_v5.py` takes D,N as constexpr — the only hardcoded dims are the `_swi_thresh` strides (8960/17920 for 1.5B) → generalize to (I, 2I) = (9728, 19456).
- **Fits the $0 local prototyping loop:** W4A16_g128 storage = params×0.5 B + (params/128)×2 B scales = **1.93 GiB** for 4B (3.93 GiB for 8B) — both fit the RTX 3080 Laptop 8 GiB at B=1 short context, so Stage-0 kernel work costs $0.
- **Community leverage:** Qwen3 is among the most-downloaded dense families on HF; 4B class reproduces on consumer GPUs — matching our kernel's consumer-GPU strength (V5's 250+ GB/s gemv work was done on a laptop GPU). Rejected: Llama-3.2-3B (weaker community momentum, no reasoning traces for teacher distillation), Qwen2.5-7B (older generation, larger local footprint).

### 2.2 Target weight format (exact, from verified code)

- **Quantization (verified `w4()`, `qwen_v4.py`):** per output-row, per 128-input-group scale search over clip grid c ∈ {1.0, 0.975, …, 0.8}: s* = argmin_s Σ_k h_k·(clamp(round(a/s),−7,7)·s − a)², with h_k = train-activation second moment (Hessian-diagonal metric, 2,048 train tokens, zero test leakage). Symmetric 15-level grid, codes ∈ [−7,7].
- **Packing (verified `striped()`, `kernels_v5.py`):** k-major **uint32** words, 8 4-bit codes per 32-bit load; group-128 fp16 per-output-channel scales. Dequant bit-trick: `q = bitcast_fp16((code | 0x6400)) − 1031.0 = code − 7`; `w = q·s` in fp16, accumulate fp32.
- **Storage:** 4.02e9×0.5 + 4.02e9/128×2 = 2.01e9 + 6.3e7 ≈ **1.93 GiB** (4B); 3.93 GiB (8B).
- **Quality arm (D1 fold-in):** KD-QAT on the frozen W4 init using Nebius teacher logits/trajectories (Section 4.1), objective L_QAT = E[KL(p_teacher ‖ p_W4-student)] + λ·CE on C4/WikiText train split. Target: close verified W4 gap (PPL 17.94 vs 15.30 dense on 1.5B) to **PPL ratio ≤ 1.10× FP16** on 4B. Boundary-layer sensitivity scan (generalizing the verified {L0,L26,L27} discovery) identifies any layers needing W4-protected *draft-head* ablations; target stays full W4.

### 2.3 Draft head (the N2 core) — manifold-locked

- **Architecture (EAGLE-3-class):** feature fusion of the W4 target's low/mid/high layer hidden states → 1–2 decoder layers (hidden 2560) → shared LM head. Draft params ≈ 150–300M, **itself quantized W4A16_g128 with the same kernel** (same packing, same bit-trick).
- **Manifold lock (the novel objective):** all draft inputs are hidden states produced by the **frozen W4-quantized target** (never FP16); targets are the W4 target's own next-token distributions:
  L_draft = E_x[KL( p_W4(·|h_W4(x)) ‖ p_draft(·|f(h_W4^low, h_W4^mid, h_W4^high)) )] + λ_TTT·L_TTT,
  where L_TTT is EAGLE-3's training-time test (draft trained on its own multi-step predictions) and x ~ Nebius teacher trajectories (Section 4.1). Quantization-noise augmentation: with prob p, perturb h_W4 with the measured W4-vs-FP16 hidden residual distribution.
- **Falsifiable claim (Stage-1):** α(W4 target, manifold-locked draft) ≥ 0.80 AND ≥ α(W4 target, FP16-manifold-trained draft) + 0.10. The null (FP16-trained head on W4 target) is exactly the EAGLE-3-as-published pairing and is expected to show the acceptance drop the brief predicts.

### 2.4 Speculative math (exact)

Cycle = γ draft steps at B=1 (cost γ·c·T₁, c = draft_bytes/target_bytes measured, planned 0.10–0.20) + one batched verify of γ+1 positions (cost ≈ 1·T₁, weight-bound ⇒ batch-amortized). E[tokens/cycle] = (1−α^(γ+1))/(1−α). Speedup vs W4-AR = E[tokens]/(γc+1):

| α | γ | c | E[tokens] | cost | ×vs W4-AR | ×vs FP16-AR (×3.034 V5-measured) |
|---|---|---|---|---|---|---|
| 0.80 | 5 | 0.12 | 3.69 | 1.60 | 2.31× | 7.00× |
| 0.85 | 5 | 0.12 | 4.15 | 1.60 | **2.60×** | **7.87×** |
| 0.85 | 5 | 0.20 | 4.15 | 2.00 | 2.08× | 6.30× |
| 0.90 | 5 | 0.12 | 4.69 | 1.60 | 2.93× | 8.88× |
| 0.90 | 7 | 0.10 | 5.70 | 1.84 | 3.10× | 9.39× (optimistic) |

Losslessness: standard speculative verification (rejection sampling on p_W4target) ⇒ **KL = 0.0000 exactly** vs the shipped W4 target; quality ceiling = the W4 target's quality (hence the KD-QAT arm).

### 2.5 Kernel tiling spec (extends verified `kernels_v5.py`)

- **`_gemv` (B=1):** verified config BK=16/iter, 8 fp32 accumulators (16×16), 128-output tiles, SPLIT ≤ 16, num_warps=2 — measured 179.90 GB/s full-W4 at B=1 on RTX 3080 Laptop. **Upgrade per brief: BK=128, 4 warps** targeting 250+ GB/s (Stage-2 L40S bring-up measures it).
- **`_linear` (B≥2):** BM×BN tiles (BN=64 B=2 / 128 B≥8), BK=32, SPLIT 1–8, warps 2–4; V5-measured 2.191/1.995/2.036× vs FP16 at B=2/8/32.
- **`_swi_thresh`:** fused silu(g)·u + |h|≥τ threshold + atomic compaction epilogue (verified 3.5262× fused SwiGLU at B=1); generalize strides 8960/17920 → (I, 2I).
- **Draft-verify fusion:** draft-head matmuls use the same `_gemv`/`_linear`; whole cycle (target forward → feature fusion → draft step → tree verify) captured in **CUDA graphs** to eliminate launch overhead; hidden-state round-trip to HBM is negligible vs weight bytes at B=1 (5 KB vs 2 GB) — claimed honestly as ~0.5–1% launch-overhead win only, not a bandwidth win.
- **Regime dispatch:** MLS (speculative) at B ≤ 2; dense W4 gemm at B ≥ 8; measured crossover reported honestly (V5 pattern).

### 2.6 Exact roofline (B=1 decode, weight-bandwidth-bound; tok/s = achieved_BW / weight_bytes)

Achieved-BW assumptions: RTX 3080 Laptop 448 GB/s theoretical (256-bit GDDR6 @14 Gbps), 179.9 GB/s V5-measured, 250 GB/s best-gemv target; L40S 864 GB/s theoretical / 600 realistic; H200 4.8 TB/s / 3.4 realistic; B200 8 TB/s / 5.6 realistic. Weight bytes include g128 scales.

| Model | Format | GiB | RTX3080L @250 | RTX3080L @179.9 (V5-eff) | L40S @600 | H200 @3.4T | B200 @5.6T |
|---|---|---|---|---|---|---|---|
| Qwen3-4B | FP16 | 7.49 | 31 | 22 | 75 | 423 | 697 |
| Qwen3-4B | **W4 AR** | 1.93 | 121 | 87 | 289 | 1640 | 2702 |
| Qwen3-4B | **W4+MLS (×2.60)** | ~2.1 | **313** | **225** | **751** | **4257** | 7025 |
| Qwen3-8B | FP16 | 15.26 | 15 | 11 | 37 | 208 | 342 |
| Qwen3-8B | **W4 AR** | 3.93 | 59 | 43 | 142 | 805 | 1326 |
| Qwen3-8B | **W4+MLS (×2.60)** | ~4.1 | 154 | 112 | **369** | **2089** | **3441** |

Bytes-ratio roofline W4/FP16 = 3.88×; V5-measured kernel efficiency delivers 3.034× — both reported; publish measured, not roofline.

### 2.7 Energy & VRAM (NVML)

At B=1, J/tok ≈ board_power / tok/s (memory-bound). RTX 3080 Laptop @80 W: FP16-AR 31 tok/s → **2.57 J/tok**; W4+MLS 313 tok/s → **0.26 J/tok ⇒ ~10× tok/J roofline, ≥6× measured target**. H200 @600 W, Qwen3-8B: FP16 208 tok/s → 2.89 J/tok; W4+MLS 2089 → 0.29 J/tok. V5 already measured **9.78× EDP at B=1** for W4 alone. VRAM: 2.1 GiB total (4B) vs 7.5 GiB FP16 target + FP16 EAGLE-3 draft (which does not even fit the local 8 GiB card) — **the entire MLS-W4 stack runs on the $0 local GPU**, which is itself the community reproduction story.

---

## 3. Hugging Face Ecosystem & Benchmark Differentiation Strategy

**Ship three assets under `ahrazzle/` (aligned with Aletheia SOP-13 publishing):**

1. **`ahrazzle/qwen3-4b-instruct-w4a16g128-cholesky`** — target weights (uint32-packed safetensors + scales + `config.json` documenting the exact format equations of 2.2), model card with the full comparative table of 1.1–1.2 (vs AWQ/Marlin/ParetoQ/QuIP#/BitNet on the *same* GPU, *same* harness).
2. **`ahrazzle/mls-draft-qwen3-4b-w4`** — the manifold-locked W4 draft head + acceptance transparency card: publish **α, τ, c, γ** (most speculative releases hide draft cost; we publish everything, pre-registered).
3. **`ahrazzle/silikernels`** — pip-installable Triton package: the V5-lineage kernels (gemv/gemm/swi_thresh/draft-verify) + **`python -m silikernels.bench --model <any>`**: one command prints that GPU's roofline row — E2E tok/s (prefill+decode, B=1/4/8/32), NVML J/tok, tok/J, VRAM — vs FP16 torch.compile, Marlin W4, AWQ.

**Differentiation thesis (why the community downloads us):** the HF quant ecosystem ships *weights*; almost nobody ships (a) production Triton kernels with real E2E wall-clock at four batch sizes, (b) **NVML energy numbers** — J/tok and tok/J are absent from virtually every quant model card, and our V5 telemetry machinery makes energy a first-class measured quantity, (c) a **self-benchmarking harness** that turns every downloader into a leaderboard contributor ("run one command, post your GPU's row"). Integration targets: vLLM/SGLang custom-quant backend PR, Transformers `quantization_config` PR, llama.cpp discussion. Benchmark differentiation: quality-per-bit Pareto table + **energy-per-token leaderboard** + acceptance-rate transparency — three axes no existing quant release publishes together.

---

## 4. Exact $129.19 Budget Allocation (Required Section 3)

### 4.1 Nebius Token Factory — $87.00 exact

Nebius TF is an inference API (text/logprobs out; hidden states are **not** assumed exposed — draft-training hidden states are generated locally on Modal from the frozen W4 target itself, which is the point of manifold-locking; the teacher supplies *text trajectories*). Rates below are within the cited Dec-2026 range ($0.06/M input low end to $15/M output high end; examples: Nemotron-3-Nano-30B-A3B $0.24/M out, DeepSeek-V4.1-Flash-class $1.20/M out, GLM-5.3-class $4.40/M out) — **assumption flagged: re-verify exact per-model rates at spend time; Arm C is the flex buffer.**

| Arm | Content | Tokens | Rate (assumed) | Cost |
|---|---|---|---|---|
| A — flash-class teacher (DeepSeek-V4.1-Flash-class) | KD-QAT + draft-training corpus: 50% reasoning CoT (GSM8K/MATH-style), 25% code (HumanEval/MBPP-style), 25% general text | 40M output + 60M input | $1.20/M out, $0.14/M in | **$56.40** |
| B — premium reasoning teacher (GLM-5.3-class) | high-quality reasoning trajectories for draft TTT training | 4M output + 6M input | $4.40/M out, $0.50/M in | **$20.60** |
| C — logprob/top-k extraction passes | teacher logit targets for KD-QAT | — | — | **$10.00** |
| | | | **Total** | **$87.00** |

Hard monthly spend cap set at $87.00; token counting audited weekly against the cap.

### 4.2 Modal — $35.00 exact (rates: L40S $0.000553/s = $1.99/h; H100 $0.001192/s; H200 $0.001386/s = $4.99/h; B200 $0.002081/s — Dec 7 2026 update, re-verify at launch)

| Stage | GPU | Duration | Cost | Content |
|---|---|---|---|---|
| **Stage-1 kill gate** | L40S ×1 | 22 min | **$0.73 GPU + $0.12 overhead = $0.85 planned, $2.00 hard cap** | Full spec in Section 5 |
| **Stage-2 flagship** | H200 ×1 | 5.0 h | **$24.95** | 2.0 h KD-QAT of W4 target (Arm-A corpus); 2.5 h full draft-head training on W4 manifold (Arms A+B, TTT); 0.5 h checkpoint/eval |
| | L40S ×1 | 1.5 h | **$2.99** | Kernel port verification: BK=128 4-warp gemv (250+ GB/s target), generalized `_swi_thresh` strides, fused draft-verify CUDA-graph bring-up |
| **Stage-3 eval** | L40S ×1 | 2.5 h | **$4.98** | Real benchmarks + E2E tok/s + NVML vs FP16/Marlin/AWQ/EAGLE-3 (Section 7) |
| Contingency | — | — | **$1.24** | price drift / rerun buffer |
| | | | **Total $35.00** | Modal spending limit hard-set at $30.00 for Stage-2; checkpoints every 15 min to persistent volume |

### 4.3 HF Jobs — $7.19 exact

`l40sx1` @ $1.80/h (proven) × **3.99 h = $7.19**: independent reproduction run on a different GPU/driver for the release model card (Stage-3 suite rerun + packaging + upload under `ahrazzle/`).

### 4.4 Grand total

$87.00 (Nebius) + $35.00 (Modal) + $7.19 (HF Jobs) = **$129.19 exact**. Local RTX 3080 Laptop: $0 Stage-0 (kernel port, W4 quantization of 4B, draft-head architecture probes).

---

## 5. Stage-1 Kill Gate — Exact Spec (≤$2.00, ≤25 min, R4-auditable)

**Job:** one Modal L40S, 22 min wall, self-contained (W4-quantizes Qwen3-4B in-job via verified `w4()` RTN, ~3 min, then runs all arms sequentially on one GPU). Planned cost $0.85; **hard cap $2.00** (Modal spending limit); kill the job at 24 min regardless.

**Arms (matched: same 600 held-out sequences — WikiText-2/C4 mix + GSM8K-style prompts — same seeds, same γ=5):**
- **T (treatment):** draft head (1 layer, hidden 2560, W4) trained 3,000 steps **on the frozen W4 target's hidden manifold** (objective 2.3).
- **N1 (manifold-mismatch null):** identical head trained on **FP16** target hidden states, evaluated against the W4 target — the EAGLE-3-as-published pairing.
- **N2 (alignment null):** same head, shuffled hidden/target pairing (chance-level acceptance upper bound).
- **N3 (no-draft):** W4 AR baseline (speed reference, c measurement).

**Endpoints (pre-registered, paired bootstrap over 600 sequences, Holm across m=4):**
1. token acceptance rate α (exact-match, greedy) and acceptance length τ;
2. α_T − α_N1 (manifold-lock effect);
3. draft cost ratio c (measured wall) and projected speedup E[τ]/(γc+1) at B=1,2,4,8;
4. W4 target sanity: PPL ratio vs FP16 ≤ 1.25.

**PASS (all required):** α_T ≥ 0.80 **and** α_T − α_N1 ≥ +0.10 **and** c ≤ 0.20 **and** projected B=1 speedup ≥ 1.8× **and** PPL ratio ≤ 1.25, Holm p < 0.01 vs N2.
**KILL (any):** α_T < 0.65, or gap < +0.05, or c > 0.20, or projected speedup < 1.5× → spend $0 more; pivot to **D1-lite release** (pure verified W4A16_g128 kernel package + KD-QAT quality arm — still a shippable 3.03× verified result).
**Downgrade clause (pre-registered):** if a 2505.22179-style hierarchical baseline matched within the same $0.85 matches α_T, novelty downgrades N2→N1 and the release claim pivots to kernels + energy benchmark.

**R4 audit:** thresholds file SHA-256-hashed before launch; seeds + all arm outputs logged; 3-mode CPU replay verification (`-I -B`, `-I -O -B`, `-I -B -W error` byte-identical, 0 bare asserts, ≥30 planted faults caught — same discipline as `verify_v5.sh`); no threshold relaxation post-hoc; matched nulls mandatory.

---

## 6. Top-3 Failure Modes & Pre-Mortem Kill Switches (Required Section 4)

1. **T1 — acceptance α stays low on the quantized manifold** (draft head lacks capacity to model quantization-induced hidden perturbations; manifold-lock objective insufficient). *Catch:* Stage-1 α_T ≥ 0.80 gate, $0.85. *Kill switch:* pivot to D1-lite (W4 kernel + KD-QAT package); do not spend Stage-2.
2. **T4 physics — speculative multiplier decays with batch / naive stacking collapses.** At B≥8 verify is already batched; the brief's 8–11× becomes ~3–4×. *Catch:* Stage-1 measures c and projected speedup at B=1,2,4,8 honestly. *Kill switch:* regime dispatch MLS only at B≤2 (V5 crossover pattern); publish the honest per-batch matrix; never claim the naive product.
3. **T1/T4 — quality recovery fails:** KD-QAT cannot close the W4 PPL gap (verified 17.94 vs 15.30 dense on 1.5B) or draft training diverges on the quantized manifold (loss spikes from quantization noise). *Catch:* Stage-1 includes a 500-step QAT probe measuring PPL-trajectory slope + draft-loss stability. *Kill switch:* ship zero-shot Cholesky-RTN W4 (verified 17.94 PPL) without QAT; claim kernel + speculative only, with quality clearly labeled.

**Pre-mortem extras:** Nebius rate/cardinality drift → hard $87 cap, Arm C as flex buffer, weekly token audit; Modal price changes (Dec 7 2026 adjustment precedent) → re-verify rates at launch, $1.24 contingency; HF Jobs availability → Stage-3 runs on Modal L40S first, HF Jobs as independent reproduction only; local GPU thermal throttling during Stage-0 → V5 diode-coupled SEIG-5 telemetry discipline reused.

---

## 7. Release Acceptance Criteria (real benchmark targets — measured, not roofline)

| Axis | Target | Baseline |
|---|---|---|
| Decode tok/s E2E, B=1, L40S | **≥7× vs FP16 AR** (measured; roofline 10.1×) | FP16 torch.compile, Marlin W4, AWQ W4, EAGLE-3-on-FP16 |
| Decode tok/s, B=32 | ≥1.9× vs FP16 (V5 measured 2.036× W4-only) | same |
| Prefill 2K | ≥1.5× vs FP16 | same |
| Energy, B=1 | **≥6× tok/J (NVML-measured)**, J/tok reported on model card | FP16 AR |
| Speculative | α ≥ 0.80, τ ≥ 3.0, c ≤ 0.20, **KL = 0.0000 exact** vs shipped W4 target | EAGLE-3 acceptance published alongside |
| Quality | GSM8K within 1.5 pp, HumanEval within 2 pp, MMLU-Pro within 1.5 pp of FP16; WikiText-2 PPL ratio ≤ 1.10× (post-KD-QAT) | FP16, ParetoQ, QuIP#, BitNet-b1.58-2B-4T rows in the same table |
| Long context | RULER/needle @ 32K within 2 pp of FP16 | FP16 |
| Footprint | ≤2.2 GiB total (4B stack) — runs on 8 GiB consumer GPU | FP16+EAGLE-3 does not fit |

---

## Appendix A — Verified artifacts this blueprint builds on (inspected)

- `gpu_async_hardware_mcp/kernels_v5.py`: `_linear`/`_gemv` uint32 k-major W4A16_g128 (bit-trick dequant `(code|0x6400)−1031.0`), `_swi_thresh` fused SwiGLU+threshold+compaction, `_feedback` serial-column Cholesky-GPTQ ternary kernel, `striped()` packing, `route()`.
- `gpu_async_hardware_mcp/qwen_v5.py` + `qwen_v4.py`: `inverse_factor` (Hadamard-128 → damped Gram 0.01·mean-diag → reverse Cholesky → R=U⁻¹, G⁻¹=RᵀR), `gptq` (per-128-panel iterative scale, 6 iterations, keep=|a|>0.5s, error feedback e=(v−q·s)/R_ii, w−=e·R_i,:), `w4` (train-weighted Hessian-diagonal clip-search RTN), PROTECTED=(0,26,27).
- Measured results cited: 3.0341/2.1909/1.9950/2.0357× at B=1/2/8/32; EDP 9.7812× B=1; fused SwiGLU 3.5262×; 179.90 GB/s full-W4 B=1; ternary PPL 136.329→84.550 with {L0,L26,L27} W4; dense 15.3002 / full-W4 17.942 PPL; 600/600 Holm p=0.009983; LPI-329 isotropy (1.0342× best permutation, 0/7 at 2×, 93.6/99.86% B=8/32 union); LPI-328a/c hard kills.

## Appendix B — Assumptions register (flagged, not validated)

1. Nebius TF per-model rates ($1.20/$4.40/M out etc.) are aggregator-cited Dec-2026 values within the $0.06–$15/M range; re-verify at spend time. Nebius TF hidden-state exposure is **not** assumed.
2. Modal per-second rates are Dec-7-2026 values; re-verify at launch.
3. RTX 3080 Laptop theoretical 448 GB/s assumes 14 Gbps GDDR6; V5-measured 179.9 GB/s is the ground truth used for efficiency-adjusted numbers.
4. Draft cost ratio c=0.10–0.20 is a plan range; Stage-1 measures it exactly (pass threshold c ≤ 0.20).
5. α=0.80–0.90 on the quantized manifold is the hypothesis Stage-1 falsifies; all stacked speedups are conditioned on it.
6. Qwen3-4B-Instruct-2507 exact param count 4.02B; W4 GiB figures include g128 fp16 scales.
