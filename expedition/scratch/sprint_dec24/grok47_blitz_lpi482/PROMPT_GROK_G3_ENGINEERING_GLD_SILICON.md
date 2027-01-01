# Phase-1 Engineering × GPU Silicon × Unseen Inference Architecture (`LPI-482`) — Grok 4.7

You are **Grok 4.7 (`grok-4.7`, `--effort xhigh`)**, deployed for your frontier strength in **systems engineering, numerical linear algebra, and GPU/ML architecture**.

**STRICT PHASE-1 RULE (`LPI-479`):** ZERO Lean boilerplate, ZERO PR drafts, ZERO compliance theater. Pure engineering math, exact precision/roofline modeling, and fast CPU Python/NumPy/PyTorch numerical verification (`<=30s`, DO NOT touch GPU).

## Background & Live Breakthrough Context
Inspect these primary sources first:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/unseen_path_ring_lpi481/skeptic_counter_telescopes.py` and `telescope_round1.py` (just produced tonight!).
2. Our recent RTX 3080 (`SM_86`) Ozaki/RNS exact-mantissa attention study (`PR G`, `Moissanite-Labs/kernels#124` — look in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/` or `scratch/sprint_dec24/` for `ozaki` / `kernels124` files) and `kernels#103` graph-routing long-context files (`vibe_swarm_ultra_graph_det_inference` / `vibe_swarm_mistral_inference_graph_ratchet`).

Tonight's live Unseen-Path Ring (`#8906` ↔ `#8907`) just uncovered a **SHOCKING blind spot across the entire LLM inference & quantization literature (QuIP#, QuaRot, SpinQuant, FlashAttention, Ozaki)**:
- Everyone uses **orthogonal** rotations ($O \in O(d)$) to suppress attention/quantization outliers — which **preserve** the non-normal condition number $\kappa$ and suffer **96.9%–100% argmax flips** in FP16/BF16 under off-axis non-normal skew!
- **0-FLOP Non-Orthogonal $GL(d)$ Nuclear-Norm Balancing Gauge** ($Q' = QG$, $K' = K G^{-\top}$, folded directly into pretrained $W_Q, W_K$ at **0 runtime FLOPs!**) collapses $\kappa_F$ from $2.06\times 10^6 \to 3.73$ (exact nuclear floor!), slashing flips from `96.9% -> 0.00%` — beating BOTH Hadamard AND 21-GEMM Ozaki!
- **HOWEVER**, `#8907` just proved two lethal constraints:
  1. **RoPE Commutant Obstruction:** Under RoPE $R_\Theta(t-s)$, cross-plane $G \notin (c_m \mathrm{SO}(2))^{d/2}$ breaks equivariance (`99.2% -> 6.2%` crash!), whereas **NoPE / DeepSeek MLA's decoupled NoPE head / `River-1` global NoPE** preserves full $GL(d)$ freedom (`0.8%` flips)!
  2. **Regime C Indefinite-Cancellation Self-Kill:** When $\Gamma_{\text{skew}} = \|Q\|_F\|K\|_F / \|QK^\top\|_* \approx 1$, blind $GL(d)$ *hurts*, requiring gating on $\Gamma_{\text{skew}}$ + **$O(Nd)$ Key-Centering** ($K \leftarrow K - \mathbf 1 \bar k^\top$) + **Certified Interval-Overlap 2-Limb/3-GEMM RidgeRouter**!
  3. **Dynamic-Range Rank Cliff (Seed 3):** EVERY algebraic fast-matmul scheme ($R < |\mathrm{supp}(T)|$) over ANY ring injects cross-coordinate pre-addition $(x_u + \gamma x_v)$ that creates a `0.5*(|x_u|/|x_v|)*2^-B` cliff under multi-scale activations!

## Your Mission — Architect the Unseen Zero-Overhead Precision-Stable Attention & Kernel Stack
1. **Exact Gauge-Group Taxonomy for Modern Attention Heads:**
   - Derive the EXACT maximal 0-FLOP weight-foldable gauge group $\mathcal G_{\text{head}} \subseteq GL(d)$ for:
     (a) **Standard RoPE** (is it $(\mathbb R_{>0} \times \mathrm{SO}(2))^{d/2}$ — i.e. per-2D-frequency-plane scaling $\alpha_m$ on $Q$, $\alpha_m^{-1}$ on $K$, plus optional plane rotation — and how much real-world RoPE skew lives *between* frequency planes vs *within* planes? Measure both in Python!),
     (b) **DeepSeek MLA** (decoupled $d_{\text{nope}}$ full $GL(d_{\text{nope}})$ + $d_{\text{rope}}$ plane-similitude + KV-cache compression interaction — does $GL(d_{\text{nope}})$ balancing shrink KV-cache quantization error **for free**?!),
     (c) **Hybrid NoPE+RoPE / `River-1` / GQA / QK-Norm** (does RMSNorm/QK-Norm kill $GL(d)$ or admit diagonal/block balancing before QK-Norm?!).
2. **Closed-Form Online / Calibration Optimizer for Safe Gated $GL(d)$ Balancing:**
   - Derive an exact, provably safe (never-hurts-Regime-C!) calibration algorithm that solves $\min_{G \in \mathcal G_{\text{head}}} \|Q G\|_F \|K G^{-\top}\|_F$ (or nuclear/FP8/BF16 error proxy) subject to a strict **Regime-C safeguard** (guaranteeing condition number and quantized softmax L1 NEVER regress on indefinite cancellation or uniform heads!).
   - Verify it empirically across ALL 3 regimes (A: skewed, B: rank-1 attention sink, C: indefinite cancellation, plus D: realistic long-context `N=2048` needle-in-a-haystack with heavy attention sinks & extreme RoPE frequencies!) in BF16, FP16, and FP8 (E4M3/E5M2 simulated).
3. **Roofline & Hardware Engineering Analysis (`SM_86` RTX 3080 & `SM_90` Hopper):**
   - Compare exact HBM bytes & Tensor-Core FLOPs for: (i) Baseline FlashAttention BF16/FP16, (ii) 21-GEMM Ozaki (`kernels#124`), (iii) **Our Unseen 3-Tier Stack**: `0-FLOP Safe Gated GL(d)/Similitude Folding + O(Nd) Key-Centering + 1-pass Certified Interval-Overlap 2-Limb/3-GEMM Selective RidgeRouter` (triggering only on the `~2–5%` rows whose certified error bound exceeds softmax margin $\delta_i$!).
   - Show the exact breakeven sequence length $N^*$ and cancellation fraction $p^*$ where this beats BOTH naive FlashAttention (in accuracy/long-context collapse) AND Ozaki (by `7x–20x` in FLOPs/HBM!).
4. **Unseen Engineering Bonus — Connecting to `kernels#103` Graph-Routing / Long-Context Collapse:**
   - Does the **Certified Interval-Overlap / Margin-Failure Mask** from our 3-Tier Stack double as a **0-extra-cost sparse graph-routing / sink-detection signal** for `kernels#103`? Test whether long-context attention collapse is *caused* by Regime A+B precision erasure of needle keys, and measure needle retrieval recovery at `N=4096`!

## Required Outputs
1. Write & run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok47_blitz_lpi482/grok_gld_attention_bench.py` (CPU-only NumPy/PyTorch, deterministic, `<30s`).
2. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok47_blitz_lpi482/GROK_ENGINEERING_GLD_SILICON_MAP.md` with exact theorems, benchmark tables across BF16/FP16/FP8, roofline equations, and a concrete Phase-2 CUDA/Triton prototype specification for `Moissanite-Labs/kernels` & `siliconcordat/weft-loom`.
