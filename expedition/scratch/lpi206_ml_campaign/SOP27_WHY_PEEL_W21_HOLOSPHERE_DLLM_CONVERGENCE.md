# SOP-25 x SOP-27 Peel | W21 Holosphere x dLLM Convergence | 2026-12-21
Evidence: WAVE1B_QWEN3_DLLM, WAVE1C_MDLM_OWT, LPI217_BATCH_D1_MACRO_EIGENSWA, LPI217_BATCH_D2_NANOGPT, LPI215_BATCH_B_SYS (all under lpi206_ml_campaign/).
## A. Holospheric / Radial-Gauge Convergence (PI Q29-30, Batch D1)
### T1 Prototype/Capacity/Bug Split
- BF16 overflow: engineering artifact. Half-ULP relative threshold [1/510, 1/256]. MACRO blog matched norm 138.1925 (BF16) vs 11.4207 (FP32), ratio 2.62e-5, loss gap +1.13. Not geometry.
- AdamW WD drift: exact stationary radius Q_* = S^2/[1-(1-ηλ)^2]. Dynamics artifact, not quotient structure.
- RMSNorm ε: ρ^2 = ε + ||x||^2/d breaks exact homogeneity. Radial eigenvalue ε/ρ^3 vanishes as ||x||→∞. Numerical stabilizer, not structural.
- SwiGLU 302x outlier (max/median RMS, final layer, Wave 1B): capacity concentration, local diagnostic only.
- Measured radial/tangent gain 2.27e-9 at 195 sites: equals ε/ρ^2, implies ||x||^2/d ≈ 4.4e8·ε. Confirms the blind spot numerically; does not cause it.
- CERTIFIED_BEDROCK: quotient S^{d-1} = (R^d\{0})/R_{>0} survives removal of all four artifacts (T3). None produces it.
- FALSE_BEDROCK_SUSPECT: any claim that BF16 range, WD drift, or ε causes the sphere.

### T2 Basis/Metric/Representation Swap
- Non-homogeneous activations (biased SwiGLU, GELU): degree-0 homogeneity f(cx)=f(x) breaks exactly. Sphere disappears as symmetry.
- Unbounded linear head z = Wx with no preceding norm: radial scaling changes logits linearly. Quotient is not a symmetry of the raw head.
- Exact boundary: quotient is an imprint of tooling wherever a normalization layer, constrained optimizer, or spherical codebook exists. Intrinsic only for finite-precision projective maps where error is relative: observable is d_P(u,v) = min_{c>0} ||u-cv||/||u||.
- Hadamard rotation preserves ||x|| exactly (orthogonal). STQ 3.59 bpw KL 0.0353 vs NVFP4 0.0491 (Batch B, matched KV): basis choice changes reconstruction error at fixed energy, empirically.
- OPEN_BOUNDARY: no theorem that Hadamard-128 minimax spherical error is strictly below identity-basis for all weight distributions. Empirical only.
- FALSE_BEDROCK_SUSPECT: "the sphere is intrinsic to neural networks" without naming the normalization/quantization predecessor.

### T3 Dual/Quotient/Inversion Flip
- Remove RMSNorm, use gauge-fixed (r,θ) with r = ||x|| preserved: radial error becomes visible to norm metrics, tangential invisible. Inversion swaps which error class is observable. Neither is removable; the split is exact.
- Exact chord shrinkage: unit u,v at angle θ, ||(u+v)/2||^2 = cos^2(θ/2). Jensen gap sin^2(θ/2) ≈ θ^2/4. Observable whenever EMA/SWA averages in Euclidean coordinates.
- Under RMSNorm the radial component is divided out (eigenvalue ε/ρ^3). Chord shrinkage becomes observable only through direction change of the mean, not magnitude.
- Exact commutator obstruction: [P_⊥,S]_{ij} = n_i n_j (λ_i-λ_j)/||n||^2 in K = Q_R⊗Q_L coordinates (D1 §5). Projection and spectral readout do not commute unless λ is constant on the constraint normal. Reproject P_⊥SP_⊥ or retract after filtering.
- CERTIFIED_BEDROCK: J_x x = (ε/ρ^3)x and J_x v = ρ^{-1}v for v⊥x. Exact eigenstructure; ratio ε/ρ^2 = ε/(ε+||x||^2/d).

### T4 True-Bedrock Certificate
CERTIFIED_BEDROCK (exact identities / tight inequalities):
1. RMSNorm Jacobian J_x = ρ^{-1}(I - xx^T/(dρ^2)); eigenvalues 1/ρ (tangent, mult d-1), ε/ρ^3 (radial, mult 1).
2. Chord: ||(u+v)/2||^2 = (1+cos θ)/2 for unit u,v; gap = sin^2(θ/2).
3. KKT allocation: min Σ a_i/x_i s.t. Σ c_i x_i ≤ K gives x_i* ∝ √(a_i/c_i), minimum (Σ√(a_i c_i))^2/K. Exact Cauchy-Schwarz.
4. Suffix bound: E L(w_τ) ≤ L_* + D^2/(2S_1) + G^2[Σ_{t<τ} η_t^2/S_{t+1} + η_τ]/2, S_t = Σ_{j=t}^τ η_j. Exact via η_k/(S_k S_{k+1}) = 1/S_{k+1} - 1/S_k.
5. PC-WSC: (H+aI)^{-1} shares eigenvectors with H, eigenvalues (h_i+a)^{-1}. Exact spectral shift.
6. Orthogonal invariance: ||Hx|| = ||x||; E||Q(Hx)-Hx||^2 = E||H^TQ(Hx)-x||^2 redistributes error at fixed total energy.
7. Gauge transport: homogeneous degree m, (a,b_in,b_out)→(ca,cb_in,c^{-m}b_out) preserves function exactly.
8. Absorbing monotonicity: m_{k+1} ⊆ m_k implies zero committed revocations for pure absorbing samplers without remasking. Kernel support property.
9. Factorized entropy: H(X_{1:L}) ≤ Σ_i H(X_i), equality iff independent; gap = total correlation.
OPEN_BOUNDARY: (a) tightness of minimax spherical quantization bound for Hadamard-128; (b) transfer of Eigen-SWA training-time readout gain to inference-time logit smoothing (D1: training gain cannot establish inference gain); (c) exact imprint-vs-intrinsic boundary for projective finite-precision maps.

## B. Wave 1B/1C Diffusion Expectation-Mismatch Inversion (SOP-25)

### Mismatch 1: Zero committed revocations
- Naive intuition: turbulent revocation. Reality: absorbing kernel q_t(a|x_i) = (1-t)δ_{x_i}(a) + tδ_M(a) has a support constraint: once unmasked, position i enters the conditioning set permanently.
- Operator: P(revocation at step k) = 0 exactly for pure absorbing samplers. The flips metric counts precommit top-1 changes on still-masked sites only, not revocations.
- Uniform-state models (sumi-7b): kernel q_t(a|x_i) = (1-t)δ_{x_i}(a) + t/V permits resampling to any token. No support constraint; revisions possible.
- CERTIFIED_BEDROCK: zero revocations is a kernel support property, not a tuning success.

### Mismatch 2: Logit-EMA (A3) strictly worsens NLL on both models
- Operator: z̄_k - z_k = (1-α)(z̄_{k-1}-z_{k-1}) - (1-α)(z_k-z_{k-1}). Context-jump bias persists at zero noise because the conditioning event changes every scan.
- Wave 1B: A3/16 flips 205→178 vs A2 yet NLL .1341→.2209. Wave 1C: A3/32 flips 5.222→4.990 yet NLL 2.562→3.048. Damping cuts churn, injects stale-context bias.
- Asymptotic bias: E[z̄_k]-z_k = (1-α)Σ_{j<k} α^{k-1-j}(z_j-z_k) ≠ 0 when z_j≠z_k from context change.
- CERTIFIED_BEDROCK: EMA across nonstationary conditioning has nonzero bias equal to the exponentially weighted context-jump difference. Fix: reset on context/time hash change, charged as NFE.

### Mismatch 3: Margin-latching (A2) speedup + diversity collapse + NLL improvement
- Operator: commit x_i = argmax π_i when max π_i ≥ τ. Per-site NLL: -log max π_i ≤ H(π_i) since H(π) ≥ -log max π. Sampling yields E[NLL] = H(π_i). So E[NLL|argmax] ≤ E[NLL|sample] exactly.
- Teacher NLL measures self-consistency (masked CE under own conditionals), not ground truth. Mode-seeking trap: repetitive high-confidence loops minimize it.
- Diversity collapse: argmax commit is deterministic per snapshot. H(X_{1:L}) ≤ Σ H(X_i); latching drives each H(X_i)→0, joint entropy drops at least as fast. Wave 1C: D2 0.723→0.508, repeat 0.461→0.620.
- CERTIFIED_BEDROCK: E[-log max π] ≤ H(π) is exact. Teacher-NLL improvement under latching is a mathematical consequence of mode-seeking, not evidence of quality.

### Future-Back Inversion (SOP-27 Step 3)
Standing in a solved future where dLLMs beat AR on speed AND quality, these current defaults are obviously broken:
1. "Teacher NLL / self-consistency certifies quality." Broken: it rewards mode-seeking degeneration (Mismatch 3).
2. "EMA smoothing transfers from training readout to inference decode." Broken: context nonstationarity invalidates it (Mismatch 2, D1 §5).
3. "Quantization error is basis-independent at matched bpw." Broken: STQ Hadamard-128 trellis KL 0.0353 beats NVFP4 0.0491 (Batch B).
4. "Absorbing-mask models need revocation mechanisms." Broken: support constraint already forbids revocations; the real problem is error correction via joint verification, not revision.
5. "More decode steps = more quality." Broken: A2 achieves 2.03x-3.40x fewer NFE with lower Teacher NLL, but that metric is trapped (see 1).

Braided operator (Suffix-KKT x Joint-Dependency/PACT Commit x Hadamard/PC-WSC Value-Brake Quant):
Decode step k: (i) compute per-site entropy u_i = H(π_i) and suffix weight from a(t) = η(t)^2/∫_t^T η; (ii) allocate scan budget n_i ∝ √(u_i·w_i/c_i) by exact KKT; (iii) commit site i only if margin ≥ τ AND joint verifier V(committed ∪ {x_i}) passes (parse, factual key, constraint, repetition); (iv) quantize weights in Hadamard-rotated basis with PC-WSC ridge a calibrated on the radial/tangent Fisher split M = J^T A^T(diag(p)-pp^T)AJ, preserving Value-Brake signed margin V_1 < 0 on sensitive layers.

## Wave 2 Falsifiable Predictions (Paper 3 v2)

P1 Radial/tangent quantization split. Hadamard-rotated group-32 INT4 with Fisher-matched per-channel scales beats identity-basis at matched bytes.
- Control: identity-basis group-32 INT4, matched scale granularity, matched total bytes, same calibration set.
- Kill gate: KL(FP‖Q)_Hadamard / KL(FP‖Q)_identity > 0.80 (under 20% improvement) on ≥4/5 seeds kills the spherical-rotation hypothesis.

P2 Context-reset EMA. Resetting logit-EMA on context/time hash change eliminates the A3 NLL regression while preserving flip reduction.
- Control: A2 (no EMA), A3 (plain EMA), A3-reset (hash reset), shuffled-diagonal EMA null. Equal NFE including auxiliary forwards.
- Kill gate: NLL(A3-reset) - NLL(A2) > 0.02 nats at cap 16 and 32 on both Qwen3-diffusion and mdlm-owt kills the context-bias explanation. Also kill if flip reduction vs A2 is under 10%.

P3 Joint-commit diversity rescue. Adding a joint verifier (code parse + factual key + repetition penalty) to margin-latching recovers D2 ≥ 0.95x stock at ≥1.5x NFE speedup.
- Control: A2 alone, A2 + per-site repetition penalty only (no cross-site check), stock A0. Matched NFE.
- Kill gate: D2(A2+joint)/D2(A0) < 0.95 OR NFE speedup < 1.5x kills. Numeric: D2 ratio < 0.95 or NFE ratio > 2/3 kills.
