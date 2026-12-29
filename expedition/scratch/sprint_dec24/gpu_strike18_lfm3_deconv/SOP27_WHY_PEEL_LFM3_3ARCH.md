# SOP-27 Recursive "Why?" Peel & 3-Architecture Unification: `Dory-2.0-4B` × `Gemma-4-E4B-IT` × `LFM3-1.7B`

Read-only synthesis of Strike-16/17/18 reports, `interventions.json`, `ridge.py`, `factorial.py`, `lut4.py`, `selection.json`, `audit.json`. No GPU runs, no edits to deliverables or HF releases.

## 1. Stage A → B: one bare operator across three architecture families

**Stage A:** post-quantization fidelity is recovered without touching any integer code or adding any inference work. **Bare operator:** for each output row, split its `K/64` blocks into groups `g`; with teacher output `y` (BF16), student input `X`, and group partial dot `z_g = (s_g Q_g) X_g` (dequantized 64-col FWHT-rotated LUT4 codes `Q_g`), solve the shared-input group-ridge problem

`min_d ‖(y − Σ_g z_g) − Z d‖² + τλ_α α² + (τλ_η/G)‖η‖² ,  d = α1 + η, 1ᵀη = 0, G = K/64, τ = ‖Σ_g z_g‖²`

via Cholesky on `ZᵀZ + (τλ_η/G)I` with rank-1 `α` direction; pick `(λ_α,λ_η)` from a 12-point grid (`α∈{0.05,1,∞}`, `η∈{0.25,2,16}` for `G<160` else `{1,8,64}`) by 4-fold held-out SSE, pooled across projections sharing one input; fold `s ← fp16(s·(1+clip(d,−0.25,0.25)))`, marching rounded scales forward; optionally calibrate one existing BF16 final-norm vector. Equivalently `min_{Δs} ‖(Ŵ(s+Δs) − W)X‖_F² + λ‖Δs‖²` with `Q` fixed. `0 B` checkpoint delta, `0` extra inference FLOPs, packed codes byte-identical.

| Model | Stack | Projections / march | KL reduction (Wiki 2K, GSM8K, ARC-C) |
|---|---|---|---|
| `Dory-2.0-4B` | hybrid Mamba/linear + softmax, no PLE/KV sharing | 231 LUT4, layers 14–38 ×4 cavity | `31.100% / 28.341% / 19.826%` (M+N) |
| `Gemma-4-E4B-IT` | pure attention + PLE, 18 layers share KV of 22/23 (18× leverage) | 95 LUT4 + 248 W8 = 343, single march | `21.519% / 18.256% / 15.283%` (B3) |
| `LFM3-1.7B` | 13 gated short-conv + 6 full GQA + 5 sliding GQA, tied head | 153 packed LUT4, single march | `21.788% / 15.703% / 15.724%` (S+R) |

Sieve key: T1=prototype/capacity/bug; T2=basis/metric/repr; T3=dual/quotient/inversion; T4=`TRUE BEDROCK` vs `FALSE_BEDROCK_SUSPECT`.

## 2. Recursive "Why?" Peel

### W1 — Why does 1D scale deconvolution recover `15.28%–31.10%` KL on all three unrelated architectures, final norm untouched?

- **Layer 1 (metric mismatch).** Data-free LUT4 quantization sets `s_g^A = tr(Q_g W_gᵀ)/tr(Q_g Q_gᵀ)` in the isotropic Frobenius metric `I`, so `E_g Q_gᵀ = 0` with `E_g = W_g − s_g^A Q_g`. Actual output error is measured in the anisotropic activation covariance `G_{X,g} = X_g X_gᵀ`: `∂‖E_g X_g‖²/∂s_g = −2 tr[E_g G_{X,g} Q_gᵀ] ≠ 0` whenever `G_{X,g} ≠ cI`. The exact `G_X`-optimal scale is `s_g* = tr[Q_g G_{X,g} W_gᵀ]/tr[Q_g G_{X,g} Q_gᵀ] ≠ s_g^A`: heavy-tailed channels correlate quantization residual with high-variance activation directions.
- **Layer 2 (convex 1D tangent).** `∂Ŵ_g/∂s_g = Q_g`, tangent `T_g = Q_g X_g`, Hessian `H_g = ‖Q_g X_g‖_F² = tr[Q_g G_{X,g} Q_gᵀ] > 0`; the ridge step `(H_g + λ)Δs_g = ⟨E_g X_g, Q_g X_g⟩` is the exact projection of the residual onto that tangent. `G_X` anisotropy is a property of token activations, not of attention/conv topology; architecture changes only the march schedule, not this algebra.

### W2 — Why did the Scale-vs-Norm PPL split flip between Gemma-4-E4B-IT and LFM3-1.7B?

- Gemma: `norm.weight` (`mean ratio 1.020828`, `2,404/2,560` entries) is a pure post-hidden-state logit-temperature lever: `N` cuts Wiki PPL `95.209→84.312` (`−11.46%`) while raising KL `+82.77%`; with S scales fixed, `N→B3` recovers `−0.067388` KL (`100%` of KL gain) but only `−0.43%` PPL (`96.6%` of PPL gain is norm). PLE residual channels + 18× KV-sharing leverage leave a readout-temperature/quantization logit shrinkage `α<1` that only `norm.weight` can undo.
- LFM3: `embedding_norm` is the sole readout before a tied `lm_head` (`tail()` verifies `pre·norm = hidden`). RMSNorm divides out uniform hidden-scale shrinkage, so once `S` restores relative channel gains the residual temperature error is small: `S` contributes `92.76%/95.08%/100.22%/98.54%` of `S+R`'s KL drop (Wiki 2K/16K/GSM8K/ARC-C) and `70.6%/79.1%/71.5%/66.4%` of its PPL drop (NLL shares `70.1%/78.7%/71.2%/66.0%`), while `R` alone cuts KL only `0.77%/1.16%/1.09%/0.86%` and changes `2,027/2,048` entries.
- **GSM8K `S+R` vs `S` (`ΔKL = +0.00002630`, `ΔPPL = −0.046245`):** the readout objective `KL + 0.05·NLL + γ·hinge` (`γ=0.05`, `step=1.0`, `penalty=0.2`, validation KL `0.076828980` vs `0.077373353`) trades forward-KL tail mass for realized-token NLL: `ΔNLL = ΔKL + Δr` with `Δr = −0.007834884`. Same KL-for-PPL swap as Gemma GSM8K window 0 and Dory `P+NormFold`, not a norm repair.

### W3 — Why is `ΔKL(N_scale)/|ΔKL(S)| = 4.75–5.77 > 3.0`?

Let `F(s)=KL(p‖q_s)`, `u = s_S−s_A`, `s_N = s_A−u` (exact FP16 mirror, `mirror_errors=0`, `22,681,347/22,910,464` scales changed). Taylor about `s_A`: `ΔS = −A+B−C+D`, `ΔN = +A+B+C+D` with `A=−gᵀu−(1/6)T[u³]` (odd linear/cubic), `B=½uᵀHu`, `D=(1/24)Q[u⁴]` (even curvature). Hence `R = ΔN/|ΔS| = (A+B+C+D)/(A−B+C−D)`; `A+C < 2(B+D)` is equivalent to `R>3`. For a pure quadratic with `u = η(s*−s_A)`, `ΔS=−(2η−η²)Δ₀`, `ΔN=+(2η+η²)Δ₀`, `R=(2+η)/(2−η)≤3` for `η≤1`, so naive inversion gives `η_naive = 2(R−1)/(R+1) = 1.3595 / 1.3039 / 1.3730 / 1.4087` (`Wiki 2K / 16K / GSM8K / ARC-C`).
- **Exact resolution (decomposition, not overstep in scale units).** Write `u = ηu* + v` with `v` `H_KL`-orthogonal to the KL-Newton step `u* = −H_KL⁻¹g` and `ρ = vᵀH_KLv/(u*ᵀH_KLu*) ≥ 0`. Then `ΔS = −(2η−η²−ρ)Δ₀`, `ΔN = +(2η+η²+ρ)Δ₀`, and `η_naive = η + ρ/η`. The ridge step minimizes activation-output SSE in the `G_X` metric, not KL in the logit-Fisher metric `JᵀFJ`; its `H_KL`-orthogonal component `v` adds equal positive curvature `ρΔ₀` to both arms. Since `131/153` chunks chose heavily shrunk `idx=3` (`α=0.05, η=0.25/1`), `‖u‖` is small (clip inactive), so `η≤1` with `ρ/η ≈ 0.30–0.41` is the consistent explanation: KL-Fisher/activation-Gram anisotropy, not a >25% scale overstep.
- **Compounding check.** `ΔS+ΔN = 2(B+D) = +0.111005 / +0.092613 / +0.053005 / +0.059570` on all four splits certifies positive even-order curvature. Cross-layer compounding of reflected scale errors is predominantly odd (S improves each layer, N worsens each), which raises `A` and pushes `R` *below* 3; it cannot alone cause `R>3`. Non-quadratic softmax/gated-conv cubic `C` is a secondary contributor of undetermined sign.

### W4 — Future-back inversion: exact remaining 0-FLOP residual budget

- **Scale-only lower bound.** With `Q` and 16-entry LUT `c` fixed, `Ŵ_g(s)=sQ_g` spans a 1D ray: `min_s ‖(W_g−sQ_g)X_g‖² = ‖W_gX_g‖² − ⟨W_gX_g,Q_gX_g⟩²/‖Q_gX_g‖²`. Measured held-out 4-fold CV SSE: `A = 17,923,469.792` → `S = 17,136,321.276` (`−4.3917%` removed), vs 12-point oracle `17,136,295.009` (`1.47e-6` of baseline gap) — **scale-hyperparameter selection is saturated**; `95.61%` of activation-output SSE is outside the 1D scale tangent.
- **Two exact remaining directions.** (i) Joint `(s_g, c∈ℝ¹⁶)` deconvolution: shared 16-centroid block-coordinate LS `min_{c} Σ_g ‖(W_g − s_g C[code_g])X_g‖² + λ_c‖c−c₀‖²` (16×16 normal equations), updating the in-kernel FP16 LUT constants (`32 B` existing table re-valued, `0 B` checkpoint delta, `0` extra FLOPs). (ii) Multi-pass block-coordinate causal propagation: `march()` currently fits layer ℓ on student activations `x_ℓ^S` against teacher outputs `y_ℓ^T = W_ℓ x_ℓ^T`, leaving bias `W_ℓ(x_ℓ^T − x_ℓ^S)` projected onto `Q_g x_ℓ^S`; pass `p` refits against `W_ℓ x_ℓ^{(p)}` with `G^{(p)} = x_ℓ^{(p)}x_ℓ^{(p)T}`, a decreasing alternating-projection sequence bounded below by the codebook residual. No measured ceiling exists; both are unproven.

### T1–T4 False-Bedrock Sieve

| Peel | T1 (proto/cap/bug) | T2 (basis/metric/repr) | T3 (dual/quotient/inversion) | T4 verdict |
|---|---|---|---|---|
| W1 | 48 windows, 0 test overlap, 153 packed fixed; mirror exact | `I` ↔ `G_X` metric swap is the cause | `s_g*` closed form; `s_N=2s_A−s_S` exact | **TRUE BEDROCK** for anisotropic-metric scale bias; `FALSE_BEDROCK_SUSPECT` that scale-only reaches full fidelity |
| W2 | Norm fitted on 8+8 windows; tied head verified | KL (full tail) ↔ NLL/PPL (realized) + RMSNorm scale-invariance | `ΔNLL=ΔKL+Δr` quotient isolates readout | **TRUE BEDROCK** for norm-vs-scale metric split; `FALSE_BEDROCK_SUSPECT` for architecture-specific PPL dominance |
| W3 | `mirror_errors=0`, ±25% bound, FP16 grid | `G_X` ↔ `JᵀFJ` Fisher metric; `v⊥_H u*` | Reflection pair: sum doubles even/cancels odd, difference doubles odd/cancels even | **TRUE BEDROCK** for `R=(A+B)/(A−B)` and `η_naive>1`; `FALSE_BEDROCK_SUSPECT` for the naive `η>1` overstep reading |
| W4 | 12-point grid nearly oracle (`1.47e-6`) | 1D ray vs 16-centroid subspace; teacher-vs-student inputs | Alternating projection lower-bounded by codebook residual | **FALSE_BEDROCK_SUSPECT** — joint `(s,c)` and multi-pass gains unmeasured |

## 3. 5-Lens Neighbor Excavation (`U-1..U-5`) & 3 Falsifiable Strikes

| Lens | Neighbor hypothesis | 3-arch evidence / open boundary |
|---|---|---|
| U-1 Metric | `G_X`-weighted ridge ≈ Fisher-weighted `JᵀFJ` ridge | W3 `ρ/η≈0.30–0.41` shows they differ; Fisher ridge untested |
| U-2 Basis | 64-col FWHT + 16 Gaussian centroids is optimal packing | 16 centroids fixed across all 3 runs; W8/Gemma mix untouched; codebook residual unmeasured |
| U-3 Dual/quotient | Scale and final norm are an exact readout quotient | Gemma 96.6% norm PPL vs LFM3 ≤1.2% norm KL; tied vs untied head explains the flip, not a bug |
| U-4 Dynamics | Single march suffices vs recurrent cavity | Dory 4× cavity `31.1%` > Gemma/LFM3 single march `15.3–23.0%`; multi-pass self-activation untested |
| U-5 Data boundary | 48 spaced windows (75% prose/25% code), 12-point pooled grid | `0` 8-gram/64-char overlap; Gemma GSM8K w0 `+0.002075` KL; LFM3 GSM8K `7/8` wins; universal per-window win unproven |

1. **Joint `(s_g, c∈ℝ¹⁶)` codebook deconvolution.** Alternate closed-form 16×16 centroid LS with existing scale ridge, re-valuing the in-kernel FP16 LUT. Kill gate: `<2×` additional held-out CV SSE reduction vs S, or `<+2.0 pp` absolute KL reduction on Wiki 2K and 16K, or any split KL regression `>1e-4`, or checkpoint byte delta `≠0`, or reload logit hash mismatch.
2. **Multi-pass block-coordinate causal propagation (`P=3`).** Replace teacher-output target `y_ℓ^T` with `W_ℓ x_ℓ^{(p)}` (BF16 teacher weights on current student activations) and recompute `G_X^{(p)}`, marching FP16-rounded scales each pass. Kill gate: pass-2/3 CV SSE not `≥5%` below pass-1, or `>+0/24` short-window KL regressions, or `<+1.0 pp` absolute KL gain on ≥2 splits vs S+R, or any byte/FLOP increase.
3. **Fisher-weighted ridge (direct W3 falsifier).** Replace `G_X` with `(1−β)G_X + β J_ℓᵀFJ_ℓ` in the 12-point Cholesky solve, `β` picked by the same 4-fold CV. Prediction: `R = ΔKL(N_scale)/|ΔKL(S)|` drops below `4.0` toward `≤3` while retaining `≥20%` KL reduction. Kill gate: `R` not `<4.0` on ≥3 splits, or `<15%` KL reduction on any split, or null wins `>0/24`, or any byte/FLOP increase.
