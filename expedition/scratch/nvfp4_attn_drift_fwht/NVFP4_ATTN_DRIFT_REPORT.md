# Quantized attention under fixed routes

**Result.** A shared orthogonal basis preserves exact scores. Quantization in that basis can recover an erased signal or increase KL. Both synthetic families show the latter for H64. No model weights, production traces, kernel configuration or BF16 reference run enter this experiment. The reported NVFP4 layers 0–39 and MXFP8 layers 40–47 motivate the investigation. The cause and size of that rollout discrepancy remain open.

## Log partition and paths

Write δ for the score change, F(t) = log Σᵢ pᵢ exp(tδᵢ) and pₜᵢ = pᵢ exp(tδᵢ−F(t)). Dividing the two softmax formulas gives Δ log pᵢ = δᵢ−F(1). Thus EₚΔ log p = −KL(p‖p₁) = μ−F(1), with μ = Eₚδ. Strict convexity of exp gives F(1)>μ for any nonconstant δ on the support, including mean-zero perturbations. A constant shift cancels exactly. Individual sampled log changes can have either sign.

Differentiating the finite sums gives F′ = Eₜδ, F″ = Varₜδ and F‴ = Eₜ[(δ−Eₜδ)³]. For δ in [a,b], variance is at most the mean squared distance from the midpoint, hence at most R²/4 with R=b−a. Integrating F″ against 1−t on [0,1] gives 0 ≤ KL ≤ R²/8. Since |F‴| ≤ R³, Taylor gives |KL−Varₚδ/2| ≤ R³/6 ≤ 4‖δ‖∞³/3.

For the rational witnesses the verifier centers δ and encloses exp(u) for u≥0 using S₂₄(u) through S₂₄(u)+u²⁵/(25! (1−u/26)), u<26, by the ratio of successive omitted terms. Reciprocal endpoints handle negatives. Ordered interval comparisons against exp(mid) bisect the log on [0,R]. The certificate stores rational KL intervals of width below 10⁻¹⁶. These finite checks supplement the universal proof.

For a shared history and ρ = π′(path)/π(path), multiplication of conditionals gives log ρ = Σₜ Δ log π(aₜ|sₜ). Its expectation under π is minus the sum of history-averaged conditional KLs. For independent uniform binary choices tilted by (1,2), the one-step ratios are 2/3 and 4/3. Always choosing the first yields (2/3)⁶⁴. Eρ² = (10/9)⁶⁴, so the large-sample ESS fraction is (9/10)⁶⁴. Reversing the sampling law changes the KL direction.

Fixing expert indices leaves (e_q·k + q·e_k + e_q·e_k)/√d in every perturbed score. For example, pair the erased d=16 key below with a zero key. Scores (15/4,0) become (0,0), even with identical downstream identity experts. For L layers, replace one layer at a time and telescope the **final logits**. Each term includes downstream propagation. If term ℓ has range Rₜℓ across actions, the path bound is |log ρ| ≤ ΣₜΣℓ Rₜℓ since F(1) lies between the minimum and maximum change. Layer attention KLs cannot simply be added to get a token-policy KL.

## Quantization and crest

The [cuDNN recipes](https://docs.nvidia.com/cudnn/latest/operations/BlockScaling/batch_invariant_mx_quantize) motivate these explicit scale choices. The verifier implements the finite formats and exact-rational nearest-even decisions, saturating at the endpoints. NV uses contiguous 16s, global dequantizer g = RN32(row peak/2688), block scale s = g RN_E4M3(M/(6g)), and E2M1 magnitudes 0, ½, 1, 1½, 2, 3, 4, 6. MX uses contiguous 32s and s = 2^ceil(log₂(M/448)) with exponent clamped to [−127,127]. E4M3 positive magnitude codes 0…7 decode as i/512 and 8…126 as (8+i mod 8)·2^(floor(i/8)−10). Both return s RN(x/s), zero for zero scale. Signed zeros coincide. NV requires finite positive representable rounded g for nonzero rows. Intermediate operations use exact quotients. GPU FP32 reciprocal sequences, stochastic rounding, input casts and alternative scale policies can differ at boundaries. Bit parity here covers the declared format model and Python runs only.

For nonzero block peak M and C² = BM²/Σx², 1 ≤ C² ≤ B. Half the largest element gap is h=1 (NV) or 16 (MX), with maximum code c=6 or 448. Thus every error is bounded by U=max(hs,M−cs), including clipping. Summing squares gives relative squared error ≤ (U/M)² C². With normal in-range NV scale rounding, relative scale error ≤1/16, so U/M ≤17/96. With unclamped MX, U/M ≤1/14. For exceptional scales nearest rounding including zero always bounds error by M. This upper bound predicts neither a positive lower bound nor monotone improvement.

For q=(A,1,…), k=(0,1,…), the true dot is d−1. At d=16 and A≥32 in the sweep, s/4>1 so the ones round to zero. Absolute error saturates at 15. At d=64 three other blocks retain signal. A distinct linear witness is q=A e₁ and k=(1,32,0,…), d=16. The first key element vanishes, giving exact error A. MX preserves the original sweep's ones.

## Walsh duality

Sylvester doubling sends H to [[H,H],[H,−H]]. Block multiplication doubles the Gram diagonal and cancels off-diagonal blocks, starting at [1]. Hence HHᵀ=dI, and U=H/√d preserves every dot. At d=32 use (qH)·(kH)/32 to avoid irrational coordinates. At 16 and 64 the normalized map is rational. For a single spike crest falls from √d to 1. A Walsh row reverses this and its relative NV error stays unchanged at d=16 because both patterns use only zeros and equal magnitudes. A nearby row (fifteen ones and a two) increases relative squared error from 3.47×10⁻¹⁶ to 0.0085663.

**The proposed crest product is false.** Take xᵢ=(−1)^(Σⱼ i₂ⱼ i₂ⱼ₊₁) using bits of i. Each bit pair contributes (1,1,1,−1) whose Walsh transform is twice itself. Tensoring gives xU=x at 16 and 64. Both crests equal 1. The valid support inequality |supp x| |supp xU| ≥ d follows from ‖xU‖∞ ≤ ‖x‖₁/√d ≤ √(|supp x|/d) ‖x‖₂ and norm preservation.

Both UD and DU preserve dots for a shared sign diagonal D. For row inputs UD only changes output signs, commuting with these symmetric quantizers. DU randomizes the input. For a fixed Walsh row, exact concentration persists only for one of 2d signed rows among 2^d patterns. More generally each normalized output divided by input RMS is a Rademacher sum with squared coefficients summing to 1. The bound cosh u ≤ exp(u²/2) follows termwise from (2n)! ≥ 2ⁿ n!. Applying Markov to the exponential with parameter t and union bounding both tails gives Pr(C≥t) ≤ 2d exp(−t²/2). This controls crest, with no guarantee for KL.

## Exact sweep

Cells give q crest / quantized dot / absolute relative dot error, rounded for display. The JSON stores squared crest, dot and relative error as rationals in column order, omitting duplicate or absent transforms. At 32 the format is MX, otherwise NV.

d | A | Raw | H16 | H64
---|---|---|---|---
16 | 4 | 2.8737 / 15 / 3.7253e-08 | 3.4125 / 14.10156 / 0.059896 | —
16 | 8 | 3.6003 / 10 / 0.33333 | 2.5877 / 12.57813 / 0.16146 | —
16 | 16 | 3.8877 / 20 / 0.33333 | 1.8831 / 10.89844 / 0.27344 | —
16 | 32 | 3.971 / 0 / 1 | 1.4581 / 7.34375 / 0.51042 | —
16 | 64 | 3.9927 / 0 / 1 | 1.2321 / 12.34375 / 0.17708 | —
32 | 4 | 3.3005 / 31 / 0 | — | —
32 | 8 | 4.643 / 31 / 0 | — | —
32 | 16 | 5.3426 / 31 / 0 | — | —
32 | 32 | 5.5731 / 31 / 0 | — | —
32 | 64 | 5.6356 / 31 / 0 | — | —
64 | 4 | 3.6003 / 63 / 3.7253e-08 | 4.2753 / 62.82441 / 0.0027872 | 7.5381 / 63.74487 / 0.011823
64 | 8 | 5.6791 / 58 / 0.079365 | 4.0818 / 61.74405 / 0.019936 | 6.3002 / 64.74243 / 0.027658
64 | 16 | 7.1666 / 68 / 0.079365 | 3.4713 / 57.29464 / 0.090561 | 4.4232 / 66.30908 / 0.052525
64 | 32 | 7.7647 / 48 / 0.2381 | 2.8511 / 57.63095 / 0.085223 | 2.8814 / 70.97168 / 0.12653
64 | 64 | 7.9392 / 48 / 0.2381 | 2.45 / 58.77976 / 0.066988 | 1.9693 / 78.13476 / 0.24023

## Synthetic attention and path results

Each family uses eight independent causal heads with 64 positions and width 64. Q,K,V entries use Gaussian divided by the norm of three independent Gaussians (Student t₃/√3), or Gaussian plus a random ±12 spike per vector. Round to multiples of 1/256. Seeds are 202609 for data, 91 for transforms, 811 for sign tests and 171 for actions. All modes share draws. Only Q,K are quantized. V RMSE measures the change in attention output with V held fixed. Scores use integer accumulation with rational scales through division by √64. Statistical readout, random variates and displayed decimals use floating point.

NV and MX are raw. H16 and H64 apply normalized rotations before NV. Pre and post apply shared signs before or after H64. Perm is a shared random permutation, necessarily orthogonal. Diag scales channels by 2 or ½ in both inputs and deliberately changes the exact operator. Signs before rotation removed perfect concentration in 256/256 trials at each width. Post matched H64 on every metric.

C averages whole-vector Q,K crest. Rel is Σ|error|/Σ|dot| and med is the upper median of individual relative errors excluding zero reference dots. KL averages causal attention rows in nats. Max is the largest absolute log-probability change. For a transparent T-step proxy policy, average the eight score vectors at each position **before** softmax, then sample a key index from the reference. Histories are fixed. E log ρ is the negative sum of proxy KLs. Abs averages |log ρ| over 256 paired paths. ESS = (Σρ)²/Σρ² uses maximum-shifted weights. These are synthetic actions, with no vocabulary projection or GRPO clipping.

### t3

Mode | C | Rel | med | KL | Max | V RMSE | E log ρ | Abs | ESS
---|---|---|---|---|---|---|---|---|---
NV | 3.9745 | 0.12716 | 0.13017 | 0.0077973 | 3.3611 | 0.038107 | -0.063838 | 0.26747 | 230.9
H16 | 2.6156 | 0.13667 | 0.13664 | 0.0086534 | 2.8281 | 0.038496 | -0.079152 | 0.30881 | 218.62
H64 | 2.5087 | 0.13866 | 0.13789 | 0.0084199 | 4.1009 | 0.037474 | -0.082032 | 0.32601 | 220.69
MX | 3.9745 | 0.034947 | 0.035185 | 0.00069049 | 0.85307 | 0.011406 | -0.0058649 | 0.08935 | 252.85
pre | 2.4881 | 0.13904 | 0.13532 | 0.0084896 | 5.709 | 0.036744 | -0.097195 | 0.33615 | 215.01
post | 2.5087 | 0.13866 | 0.13789 | 0.0084199 | 4.1009 | 0.037474 | -0.082032 | 0.32601 | 220.69
perm | 3.9745 | 0.12843 | 0.12942 | 0.0094605 | 2.8834 | 0.044052 | -0.069634 | 0.28848 | 224.66
diag | 4.3714 | 2.1047 | 2.2321 | 1.5448 | 103.44 | 0.46593 | -18.522 | 18.876 | 1.0114

### spike

Mode | C | Rel | med | KL | Max | V RMSE | E log ρ | Abs | ESS
---|---|---|---|---|---|---|---|---|---
NV | 6.6539 | 0.14792 | 0.15105 | 0.046275 | 2.8552 | 0.22227 | -0.59399 | 1.0415 | 86.303
H16 | 2.6514 | 0.15983 | 0.15946 | 0.051161 | 3.6856 | 0.22586 | -0.74193 | 1.13 | 84.17
H64 | 2.1351 | 0.17095 | 0.18546 | 0.05098 | 2.7007 | 0.23063 | -0.64346 | 1.035 | 54.198
MX | 6.6539 | 0.0334 | 0.032567 | 0.0030607 | 2.2912 | 0.061898 | -0.054699 | 0.25784 | 228.92
pre | 2.1434 | 0.16798 | 0.18221 | 0.049989 | 2.6355 | 0.2212 | -0.63738 | 1.067 | 74.325
post | 2.1351 | 0.17095 | 0.18546 | 0.05098 | 2.7007 | 0.23063 | -0.64346 | 1.035 | 54.198
perm | 6.6539 | 0.14722 | 0.15352 | 0.044742 | 2.2444 | 0.21484 | -0.57431 | 0.93202 | 120.31
diag | 5.5199 | 2.2037 | 2.3383 | 3.6661 | 124.64 | 1.2469 | -145.71 | 145.86 | 1

Both transforms lower mean crest and increase mean KL in both families. Spike H64 slightly lowers sampled absolute drift while worsening expected log drift and ESS. A single seed cannot establish population rankings. The receipt uses spike NV versus H64, KL ratio raw/rotated, and d=16 A=32 absolute relative dot error for erasure. PASS means verifier success including counterexamples.

## Reproduction and Pure Init Lean 4 candidates

Run `python3 -I -B verify_nvfp4_attn_drift.py`, then repeat with `-I -O -B` and `-I -B -W error`. Each run writes the JSON beside the script and emits identical bytes to stdout on the tested Python 3.14.8 environment. No cross-platform libm parity is assumed.

For Lean 4 with only Init, use Int lists and positive Nat denominators. Prove the butterfly identity (a+b)(c+d)+(a−b)(c−d)=2(ac+bd) by distributivity and induction on stages. Check the four-entry flat eigenvector, finite midpoint tie cases and the erasure witness by integer evaluation. Cross-multiply to prove the finite squared-error sum bound and trajectory product recurrence. Rational interval certificates can use integer comparisons. The analytic exp/log lemmas require additional foundations. These are proposals, with no Lean build claimed.
