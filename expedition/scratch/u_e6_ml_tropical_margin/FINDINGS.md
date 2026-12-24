# U-E6-ML | Stage 2
**REAL_SAVED_DATA** — Compact summaries only. No paired raw logits or usable raw model slices located in the local project tree. No real-token ρ or LSE claim.
SiliGoedel receipt, NVFP4 naive / centered / uncentered flips 463 / 464 / 489 per 8192, ΔNLL 0.011787 / 0.021345 / 0.022471. Weight φ16 fell 2.153140 → 2.076409 with centering and Walsh.
Recomputed all 64 shifted Hessian conditions (median 17792.729701). SiliQuant Gemma3-12B mean activation crest over 96 sites fell 24.913695 → 4.092101 under H256. Input paths and hashes in certificate.
**EXACT_SYNTHETIC_BENCHMARK** — Exact cone theorem and integer check, float64 simulation. Pilot 600, held-out 601–624, 256 tokens/seed, d=V=64, t5 spikes, population Gram κ=10³–10⁶, mean diagonal 1.
Weight-only block16 RTN, centered Walsh/4 with BF16 mean restored (F), inverse-Cholesky feedback on H+0.15I (P), combined (FP). E2M1 uses E4M3 scales. Fixed scales, no fitting or model inference.
For winner i and any j≠i, perturbed gap ≥ Δ−2ε. Thus ρ>1 preserves i throughout the segment. Moving the top two by ∓Δ/2 reaches a tie, so ℓ∞ distance is Δ/2. Integer cube flips below/at/above threshold 702/51/0.
Across 743424 repeated arm-token comparisons including controls, **0/133036 (0.00%) flips for ρ>1**. Inside [0,.25], (.25,.5], (.5,1] flips were 177695/346326, 18470/134271, 1893/129791.
## Held-out heavy tails, native order, 6144 tokens per arm
Format | Mean ε RTN/F/P/FP | Flip counts RTN/F/P/FP | Exits F/P/FP ÷ RTN tube | Entries F/P/FP
---|---|---|---|---
INT4 | .501524/.248445/.285295/.118923 | 1455/784/913/426 | (1232/895/2765) ÷ 5763 | 1/14/1
FP4 | .319410/.371874/.182129/.170424 | 1103/1128/647/581 | (109/1166/1317) ÷ 5071 | 352/28/39
2-bit | 2.931802/1.322273/1.654428/.592420 | 4416/3194/3508/1871 | (2/7/237) ÷ 6144 | 0/0/0
INT4 exit rates 21.3778%, 15.5301%, 47.9785%. Combined vs RTN mean σ .043274 vs .167362, KL .000972 vs .016164, teacher-argmax CE drift .001716 vs .009551 nats. Full metrics in JSON.
Two joint permutations per seed preserved reference logits. Robust requires lower ε on ≥20/24 seeds and more exits than entries in each permutation.
P and FP passed vs RTN for all formats. F passed vs RTN for INT4 and 2-bit, vs centered Haar only for INT4. FP beat Haar+P for INT4 and 2-bit.
Neither shifted arm robustly beat its own unshifted feedback control. With Gram channels scrambled alone, P beat RTN on ε in 0/24 seeds for each format.
Heavy block peak/L2 .763209 → .471188 (peak/RMS 3.052835 → 1.884752, kurtosis 61.273). Gaussian falsifier .527907 → .538305 (+1.97%, kurtosis 3.013).
Post-plan 3840-wide synthetic activation check matched Gemma top energy fraction .246054 vs .246916, crest 26.149 vs 24.914. Block peak/L2 rose .528976 → .537313 despite kurtosis 358.19. Global kurtosis alone is insufficient.
For V>1 the shifted exponential sum lies in (1,V], hence 0 < collar ≤ T ln V. Unique ultrametric dominance gives equality with the maximum norm, collar 0. Ties can cancel.
Heavy reference T=.1/.5/1/2 mean collars .027113/.763537/2.456826/6.385466, maxima .189331/1.674480/3.715672/7.854173 below .415888/2.079442/4.158883/8.317766. Minimum 1.708336e−28.
Plan SHA-256 3f35d9237c83b5a23e725f3de5746066d5819652d1dc1367a0f743956886a944
Verifier SHA-256 1e902da3e15dd342e1d6f6a66aab71a731661e5b15bb0eff050beb7d391c8800
Certificate SHA-256 9f39506a2f171e67e8fb51e70dca57c26747234691d9260bd8087a4fa2821893
