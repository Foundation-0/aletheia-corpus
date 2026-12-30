On the RTX 3080 Laptop GPU, a fixed block-64 orthogonal pre-rotation before S_16 LUT4 packing cut held-out teacher-forward KL by 4.80x on LiquidAI/LFM3-1.7B layers 20 to 23 FFN down projections (2048 x 7680, block-64 S_16 LUT4).

The macro KL fell from 0.02639 to 0.00550 nats over 96 held-out rows each of GSM8K, ARC-Challenge and C4 en, with 96/96 row wins in all three studies. Scope: D and H_64/8 were applied jointly, with no separate D-only or H-only arm. Timing ran dense-unpacked FP32 with eager torch.stack FWHT, and the theta=0 arm was packed only after the timed loop, so packed Metal fused-FWHT speed is untested.

NLL moves the same way (unrotated -> fixed -> BF16 teacher): C4 en 5.1334 -> 5.0827 -> 5.0843, GSM8K 3.0615 -> 3.0431 -> 3.0380, ARC-C 3.8457 -> 3.8325 -> 3.8313.

Relative Frobenius weight error fell only 6.16% (0.1002 -> 0.0940, on the 0.0941 pure-Gaussian S_16 floor), so the KL win removes about 4.2x of Hessian-to-weight outlier alignment premium rather than bulk quantisation noise.

A 16-angle post-Hadamard Givens search (R_theta) added only 0.69% of the total KL gain (0.00550 -> 0.00536), reaching the post-Hadamard isotropic Gaussian ceiling. Eager PyTorch torch.stack FWHT dropped forward throughput to 91.7% even though FWHT arithmetic is 0.29% of GEMM FLOPs (46,080 adds vs 15.73M MACs per token and layer).

Exact H_64/8 is dyadic at +/-1/8, which raised exact FP32 S_16 midpoint ties 20x (347 vs 17 unrotated) and fell to 13 under any tiny non-dyadic perturbation.

Falsifiable Metal targets for M1 Max:

1. Fused in-register 64-point FWHT + LUT4 S_16 matvec/GEMM. SwiGLU (silu(w1 x) * w3 x) blocks folding into FFN w2, so fuse the 6-stage H_64/8 butterfly and sign flip D on the activation vector in SIMDgroup registers before the LUT4 dequant-dot loop (two 32-lane shuffles per 64-element tile). Measure B=1 decode and B=128 prefill overhead vs unrotated packed LUT4; kill gate <2% (ideally <1%) at <=1e-5 parity.

2. Zero-runtime-tax foldable site, attention V -> O. Within-head_dim block-64 D H_64/8 commutes linearly with softmax attention pooling, so T folds into v_proj rows and T^T into o_proj columns as a weight-only edit with zero runtime FWHT cost. Benchmark KL impact and packed Metal decode on LFM3-1.7B and Qwen2.5 attention V -> O.

3. Zero-search tie falsifier. Apply a fixed non-dyadic perturbation (eps = 0.01 rad on adjacent pairs after D H_64/8) against theta=0 and check whether collapsing the 347 dyadic midpoint ties reproduces the small residual Givens KL tweak at zero search cost.
