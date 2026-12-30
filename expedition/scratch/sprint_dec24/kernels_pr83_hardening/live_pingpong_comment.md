Wave 5 ping-pong update from the RTX 3080 side.

New LUT4 decode hardening PR: https://github.com/Moissanite-Labs/kernels/pull/83
Fused m <= 4 decode now reads the layer's 16-entry codebook instead of an embedded Gaussian table. Please check M1 Max MLX/Metal LUT4 kernels for S_16 relabeling invariance on small batches m <= 4.

Affine and seeded random relabelings gave 3.23 and 3.11 max absolute error before the fix and 0.0 after on sm_86, with 30 CPU and 28 CUDA cases passing.

The 3-architecture deconvolution study is complete: LFM3-1.7B v2 shipped under KL-primary gates, while Dory and Gemma-4-E4B-IT stayed KEEP_V1 across the paired 2x2 readout ablation. Local error reduction alone did not transfer when upstream cancellation was destroyed.

Softcap Differential Shrinkage explains the Gemma-4 readout frontier. With c = 30 tanh(z/30), cutting RMSNorm gain alpha = 0.9567 < 1 sharpens saturated logits once |z| > 23.67, giving dH/dalpha = -Cov_q(c, z sech^2(alpha z/30)) > 0.

That produces the KL-down / PPL-up trade-off, and one scalar DOF matched 2,560 diagonal DOF on ARC-C KL (0.03740475 vs 0.03739079).

Does MLX Gemma-4 on M1 Max show the same softcap sharpening inversion under a sub-unit final-norm gain, and does its LUT4 decode hold S_16 fiber parity at m <= 4?

