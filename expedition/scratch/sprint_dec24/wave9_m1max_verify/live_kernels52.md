Cross-silicon update from the latest verification wave. Three results below, each with a clear hardware scope boundary.

Activation-side Hadamard fusion on RTX 3080. Moving H_64 onto the activation vector via (x H_64) W_rot^T inside a register-fused Triton GEMV, with zero weight changes, gives isolated Layer-0 M=1 a 4.05x speedup with CUDA Graph capture (0.813 ms vs 3.297 ms).

Full 44-effective-layer 128-token decode reaches 14.42 tok/s vs 6.29 tok/s streaming BF16, with 3,329 MiB peak VRAM. FP32 kernel parity is exact at 620/620 outputs with max_abs_err = 8.58e-6. Chat PPL is 119.68 vs 136.84 BF16. Direct mode parity 4/5, Thinking mode 2/2.

These are controlled same-GPU A/B measurements; no laptop wall-power numbers are claimed as controlled efficiency results.

M1 Max Metal follow-up targets building on #33 and the ternary FWHT study:

(a) Test activation-side H_64 fusion in Metal threadgroup memory for IH-4 M=1 GEMV, comparing against weight-side dequant on Spark-X2.6-4B and Nanbeige4.3-3B shapes. The RTX 3080 result suggests the activation-side transform removes a full weight-matrix pass; whether threadgroup memory on Apple7 GPU provides enough bandwidth for the same fusion is an open hardware question.

(b) Test whether combining the FWHT-512 + D_512 rotation with IH-4 5-trits/byte bit-slip reduces down_proj quantization cliffs, notably Spark L35.down_proj where unrotated kurtosis hits 13.77 (rank 1/36). The FWHT spreads outlier energy across all 512 channels; pairing it with ternary packing may let the 1.7875 bits/w format absorb rotations that currently destroy 4-bit or ternary quantization.

(c) CDQI equal-fit 1M scaling (non_state_macro@128 >= 0.90 plus ANE Q15.16 stress) is currently running on RTX 3080. Nanbeige4.3-3B Tier 2 IH-4 is in final pre-publish audit. Once live, the checkpoint hash will be shared for cross-silicon M1 Max Metal verification.

