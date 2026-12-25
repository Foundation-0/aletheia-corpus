# Nanbeige4.3-3B fused W4A16 on RTX 3080

- Status **PASS**.
- Target `Nanbeige/Nanbeige4.3-3B@1839e48bbb22c1991b1b7ff53122a26d981fc82d` on the local RTX 3080 Laptop GPU.
- **6/6 gates passed**. Decode rose from 1.92 to **27.57 tok/s** (14.36×). Prefill went from 410.27 to 1152.71 tok/s.
- NVML board peak fell from 5.552 to **5.333 GiB**. PyTorch peak was 4.812 GiB allocated and 4.836 GiB reserved.
- Passkey `729184`, exact answer True, EOS True. 8,160 prompt tokens + 32 decode steps filled 44 KV slots to 8,192 positions.
- Steady decode replayed the 32-step suffix 4 times over the prefilled prefix. NVML measured 79.67 W, 2.8898 J/token and 0.3460 tokens/J.
- Prefill + passkey decode used 80.91 W, 20.2083 J/generated token, 0.0495 generated tokens/J and 0.18524 Wh via NVML cumulative energy counter over 33 generated tokens.
- Pass-2 drift relative to pass 1 was 6.593060 (baseline 6.594191). Q1.15 drift was 6.593162 nearest-even and 6.614345 truncated. `R_stick` found 58 and 0 nonzero fixed points, respectively.
- Teardown returned to 0 B allocated, 0 B reserved and 0.00 MiB above the NVML baseline. Host peak RSS was 9.850 GiB. Cloud spend was $0.
- Resident tensors total 5,141,892,608 B. Packed projections 1,574,436,864 B, group scales 49,201,152 B, FP16 KV 1,476,395,008 B, input embeddings (FP16 CUDA) 1,020,788,736 B, vocabulary head (FP16) 1,020,788,736 B and other model tensors 282,112 B.
- W4A16 head trial peaked at 4.597 GiB NVML, decoded at 29.65 tok/s and returned `729184` with EOS True. Its head payload saved 757,616,640 B. The default retains FP16 head precision.
- Moving the FP16 input embedding table to the host would free 1,020,788,736 B of GPU tensor storage. The benchmark keeps lookups on CUDA.
- GPU parity passed 35 shape/row cases. Maximum FP16 absolute error 0.00195312 at activation stddev 0.25, FP32 accumulator relative L2 1.65e-05, M=1 bandwidth 158.5–316.9 GB/s and M=1 eager speedup 6.6–54.6×. At unit activation stddev, maximum absolute error was 0.0078125. FP16 output spacing exceeded 0.005 at the largest differing magnitudes.
- CUDA projections fuse in-register dequantization in GEMV and tensor-core GEMM. Flash SDPA reads the eight KV heads directly. Decode RMSNorm uses a fused kernel.
- Gates `torch_peak_le_5_5_gib`=True, `nvml_peak_le_5_5_gib`=True, `host_rss_lt_12_gib`=True, `torch_teardown_zero`=True, `nvml_teardown_lt_50_mib`=True, `passkey_and_coherence`=True.
- [Full verdict](NANBEIGE43_RTX3080_VERDICT.json)
