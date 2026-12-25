# Nanbeige4.3-3B fused W4A16 on RTX 3080

- Status **PASS**.
- Target `Nanbeige/Nanbeige4.3-3B@1839e48bbb22c1991b1b7ff53122a26d981fc82d` on the local RTX 3080 Laptop GPU.
- **6/6 gates passed**. Decode **27.57 tok/s** vs 1.92 (14.36×). Prefill 1152.71 tok/s.
- Peak NVML **5.333 GiB** vs 5.552 GiB.
- 8K passkey `729184`, exact answer True, EOS True. 44 logical KV slots.
- Steady decode (128 tokens) measured 79.67 W, 2.8898 J/token and 0.3460 tokens/J.
- Prefill + passkey decode measured 80.91 W, 20.2083 J/generated token, 0.0495 generated tokens/J and 0.18524 Wh.
- FP16 embedding and FP16 head. Pass drift 6.593060. Q1.15 `R_stick` nonzero hits 58 nearest-even / 0 truncated.
- Teardown 0 B allocated, 0 B reserved and 0.00 MiB NVML above baseline. Cloud spend $0.
- [Detailed receipt](wave2_prep/NANBEIGE43_RTX3080_RECEIPT.md) · [Verdict and kernel measurements](wave2_prep/NANBEIGE43_RTX3080_VERDICT.json)
