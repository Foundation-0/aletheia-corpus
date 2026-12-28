# SiliForge v1 CPU receipt
Synthetic CPU run. No GPU execution, PyTorch imports or model downloads.
10 seeds × 6 lengths (64, 128, 256, 512, 1024, 2048) × 32 queries per setting.
Naive flips per 1,920. Every guarded setting had zero flips and zero graph errors.
`base=0 A=48 B=0 AB=48 C=0 AC=982 BC=0 ABC=982`
`D=65 AD=74 BD=65 ABD=74 CD=199 ACD=998 BCD=199 ABCD=998`

All settings combined had 4,732/30,720 naive flips (15.404%) and 0/30,720 guarded flips.
ABCD had 998/1,920 naive flips (51.979%) and 0 guarded. Graph accuracy was 1,920/1,920.

ABCD certified 1,282 early and 51 at full depth. It retried 587. Five paired numerical clashes.
Paired model 32214880/10791161 = 2.985303×. Product floor 1.529596×.
Cold replay 1.829813×. No device timings or checkpoint scores.

## Device GiB at 4,096 / 16,384 / 65,536 tokens

| Layout | RTX 3080 ≤ 7.2 GiB | M1 Max ≤ 52.0 GiB |
|---|---|---|
| Dory-8B | 4.671 / 5.445 / 7.196 | 4.671 / 5.445 / 8.545 |
| Qwen4-35B-A3B | 7.193 / 7.199 / 7.178 | 17.778 / 18.033 / 19.054 |
| Gemma-4 | 3.106 / 3.301 / 4.080 | 3.106 / 3.301 / 4.080 |
| Nemotron-3.5-8B | 4.565 / 4.663 / 5.055 | 4.565 / 4.663 / 5.055 |
| Inkling-2-Mini | 4.247 / 4.394 / 4.980 | 4.247 / 4.394 / 4.980 |
| Glimmer-1.5 | 4.192 / 4.580 / 6.133 | 4.192 / 4.580 / 6.133 |
| Mistral-5-Nano | 2.156 / 2.496 / 3.855 | 2.156 / 2.496 / 3.855 |

All 42 plans fit. See results/footprints.csv for bytes. Qwen4 keeps 62/60/49 hot experts per layer on RTX. Qwen4 at 65,536 needs 11,108,879,360 host bytes including staging.

## Verification
25 tests passed. C++17 -O3 and ASan/UBSan matched NumPy on 61,440 records each.
Lean 4.37.1, Init only. All 32 theorems have zero axioms. lake build --wfail and leanchecker --fresh -v SiliForge passed.

Strict apros --dupes --strict passed all three public files with 0 failures and 0 warnings.
sha256sum -c SHA256SUMS passed 47/47. Manifest SHA-256 `a56c9a38e5629a0f9922a425344bd20b57b58698ff26d35c82f5a471d897bc2e`.
Sorted checksum lines for 14 forge manifests hash to `d6b949a42233f4a74d2324c23deb3159abfe6f0dbc2e6f589f73a6f8746c5d3a`.
