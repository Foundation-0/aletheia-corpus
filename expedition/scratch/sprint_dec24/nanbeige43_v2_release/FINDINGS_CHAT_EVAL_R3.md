# Nanbeige4.3-3B Tier 2 IH-4 · R3 · RTX 3080 Laptop GPU
**HOLD** — The staged activation-side GEMV exceeded the BF16 error limit. The release remains unchanged.
The gate used all 154 real IH-4 projections and the INT8 head, M = 1–4, seed 20261226, standard normal inputs cast to each dtype.
The 64 basis vectors matched `finish_rotation` exactly. Bias, masked tails, zero scales, both rotation flags and M = 5 fallback passed FP32 checks.

| Dtype | Max absolute error | Minimum cosine | Failures vs full F.linear | Failures including tiled head |
|---|---:|---:|---:|---:|
| FP32 | 0.00000858306884765625 | 0.9999999999999232 | 0/620 | 0/620 |
| BF16 | 0.125 | 0.9999931517733912 | 567/620 | 569/620 |

BF16 M = 1 alone failed 130/155 including the tiled head, with maximum error 0.0625. Limits were <0.02 BF16, <0.0001 FP32 and cosine >0.99999.
At layer 21 o_proj, M = 4, token index 2, row 2279, the dense result was −26.625 and fused was −26.5.
FP64 dots using BF16 vs FP32 decoded weights were −26.564555 and −26.551107. They straddle the BF16 midpoint −26.5625.
Moving H64 changes where weights round. The INT8 head also showed sensitivity to reduction order.

| Isolated layer 0, seven independent M = 1 projections | ms/run | NVML W | J/run | Peak board MiB |
|---|---:|---:|---:|---:|
| Dense decode + F.linear | 3.297080 | 57.541 | 0.189716 | 741.1875 |
| Fused | 0.830814 | 79.887 | 0.066371 | 641.1875 |
| Fused CUDA graph | 0.813312 | 79.847 | 0.064940 | 643.1875 |

The isolated measurements exclude the rest of the model. Laptop power was uncontrolled. Graph replay matched eager fused outputs.
The gate stopped R3 generation for both arms. Direct P1–P5 (384) and thinking P1–P2 (512) are unscored. P3 completion remains unknown.
R3 tok/s, J/tok, full-model VRAM, chat PPL, Top-1, KL, nonfinite counts, EOS and repeat rates are unmeasured.
Historical BF16 and IH-4 R2 direct runs including prefill reached 6.463177 and 6.041883 tok/s, 8.150519 and 13.135978 J/tok, and 7349.25 and 3287.25 MiB.
Their decode-only rates were 6.468943 and 6.063825 tok/s. R1 chat PPL was 136.842598 and 119.681708 respectively.
R2 direct P1–P5 were PASS/PASS/PASS/PASS/FAIL for BF16 and PASS/PASS/FAIL/PASS/FAIL for IH-4. Both passed thinking P1 and P2.
All three R4 modes passed packed CPU checks and the independent 239-token BF16 replay. Zero bare assertions.
`POST_EXIT_VRAM_MIB=2` · `WEIGHTS=0` added or changed across 988 expedition paths, sizes and mtimes.
IH-4 SHA-256 before and after matched `a1dcaa194296acf7e15a30cc1287ba21ede2c13d6ff33fa7eb51ab14f120217f`.
Replay with `bash run_gemv_r3.sh`. A failed numerical gate returns nonzero. [Parity cases and isolated NVML traces](metrics/nanbeige43_v2_chat_eval_r3_receipt.json)
