# Four-pass evaluation on 8 GiB, compute capability 8.6
The validation ranking with scale search gave the lowest control KL of the four adaptive candidates. It keeps 29 of 231 mixer projections in eight bits. Against v3, full test perplexity changed by -0.175260, KL by -0.00976070 nats per token and top prediction agreement by +1.13223 percentage points.

Selection used the first 32 WikiText-2 raw test windows. The full 590 cover 301,616 targets. BF16 bytes count tensor payload. Dashes mark unmeasured cases.

| Arm | Bytes | 32 PPL | KL | Top 1 % | 590 PPL | KL | Top 1 % |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| BF16 | 8232405632 | 14.122039 | 0.00000000 | 100.00000 | 15.591947 | 0.00000000 | 100.00000 |
| v3 | 2947072704 | 14.651476 | 0.05524937 | 89.13574 | 16.095822 | 0.05541897 | 88.31892 |
| Adaptive | 2833826496 | 14.732219 | 0.06715684 | 87.41455 | - | - | - |
| Six down | 2947072704 | 14.726674 | 0.05728224 | 88.54980 | - | - | - |
| Ranked | 2949579424 | 14.484544 | 0.05475893 | 88.47656 | - | - | - |
| Ranked + scale search | 2949579424 | 14.453300 | 0.04634506 | 89.59961 | 15.920562 | 0.04565827 | 89.45116 |

Three interleaved runs used eight warmup steps and 128 cached tokens. BF16 streamed 2,970 MiB per step. The historical BF16 setup exceeded the board limit.

| Path | tok/s | Board W | J/tok | tok/J | Wh/run | Allocator MiB | Board MiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| BF16 | 3.173896 | 43.271791 | 13.728036 | 0.072844 | 0.488108 | 4247.72 | 4845.19 |
| v3 | 13.549508 | 75.465301 | 5.569597 | 0.179546 | 0.198030 | 2945.93 | 3545.19 |
| v4 eager | 14.643398 | 76.576612 | 5.229429 | 0.191225 | 0.185935 | 2876.38 | 3539.19 |
| v4 graph | 19.470919 | 76.329491 | 3.920179 | 0.255090 | 0.139384 | 2868.20 | 3479.19 |
| Adaptive loops | Ineligible | - | - | - | - | - | - |

Uncontrolled laptop thermals. The 100 Hz board readings exclude CPU and RAM. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

| Loop | Mean step L2 | Mean ratio | Agreed / 512 | Top 1 % | Mean KL |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 452.35442 | - | 0 | 0.0000 | 7.9354129 |
| 2 | 71.12071 | 0.15934 | 8 | 1.5625 | 7.5409754 |
| 3 | 129.27973 | 2.99887 | 27 | 5.2734 | 6.3461787 |
| 4 | 378.00253 | 3.82641 | 512 | 100.0000 | 0.0000000 |

Gate calibration used 512 validation positions. The 512 test positions overlap the quality control windows. Each cell gives held-out flips out of 512, KL from four loops, mean loops and recurrent work saved in percent. The column caps apply to validation.

| Rule | 0 flips allowed | 2 allowed | 10 allowed |
| --- | ---: | ---: | ---: |
| Strict envelope | 0 / 0 / 4.00000 / 0.0000 | - | - |
| ClockGate | 0 / 0 / 4.00000 / 0.0000 | 0 / 0 / 4.00000 / 0.0000 | 0 / 0 / 4.00000 / 0.0000 |
| Margin | 1 / 0.00834665 / 3.99609 / 0.0977 | 2 / 0.0185759 / 3.99414 / 0.1465 | 7 / 0.0717418 / 3.97461 / 0.6348 |
| Entropy | 0 / 0 / 4.00000 / 0.0000 | 0 / 0 / 4.00000 / 0.0000 | 2 / 0.023707 / 3.99219 / 0.1953 |
| Residual | 0 / 0 / 4.00000 / 0.0000 | 1 / 0.0123284 / 3.99609 / 0.0977 | 4 / 0.0496943 / 3.98438 / 0.3906 |

No gate saved 10% at five or fewer flips. Even with hindsight, the first matching exit saves 1.7578% at zero flips.

| Guarded stage | Allocator / board MiB | Live B / exit MiB | Guarded stage | Allocator / board MiB | Live B / exit MiB |
|---|---:|---:|---|---:|---:|
| evaluate bf16 | 4278.78 / 4863.19 | 0 / 2 | evaluate recurrent protected | 4087.29 / 4673.19 | 0 / 2 |
| aborted fit | 11.52 / 525.19 | 0 / 2 | evaluate v3 | 4086.99 / 4683.19 | 0 / 2 |
| quantize pure adaptive | 440.15 / 1027.19 | 0 / 2 | quantize ranked multistart | 440.14 / 1027.19 | 0 / 2 |
| quantize protected 6down | 433.12 / 1013.19 | 0 / 2 | evaluate ranked multistart | 4087.29 / 4673.19 | 0 / 2 |
| parity shapes | 2704.24 / 3217.19 | 0 / 2 | parity extended | 2814.24 / 3315.19 | 0 / 2 |
| packing check ordered | 440.53 / 1025.19 | 0 / 2 | evaluate v4 | 4089.46 / 4683.19 | 0 / 2 |
| aborted rank | 3860.93 / 4391.19 | 0 / 2 | clockgate split | 3611.77 / 4287.19 | 0 / 2 |
| rank validation | 3860.93 / 4391.19 | 0 / 2 | decode interleaved | 4247.72 / 4845.19 | 0 / 2 |
| quantize recurrent protected | 433.12 / 1015.19 | 0 / 2 | components profile | 4240.68 / 4835.19 | 0 / 2 |
| evaluate pure adaptive | 3977.00 / 4555.19 | 0 / 2 | reload check anchor | 3319.10 / 3931.19 | 0 / 2 |
| evaluate protected 6down | 4084.93 / 4655.19 | 0 / 2 | reload check cold | 3319.10 / 3931.19 | 0 / 2 |

Cold reload matched the logits and losses for 2,048 targets bit for bit, all 128 greedy IDs and the chat response. Graph replay differed from eager on 0 of 128 greedy IDs.
Weight SHA-256 `58042494b1ed744d2aa2bf0e50cb095127e6d30e18afe3cb06068e13ecdfccee`. The 94,581-byte configuration holds the centroids. A 32-byte digest in the weights binds the tables to this checkpoint.

Local release checksum list SHA-256 `8514f12e10698e5ccd00c72b8d61ce694ce0188b48e612ac9d0c779290f8bf97`.
Source package checksum list SHA-256 `8c70a28d76cea1e9a73b9a0a0c87ce32e276d177f0664277de0ef5e12775d7b0`.
