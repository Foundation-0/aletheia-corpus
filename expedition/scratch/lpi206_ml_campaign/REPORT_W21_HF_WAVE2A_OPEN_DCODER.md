# Wave 2A | LPI-236 | open-dcoder-0.5B | HOLD
**KG-ODC-1 PASS · KG-ODC-2 PASS · KG-ODC-3 FAIL.** No release staged or uploaded. Expedition WEIGHTS=0 added.
[Apache-2.0 upstream](https://huggingface.co/fredzzp/open-dcoder-0.5B/tree/d0d86d5b99960c05258bb1f8265dd91564dbac67), 5,209 downloads at fetch. BF16 file 1,260,367,448 B, SHA-256 `59c1a005f4b672bdd3bbdab6258b283dff3b87bab5cc4bbc0d479e8388f77b6e`. Qwen2 bidirectional, 24 blocks, d=896, SwiGLU=4864, 14 Q / 2 KV heads × 64, RoPE θ=10⁶, vocab=151936. Tied head and embedding are identical copies on disk. 630,167,424 stored vs 494,032,768 unique parameters.
Generation uses 151643 (also EOS/pad), tokenizer `<M>` is 151665. Predict site i from max(i−1,0). Pinned attention omits the registry module argument. FP32 matched pinned blocks adapted to raw PyTorch SDPA with repeated KV heads at KL 0 on 15 positions.
## Paper 2 tomography
Two calibration functions (unique words, run count), 129 sites, 32 masks each. E = top 49/4864 down-input channels’ energy %, R = max/median RMS, mnat = FP32 KL after only that block uses Base-Q4.

|Layer|E %|R|mnat|Layer|E %|R|mnat|
|---:|---:|---:|---:|---:|---:|---:|---:|
|0|84.7128|170.3593|1.123587|12|12.0260|9.1855|0.216214|
|1|24.1852|19.5043|0.112641|13|11.2734|6.5032|0.432812|
|2|22.8331|15.9221|0.063700|14|15.0525|15.4306|0.309115|
|3|27.2967|25.1682|0.072711|15|17.9745|12.2263|0.521999|
|4|41.4456|46.2245|0.397666|16|19.6497|20.4412|0.529790|
|5|25.0725|15.2023|0.135963|17|24.5862|23.7383|0.338591|
|6|24.2603|15.2915|0.161152|18|18.1206|13.8204|0.556833|
|7|26.0379|15.9948|0.115414|19|18.3164|12.0578|1.352206|
|8|17.3367|16.3449|0.099267|20|23.7936|17.9011|0.838628|
|9|17.8190|11.9900|0.120898|21|29.0182|26.2723|0.573456|
|10|12.4531|8.9263|0.156656|22|28.3904|29.2770|0.649603|
|11|14.4665|12.9518|0.212056|23|66.6304|126.0092|2.556871|

K=11 is the maximum under 420,000,000 B. VB by KL [23, 19, 0, 20, 22, 21, 18, 16, 15, 13, 4]. Random non-VB seed 236 [12, 7, 9, 14, 2, 8, 11, 10, 6, 3, 5].
## Matched quantization
G32 symmetric Base/Rand (±7), G128 INT8 tied table and protected blocks, FP16 scales, BF16 norms/biases. PC uses G32 signed INT4 (−8..7) and inverse-Cholesky GPTQ ridge .15. H128 rotates weights and calibration inputs before GPTQ on all 91 INT4 matrices. Mean full-vocabulary KL(FP32 || Q) in nats across four paired held-out functions (insertion sort, partition, longest word, matrix sum), nearest whole mask counts. Same positions per arm. Equalized header whitespace.

|Arm|Payload B|File B|File ratio|20%|50%|80%|
|---|---:|---:|---:|---:|---:|---:|
|Base-Q4|339682304|339732528|3.70988×|0.003903943|0.129233661|0.044848198|
|RandProt-Q4|413996544|414046648|3.04402×|0.003968914|0.122668153|0.032105609|
|PCWSC-VB|413996544|414046648|3.04402×|0.000247780|0.001170676|0.006192241|
|H128-PCWSC-VB|413996544|414046648|3.04402×|0.000572951|0.003396426|0.011606685|

**KG-ODC-1 PASS.** PCWSC-VB minimizes the three-rate mean KL. Compression uses the pinned BF16 file. Rand/PC at 50%, 80% = 104.7841×, 5.1848×. Max KL 0.006192241. PACT passes 3/10 vs FP32 3/10. Ratio vs unique BF16 payload only 2.38665×. PC beats H128 on 11/12 paired cells. Partition contributes 95.43% of Rand KL at 50%. Excluding it as a sensitivity check gives 14.851× Rand/PC there. The comparison changes both layer selection and GPTQ, so it cannot isolate VB.
## Executable pass@1
65 slots avoid a zero first quota at Stock-64. Official T=.7, top-k 500, entropy flag selects margin first, position T=.6, ε=.001, floor quota. Both pinned loops matched all steps on seeded synthetic logits at 32/64. No final fill.
[PACT v1](https://arxiv.org/pdf/2611.04152v1) draws at T, cuts by untempered log product, gap 8 relaxed then recut, singleton fallback. Two separate dev tasks both passed in every cell. Total NFEs for T=.2/.5 at τ=.4,.5,.6 were 59/61, 66/76, 73/78. Locked τ=.4, T=.2 before evaluation.
A1 uses PACT per-step counts and temperature with uniform random sites. A2 latches p≥.60 and margin≥.45 twice with same token or .90/.80 instantly, floor 2. Draw seed 23600+i, random sites 236000+i. FP32 activations, expanded Q, 8 CPU threads. Times total sampling only, host load varied.
Task IDs 0..9 in order are prime, Fibonacci, vowels, binary search, flatten, palindrome, gcd, running sum, first unique index, rotate right. Isolated bwrap tests on first body up to first nonblank unindented line. D2 averages nonpad token bigram diversity. Raw pad denominator 650.

|Weights / sampler|Pass /10|Passed IDs|NFE total|Wall s|vs Stock64|D2|Pad count (%)|
|---|---:|---|---:|---:|---:|---:|---:|
|FP32 Stock-64|1|8|640|259.6119|1.0000×|0.842678|17 (2.61538%)|
|FP32 Stock-32|2|4,6|320|132.0863|1.9655×|0.837097|20 (3.07692%)|
|FP32 A1-Random|2|4,7|284|113.4196|2.2890×|0.788889|10 (1.53846%)|
|FP32 A2-DSSC|3|1,4,6|217|60.2162|4.3113×|0.798413|10 (1.53846%)|
|FP32 PACT|3|1,5,6|284|111.1039|2.3367×|0.836508|10 (1.53846%)|
|PCWSC-VB PACT|3|5,6,8|276|105.7641|2.4546×|0.841270|10 (1.53846%)|
|Base-Q4 PACT|3|1,6,7|296|127.5950|2.0347×|0.784127|10 (1.53846%)|
|RandProt-Q4 PACT|1|6|305|117.3169|2.2129×|0.815873|10 (1.53846%)|

**KG-ODC-2 PASS.** FP32 PACT speed 2.33666× (≥1.8), pass deltas vs Stock/A1 +2/+1 (≥0/>0), D2 ratio 0.99268 (≥.90), pad 10/650 (<25%). Singleton fallbacks 22/284. PC and FP PACT share two successes. PC loses Fibonacci (syntax error), gains first unique index. DSSC ties PACT pass count in less time. PACT clears random by one task, so the small panel gives limited evidence of a general gain.
## Packed C++20 AVX-512
i9-11900H, 4 physical cores, 86 input sites, 64 predictions, 1 warmup then median of 5. Fresh ru_maxrss includes loading and tiling. Direct W4/W8 with FP32 FMA, in-place 7-stage FWHT/√128 on H128 INT4 inputs.

|Mode|Median ms|Peak KiB|KL expanded to packed|Top-1 agreement|max logit error|
|---|---:|---:|---:|---:|---:|
|Native FP32|380.0230|3768676|n/a|n/a|n/a|
|Native BF16|810.8722|1979464|n/a|n/a|n/a|
|Expanded PC|382.3493|4010252|n/a|n/a|n/a|
|Packed PC|322.5474|1408436|2.73290354e-11|64/64|0.00013256073|
|Expanded H128|358.0792|3618424|n/a|n/a|n/a|
|Packed H128|344.7636|1408336|2.82143901e-11|64/64|9.05990601e-05|

**KG-ODC-3 FAIL.** Packed PC 1.17819× FP32 (<1.25), 2.51396× BF16 (≥2.5), RSS saved 62.6278% (≥60%). Both meet KL ≤1e-7 and 100% top-1. Logits differ at the bit level.
## SOP-25 expectation inversion
SOP-27 P1 reversed under empirical Gram GPTQ. This tests the specified PC-WSC variant, without a separate Fisher fit. H128/PC KL = 2.3123×, 2.9013×, 1.8744×. For activation rows X, orthogonal H preserves WXᵀ, while G32 quantization need not commute with H. With Δ=Q(WH)−WH, exact squared output error is tr(Δ HᵀXᵀX H Δᵀ). Test per-block rotation choice by this calibrated error at fixed bytes on a fresh split.
Packed weights reduce reads, while FMA count still scales with padded rows. Required packed time ≤min(FP/1.25,BF/2.5)=304.0184 ms. Observed excess 18.5290 ms. Next isolate unpack/FMA and 16-row tile padding (86→96, +11.63% block rows) with identical logits.
R4 PASS under `-I -B`, `-I -O -B`, `-I -B -W error`. Regraded all 92 traces, checked quotas, bytes, gates, stock, GPTQ, FWHT and packed replays. AST bare asserts 0 across 17 Python files including pinned sources.
Scratch `~/hf-releases/diffusion/open-dcoder-0.5b-exp/`. Grade SHA-256 `fb525227ecde4f372708f13ec0ca8c061bb4610be8b9583ef5b34670ede76fce`, probe SHA-256 `813d6b602b84da3438f2612ab04558ed159efb185913588c6d97f49b57e3f491`.
