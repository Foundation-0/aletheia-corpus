# Wave 3B · E8 on SmolLM2-135M at equal bytes

11 December 2026 · Local CPU-only study · [Workspace]([REDACTED_SECRET:unix_home_path]/Projects/astra-w3b-e8-real-llm) · Commit `a2d01ee5030357a381941025d8f1a0ae82cefb8d`

## Law-4 verdict

**Relative win against these scalar baselines. Severe absolute quality loss.** At a fixed ridge of 0.15, E15-weight-ws has the lowest primary quantized PPL at **679.414113**, or **17.93× FP32**. The cost cap alone yields 3972.727674 at 15 bits and 12854.116283 at 12 bits. All three beat Wishart-Schur INT2 and their exact-size scalar mixtures on PPL. The two E15 fits differ by 708,960 bytes. The stronger fit spends a much larger escape budget. This result cannot certify usable language quality at two bits.

E12 is fastest end to end at 1T. At 8T every E8 variant trails both INT2 WS and Q2_K. For each E8 format the linear subtotal grows at 8T even as the full step gets faster. Repeated parallel dispatch and a large shared head make the scope of each comparison important. At 1T the fastest full-loop median is E12-cost-ws at 18.172 tok/s. E15-weight reaches 12.312 tok/s, 0.807× INT2 WS and 0.943× Q2_K. At 8T the fastest full-loop median is INT2 WS at 40.240 tok/s. E15-weight reaches 18.942 tok/s, 0.471× INT2 WS and 0.573× Q2_K. The one-minute system load averages bracketing timing were 21.31 and 18.04 on 16 logical CPUs. Thread contention and sequential benchmark order limit how confidently one can rank close medians. The native E15-weight path scores 701.52940 PPL with dynamic INT8 activations, versus 679.41411 with FP32 activations. The complete native timing and quality results below use identical packed checkpoints.

## Checkpoint and held-out design

- [HuggingFaceTB/SmolLM2-135M](https://huggingface.co/HuggingFaceTB/SmolLM2-135M/tree/93efa2f097d58c2a74874c7e644dbc9b0cee75a2) · Apache-2.0 · revision `93efa2f097d58c2a74874c7e644dbc9b0cee75a2`. The single downloaded safetensors file is 269,060,552 bytes. It uses BF16, the publisher's 16-bit format for this checkpoint. All weights expand losslessly to FP32 for reference inference. Checkpoint SHA-256 `80521b40281d6ce74e35c9282c22539e75aa0ac8578892b2a59955ef78d55da1`.
- Config SHA-256 `1d556eab73b69c7f11f64c557a2f9c6f440bd4c6b89bb2584a6b498c92603843` and tokenizer SHA-256 `9ca9acddb6525a194ec8ac7a87f24fbba7232a9a15ffa1af0c1224fcd888e47c`. The architecture has 30 layers, width 576, nine query and three KV heads of width 64, non-interleaved RoPE with θ = 100,000, SwiGLU width 1,536, RMS ε = 1e−5, no key bias and 49,152 tied vocabulary entries.
- [WikiText-2 raw v1](https://huggingface.co/datasets/Salesforce/wikitext/tree/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1) revision `b08601e04326c79dfdd32d625aee71d232d685c3`. Join each file's text rows with two newlines and tokenize without special tokens. For j = 0…31, take 128 tokens at floor(j × stream length / 32). The code advances by 128 if a 16-token span repeats. See [all start offsets and file hashes]([REDACTED_SECRET:unix_home_path]/Projects/astra-w3b-e8-real-llm/results/splits.json). Calibration uses validation only. Evaluation uses test only.
- Calibration has 4,096 tokens in 32 × 128. Token SHA-256 `3ad26b10d6cbc5fd34818a16a10a3be0c6c076e013fb9fc5e7378ead0d06f8ac`. Parquet SHA-256 `204929b7ff9d6184953f867dedb860e40aa69c078fc1e54b3baaa8fb28511c4c`.
- Held-out evaluation has 4,096 tokens in 32 × 128. Token SHA-256 `1d570a1d9282cf0dcdd8729222353ccca7db3cd50389da054d6b780f0870fc97`. Parquet SHA-256 `5f1bea067869d04849c0f975a2b29c4ff47d867f484f5010ea5e861eab246d91`. Token digests are contiguous little-endian uint32 IDs. No shared full sequence or sliding 16-token window. Short phrases and individual tokens can recur. Pretraining overlap is unknown.
- Each context resets attention and positions. PPL = exp(mean negative log probability), using all 49,152 logits for the 127 within-window next-token targets, or 4,064 total. No cross-boundary targets or test-time tuning. Very high PPL is possible when a model assigns confidently low probabilities to true tokens. The sample is an excerpt benchmark, so its FP32 PPL is specific to this context policy.

## Primary measurements

All 210 projections are quantized in each low-bit model. The table uses **weight-only inference with FP32 activations** and each model's own upstream states. Packed payloads are decoded by matrix. FP32 matrix products and stabilized softmax with FP64 denominator sums give the scores. Teacher activations are used only for fitting and the separate local OOD error measurement. The primary a = 0.15 remains fixed regardless of the diagnostic sweeps below.

| Method | Linear B | Total B | Linear bpw | NLL (nats) | PPL | ΔPPL vs FP32 | OOD MSE |
| --- | --- | --- | --- | --- | --- | --- | --- |
| FP32 | 424673280 | 538060032 | 32.000000000 | 3.6348672605 | 37.896822158 | +0.000000000 | 0 |
| INT2 RTN | 27164160 | 140550912 | 2.046875000 | 19.7793744521 | 389110705.882642329 | +389110667.985820174 | 29.2246468 |
| INT2 WS | 27164160 | 140550912 | 2.046875000 | 19.6099914651 | 328481627.238036633 | +328481589.341214478 | 29.075549 |
| 5-trit RTN | 21980160 | 135366912 | 1.656250000 | 15.3890077921 | 4823487.596630498 | +4823449.699808340 | 27.6662421 |
| 5-trit WS | 21980160 | 135366912 | 1.656250000 | 15.4773605693 | 5269049.634712776 | +5269011.737890618 | 27.5113955 |
| E12-cost-ws | 20545440 | 133932192 | 1.548140914 | 9.4614193724 | 12854.116283291 | +12816.219461132 | 0.463018556 |
| E15-cost-ws | 25525920 | 138912672 | 1.923430266 | 8.2872082094 | 3972.727674452 | +3934.830852293 | 0.360248504 |
| E15-weight-ws | 26234880 | 139621632 | 1.976851852 | 6.5212308285 | 679.414113170 | +641.517291012 | 0.307902227 |
| Q2_K | 43545600 | 156932352 | 3.281250000 | 9.1106059565 | 9050.777607799 | +9012.880785641 | 1.79861645 |
| Mix12 | 20545440 | 133932192 | 1.548140914 | 17.1223159989 | 27297781.657234598 | +27297743.760412440 | 29.1164867 |
| Mix15 | 25525920 | 138912672 | 1.923430266 | 16.4645740039 | 14140788.829067597 | +14140750.932245439 | 29.168021 |
| Mix15w | 26234880 | 139621632 | 1.976851852 | 17.1691173500 | 28605722.693724949 | +28605684.796902791 | 28.5837545 |

Linear bpw counts 106,168,320 projection weights. Total bytes add exactly 113,386,752 shared FP32 bytes for the tied table once and 61 norm vectors. The expanded FP32 model and the downloaded BF16 container therefore have different sizes. The logical weight stream excludes tokenizer, model description, executable, regenerated 250,888-byte dictionary, allocator metadata, KV cache and temporary activations. It includes every code, row scale, COO record, digit padding and Q2_K block pad. [Inventory]([REDACTED_SECRET:unix_home_path]/Projects/astra-w3b-e8-real-llm/results/inventory.json) gives full-precision rates and stream hashes.

### Strict matching

Fixed 5-trit, INT2, E12 and E15 packing have intrinsically different rates. The original comparisons above show their actual bytes. Three additional controls **use the exact same number of bytes** as their E8 partners. They use no dummy bytes and receive the same WS calibration. They measure the outcome against specific scalar schedules. They do not bound all possible scalar codecs.

- Mix12 switches 818 of the 4,608 width-576 rows and 102 of the 576 width-1,536 rows per layer from ternary to binary ±1. The binary scale is the tick-rounded mean absolute row weight. Savings are 818 × 44 + 102 × 116 = 47,824 bytes per layer.
- Mix15 and Mix15w switch ternary to INT2 at 3,149/395 and 3,784/472 rows respectively. The increments are 28 and 76 bytes per short and long row. Fixed evenly spaced schedules depend only on row index and width. Each layer has the same schedule.
- The INT2 and trit RTN/WS pairs also match exactly. The E8-vs-scalar differences include finite geometry, discrete search and escapes. INT2 receives block-local Schur feedback. A full-width GPTQ factorization, groupwise scalar scales, rotation, quantization-aware training and optimized heterogeneous allocation are outside this comparison.

| A | B | A − B linear B | PPL ratio A/B | Δ nats | Windows won by A | OOD MSE reduction |
| --- | --- | --- | --- | --- | --- | --- |
| E12-cost-ws | Mix12 | 0 | 0.000470885013 | -7.660897 | 32/32 | +98.4098% |
| E15-cost-ws | Mix15 | 0 | 0.000280941023 | -8.177366 | 32/32 | +98.7649% |
| E15-weight-ws | Mix15w | 0 | 2.37509858e-05 | -10.647887 | 32/32 | +98.9228% |
| E12-cost-ws | 5-trit WS | -1434720 | 0.00243955119 | -6.015941 | 31/32 | +98.3170% |
| E12-cost-ws | INT2 WS | -6618720 | 3.91319186e-05 | -10.148572 | 32/32 | +98.4075% |
| E15-cost-ws | INT2 WS | -1638240 | 1.20942158e-05 | -11.322783 | 32/32 | +98.7610% |
| E15-weight-ws | INT2 WS | -929280 | 2.06834738e-06 | -13.088761 | 32/32 | +98.9410% |
| E15-weight-ws | E15-cost-ws | 708960 | 0.171019554 | -1.765977 | 31/32 | +14.5306% |
| INT2 WS | INT2 RTN | 0 | 0.844185529 | -0.169383 | 15/32 | +0.5102% |
| 5-trit WS | 5-trit RTN | 0 | 1.09237342 | +0.088353 | 17/32 | +0.5597% |

Differences use A minus B. Positive OOD reductions favor A. Window counts compare per-sequence mean NLL. These descriptive counts share a corpus and do not establish a population guarantee. INT2 WS helps PPL relative to RTN. Trit WS **worsens** it. Both original scalar RTN codecs are extremely weak on this model.

## Calibration and projection error

Capture the unquantized model's FP32 inputs separately on both splits. For a matrix input X, form the full H = XᵀX / 4,096. Q/K/V and gate/up share respective inputs. The fitter only opens the calibration files. It uses consecutive 16-column principal blocks of H + aI, with **absolute** ridge and no trace normalization. Full Gram SHA-256 digests including the appended means, in sorted file order, are `5f1de4903ba8f7d9d7744a942db829c4b91d7b7f27f8f2ff8a72c62c0ea070fb` (calibration) and `85ec0e816f1d113212c57634a50fb88b87050e3da1ac36563db27f8763c5f2fb` (test).

Wave 1 at `47b272b63d87559e109b234ce73f3ffd499193dd` supplies the original finite books, row encoder, exact finite nearest-point function and bit packing. Multiplying weights by 32 before its Q8 encoder gives 1/8,192 ticks in model units. It fits one FP32 row scale on the original 15-point mean-absolute grid, doubled for trits. The original checkpoint supplies the FP32 reference for every loss. Initial grid rounding contributes 0.01256299574 summed squared weight error. INT2 uses ±1 and ±3. Five trits use −1, 0 and 1. E12 and E15 contain 3,985 and 31,361 doubled-coordinate vectors.

The real-Gram C11 extension uses binary64 Cholesky feedback on the second eight lanes, solves only on free lanes and accepts the recomputed proposal only if local quadratic loss falls. E8 then tests all 240 roots per half against the finite book. Scalars get a full conditional lane sweep over all legal values. The E8 shifted target uses 1/16 tick resolution. Every fit checked monotonicity for its local objective. The full held-out objective is unconstrained. Base scales and escape positions stay fixed across ridges.

For each projection, rank absolute tick residuals globally with lower indices first. Store uint32 position and FP32 absolute value in scaled units. E12-cost has 2,100 overrides, E15-cost has 2,580, and E15-weight has 91,200. Cost count is floor(0.00086 × base bytes / 8) **per matrix**. Weight count is floor(0.00086 × weights). E15-weight spends 2.8606% of base bytes on COO. The masked solve treats override error as zero. Counts of escaped positions with any residual against original BF16 after tick rounding are 0, 0 and 126 respectively. Measured MSE uses the stored values.

With error E = W − Q, F-MSE is summed squared error divided by weight count. Output MSE is Σ tr(E H Eᵀ) divided by summed output widths, using the **full undamped** Gram of each split. This equals mean per-output squared projection error on fixed FP32 inputs up to floating-point rounding. Relative columns divide the error sum by the corresponding FP32 signal sum. The raw [5,460 projection records]([REDACTED_SECRET:unix_home_path]/Projects/astra-w3b-e8-real-llm/results/layers.csv) cover every layer/method pair including the two E8 initial encodings without feedback or escapes. OOD here means unseen WikiText examples from the same dataset.

| Method | F-MSE | F / signal | Cal output MSE | OOD output MSE | OOD / signal |
| --- | --- | --- | --- | --- | --- |
| FP32 | 0 | 0.0000% | 0 | 0 | 0.0000% |
| INT2 RTN | 0.004769381015 | 12.9188% | 30.0596592 | 29.2246468 | 76.9222% |
| INT2 WS | 0.004895019478 | 13.2592% | 29.89396957 | 29.07554901 | 76.5298% |
| 5-trit RTN | 0.007440817109 | 20.1550% | 28.42646995 | 27.66624205 | 72.8203% |
| 5-trit WS | 0.00755166544 | 20.4552% | 28.2502845 | 27.51139551 | 72.4128% |
| E12-cost-ws | 0.006743597401 | 18.2664% | 0.4456320597 | 0.4630185563 | 1.2187% |
| E15-cost-ws | 0.004189352777 | 11.3477% | 0.3463060182 | 0.3602485044 | 0.9482% |
| E15-weight-ws | 0.004070908579 | 11.0269% | 0.2972849133 | 0.3079022274 | 0.8104% |
| Q2_K | 0.002897263573 | 7.8478% | 1.834583691 | 1.798616452 | 4.7341% |
| Mix12 | 0.008736984076 | 23.6659% | 29.88847144 | 29.11648666 | 76.6375% |
| Mix15 | 0.005740836058 | 15.5502% | 29.97960439 | 29.16802102 | 76.7732% |
| Mix15w | 0.005370249943 | 14.5464% | 29.3861117 | 28.58375449 | 75.2353% |
| e12base | 0.00660642747 | 17.8949% | 16.10541188 | 15.65897315 | 41.2160% |
| e15base | 0.0041107519 | 11.1348% | 16.49732356 | 16.03417567 | 42.2036% |

### Held-out output error as a fraction of signal

| Projection | INT2 RTN | INT2 WS | 5-trit RTN | 5-trit WS | E12-cost-ws | E15-cost-ws | E15-weight-ws | Q2_K |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| q | 18.5296% | 16.3689% | 24.3374% | 22.2543% | 4.9649% | 4.2127% | 3.4394% | 5.4309% |
| k | 18.6567% | 16.9299% | 24.2159% | 22.5889% | 4.0243% | 3.5408% | 2.6116% | 4.3695% |
| v | 41.0764% | 33.2968% | 26.6601% | 25.6206% | 17.8697% | 12.1563% | 11.7615% | 20.4987% |
| o | 7.8847% | 6.2498% | 11.5863% | 9.4189% | 6.7947% | 4.4312% | 3.9300% | 3.4253% |
| gate | 16.8126% | 15.2834% | 23.1603% | 21.5939% | 7.9396% | 5.6119% | 4.7132% | 5.0144% |
| up | 15.1320% | 13.6756% | 20.6682% | 19.3004% | 12.9073% | 8.2829% | 7.8962% | 8.7120% |
| down | 79.7514% | 79.4246% | 75.2565% | 74.9155% | 0.9464% | 0.7610% | 0.6465% | 4.7144% |

| Method | OOD wins vs INT2 WS | Worst layer index | Worst projection | Error / signal |
| --- | --- | --- | --- | --- |
| E12-cost-ws | 140/210 | 0 | up | 24.9475% |
| E15-cost-ws | 210/210 | 0 | v | 17.6826% |
| E15-weight-ws | 210/210 | 0 | up | 15.8387% |
| 5-trit WS | 30/210 | 28 | down | 91.5191% |
| Q2_K | 210/210 | 13 | v | 47.9698% |

Two matrices dominate the scalar result. In down_proj at layers 11 and 28 (zero-based), input channels 1,229 and 678 respectively account for 87.2657% and 94.1775% of the corresponding held-out Gram traces. INT2 WS has squared weight error / signal of 85.42% and 102.83% in those two columns. E15-cost has 0.195% and 0.306%, with one COO entry in each. These diagnostics were computed after evaluation. No row or layer was removed from the primary fit or PPL.

| Method | Share of OOD error at 11 and 28 down | OOD MSE excluding those two | Median projection error / signal |
| --- | --- | --- | --- |
| INT2 WS | 96.8572% | 0.920599166 | 14.5261% |
| 5-trit WS | 95.3344% | 1.293155018 | 20.7039% |
| Q2_K | 79.4088% | 0.373120346 | 6.5710% |
| E12-cost-ws | 21.2361% | 0.367413209 | 11.4084% |
| E15-cost-ws | 25.1624% | 0.271613393 | 7.1078% |
| E15-weight-ws | 27.3527% | 0.225351992 | 6.7750% |

Both E15 methods win all 210 local comparisons against INT2 WS. E12 loses 70, including 42.40% more output error in layer 26 o_proj. E12's aggregate OOD MSE beats Q2_K, yet Q2_K has lower weight-only PPL. Local teacher errors cannot account for the full propagation of quantization error.

### What survives without sparse overrides

For an additional control, e12zero and e15zero rerun the same Schur and 240-root fit at 0.15 with zero escapes. They use the same initial codes, grids and Gram blocks as the cost variants. Their rates are correspondingly lower. The [420 additional measurements]([REDACTED_SECRET:unix_home_path]/Projects/astra-w3b-e8-real-llm/results/layers_zero.csv) use the same held-out teacher. The experiment measures the joint effect of reserving exact positions and refitting around them.

| Fit | Linear B | Total B | bpw | PPL | Δ vs FP32 | OOD MSE |
| --- | --- | --- | --- | --- | --- | --- |
| e12zero | 20528640 | 133915392 | 1.546875000 | 11675.184067415 | +11637.287245257 | 13.530368739 |
| e12c | 20545440 | 133932192 | 1.548140914 | 12854.116283291 | +12816.219461132 | 0.463018556 |
| e15zero | 25505280 | 138892032 | 1.921875000 | 2785.624363456 | +2747.727541298 | 14.400683568 |
| e15c | 25525920 | 138912672 | 1.923430266 | 3972.727674452 | +3934.830852293 | 0.360248504 |
| e15w | 26234880 | 139621632 | 1.976851852 | 679.414113170 | +641.517291012 | 0.307902227 |

Removing COO raises E15 OOD MSE from 0.360249 to 14.400684 and **lowers PPL** from 3972.728 to 2785.624. E12 has the same direction on this slice. The E12 cost model wins 22 individual contexts but loses enough on the remainder to raise aggregate PPL. Its paired interval crosses 1. Both zero-escape variants still have lower PPL than WS INT2 and five-trit. The much larger E15-weight budget beats E15-cost on 31/32 contexts. These results show why a large improvement in local activation-weighted distortion cannot serve as a PPL certificate.

### Sensitivity across the 32 contexts

Paired bootstrap of the complete sequence NLL differences, 20,000 draws with NumPy seed 20261211. The table exponentiates the mean difference and the 2.5th and 97.5th percentiles. The intervals describe sensitivity to the sampled contexts under exchangeability. They exclude training variation and do not adjust for multiple comparisons.

| A | B | PPL ratio A/B | Paired 95% interval | Windows won by A |
| --- | --- | --- | --- | --- |
| E12-cost-ws | Mix12 | 0.000470885 | 0.00014881–0.001435 | 32 |
| E15-cost-ws | Mix15 | 0.000280941 | 0.00019559–0.00040268 | 32 |
| E15-weight-ws | Mix15w | 2.375099e-05 | 1.1574e-05–4.6653e-05 | 32 |
| E12-cost-ws | e12zero | 1.100978 | 0.61918–2.0388 | 22 |
| E15-cost-ws | e15zero | 1.426153 | 1.0165–1.9043 | 9 |
| E15-weight-ws | E15-cost-ws | 0.1710196 | 0.13321–0.21845 | 31 |
| 5-trit WS | 5-trit RTN | 1.092373 | 0.66652–1.8214 | 17 |
| INT2 WS | INT2 RTN | 0.8441855 | 0.2862–2.5069 | 15 |
| e15c_01 | E15-cost-ws | 0.5839552 | 0.51344–0.66354 | 30 |
| e15c_01 | e15c_50 | 0.5050625 | 0.39785–0.60248 | 31 |
| E15-weight-ws | FP32 | 17.928 | 14.56–23.13 | 0 |

## Ridge and centering

Suffixes _01 and _50 mean a = 0.01 and 0.5. Unsuffixed WS fits use 0.15. The three cent rows fit E15-cost with the calibration mean subtracted. Centered diagnostics on both splits subtract that same mean. Forward passes use the original bias-free architecture without a new inference offset. All other rows fit uncentered Grams. The PPL sub-study covers all six E15-cost fits. Dashes denote diagnostic-only fits.

| Fit | F-MSE | Cal MSE | OOD MSE | Centered cal | Centered OOD | PPL |
| --- | --- | --- | --- | --- | --- | --- |
| int2ws_01 | 0.0053014096 | 29.873537 | 29.061831 | 29.259546 | 28.46119 | — |
| INT2 WS | 0.0048950195 | 29.89397 | 29.075549 | 29.26164 | 28.457446 | 328481627.23803663 |
| int2ws_50 | 0.004824025 | 29.907882 | 29.085718 | 29.261739 | 28.454233 | — |
| tritws_01 | 0.0079712612 | 28.226307 | 27.493231 | 27.510032 | 26.784998 | — |
| 5-trit WS | 0.0075516654 | 28.250284 | 27.511396 | 27.515694 | 26.784757 | 5269049.63471278 |
| tritws_50 | 0.0074856985 | 28.265409 | 27.522236 | 27.516016 | 26.781388 | — |
| e12c_01 | 0.0071740634 | 0.43437566 | 0.45780101 | 0.39197014 | 0.41661242 | — |
| E12-cost-ws | 0.0067435974 | 0.44563206 | 0.46301856 | 0.39690342 | 0.41597419 | 12854.11628329 |
| e12c_50 | 0.0066558034 | 0.46146041 | 0.47493658 | 0.40457142 | 0.41988775 | — |
| e15c_01 | 0.0044720392 | 0.33976647 | 0.35664297 | 0.28901273 | 0.30402441 | 2319.89503943 |
| E15-cost-ws | 0.0041893528 | 0.34630602 | 0.3602485 | 0.29097543 | 0.30276813 | 3972.72767445 |
| e15c_50 | 0.0041330635 | 0.3552886 | 0.36664057 | 0.29530432 | 0.30433184 | 4593.28335352 |
| e15w_01 | 0.0043466916 | 0.29227183 | 0.30579784 | 0.26393163 | 0.27826867 | — |
| E15-weight-ws | 0.0040709086 | 0.29728491 | 0.30790223 | 0.26553112 | 0.27681181 | 679.41411317 |
| e15w_50 | 0.0040161223 | 0.30528173 | 0.31303527 | 0.2697866 | 0.27826196 | — |
| e15c_cent01 | 0.0043540444 | 0.37519786 | 0.39035157 | 0.27558452 | 0.28936387 | 10872.54621108 |
| e15c_cent15 | 0.0041565298 | 0.38254705 | 0.39519015 | 0.28086297 | 0.29155437 | 16620.82129535 |
| e15c_cent50 | 0.0041178364 | 0.39360099 | 0.40407224 | 0.28709445 | 0.29526865 | 45933.42431546 |

There is no blanket evidence that larger ridge prevents OOD overfitting here. For E15-cost, increasing a from 0.01 to 0.5 reduces F-MSE from 0.00447204 to 0.00413306. The OOD-minus-calibration gap shrinks from 0.01688 to 0.01135, but OOD MSE itself rises from 0.35664 to 0.36664, and PPL nearly doubles. The smaller ridge wins on calibration MSE at 210/210 projections and on OOD MSE at 205/210. The remaining five show a local reversal. Centered fits also favor 0.01 over 0.5 in aggregate centered OOD error. Removing the mean during fitting increases uncentered held-out loss for all three ridges. The small ridge wins on this sample, which is too limited to select a universal ridge.

## Native CPU decode and parity

Wave 2 at `1a1d3e191c1b69f6b83ff1bd76c6044d4152302d` supplies unmodified `gemv.c`, `simd.h` and `baselines.c`. The C11 driver explicitly requests E8_VNNI, validates actual matrix IDs, scales, padding and COO, and compares both generated dictionaries. INT2 and Q2_K use the Wave 2 local VNNI baselines. Q2_K uses 84 bytes per 256 weights, padding 576 to 768, with local per-16 scale/minimum fitting, two least-squares refinements and rounded FP16 global steps. These timings apply to the local kernels. No llama.cpp throughput is inferred.

The native path dynamically rounds each projection's input to signed INT8 ticks with step max|x| / 127. Weight scale units cancel the kernel Q5 factor for E8 and INT2, while Q2_K explicitly rescales. The independent NumPy reference unpacks weights and computes FP64 dots. It follows the same rounding order for RMS, RoPE, attention, SwiGLU, residuals and the tied FP32 output projection. Parity covers the two real prefix tokens [1116, 446] and the first greedy continuation per format at both thread counts. Each configuration checks 466,560 raw dot outputs, 147,456 logits and three argmax IDs, including sign bits of zeros. **4,665,600 binary64 dots and 1,474,560 binary32 logits, zero bit mismatches, maximum 0 ULP** including 1T and 8T comparisons. All timed logits and generated IDs also match the 1T replay. This is scoped to the tested inputs and arithmetic. The FP32 reference and the native A8 computation use different arithmetic.

Times below give **ms/token / tokens per second**. Linear is the sum over the 210 projections including activation conversion, dispatch, workers and COO. Full is batch-one autoregressive inference with embedding lookup, KV cache, attention, RMS, residuals, activation functions, tied 49,152-way head and greedy selection, measured entirely inside C. No Python token loop, sampling or detokenization is timed. Native A8 PPL uses all 4,064 teacher-forced targets through the same C driver, running independent sequences concurrently and using FP64 log-sum-exp. The linear reciprocal is a subtotal rate. The full columns are observed end-to-end speed.

| Method | 1T linear | 8T linear | 1T full | 8T full | A8 PPL | A8 Δ vs FP32 |
| --- | --- | --- | --- | --- | --- | --- |
| INT2 WS | 17.737785 / 56.37682 | 13.575506 / 73.66208 | 65.550503 / 15.25541 | 24.850941 / 40.23993 | 331934169.134079993 | +331934131.237257838 |
| Q2_K | 30.096811 / 33.22611 | 19.601517 / 51.01646 | 76.585207 / 13.05735 | 30.258662 / 33.04839 | 9397.334333873 | +9359.437511715 |
| E12-cost-ws | 13.369053 / 74.79961 | 23.231395 / 43.04520 | 55.030677 / 18.17168 | 37.104943 / 26.95059 | 22125.274262882 | +22087.377440724 |
| E15-cost-ws | 16.492669 / 60.63300 | 40.241849 / 24.84975 | 63.446402 / 15.76133 | 54.391458 / 18.38524 | 4621.587553883 | +4583.690731725 |
| E15-weight-ws | 25.214070 / 39.66040 | 39.101060 / 25.57475 | 81.220221 / 12.31220 | 52.792807 / 18.94197 | 701.529401091 | +663.632578932 |

Intel Core i9-11900H, eight physical cores, SMT enabled, GCC 16.2.1, OpenMP with CPU sibling pairs `{0,8},{1,9},{2,10},{3,11},{4,12},{5,13},{6,14},{7,15}`, spin count 5000. CLOCK_MONOTONIC_RAW. Each trial warms on the two-token prompt, then measures 12 greedy steps. Median of 5 trials after a discarded warmup, no cache flush. Durations below span all measured trials. A shared host can penalize thread barriers and perturb comparisons. This workload includes 210 relatively small matrices, and its full time includes a 113,246,208-byte tied head. Wave 2 cold bandwidth estimates do not predict this end-to-end rate directly.

| Method | 1T full range (ms/tok) | 8T full range (ms/tok) | 1T vs INT2 | 8T vs INT2 | 1T vs Q2_K | 8T vs Q2_K |
| --- | --- | --- | --- | --- | --- | --- |
| INT2 WS | 60.8091–101.0231 | 20.7175–31.9359 | 1.000× | 1.000× | 1.168× | 1.218× |
| Q2_K | 73.3793–91.4725 | 20.9243–43.1123 | 0.856× | 0.821× | 1.000× | 1.000× |
| E12-cost-ws | 50.4622–58.2077 | 33.1451–56.1208 | 1.191× | 0.670× | 1.392× | 0.815× |
| E15-cost-ws | 53.1564–66.5628 | 47.2451–84.6137 | 1.033× | 0.457× | 1.207× | 0.556× |
| E15-weight-ws | 75.6896–89.3214 | 39.7900–63.7157 | 0.807× | 0.471× | 0.943× | 0.573× |

On the benchmark prompt the greedy continuations were repetitive. E12 predicted token 476 at all 12 measured steps, and E15-weight repeated 2483 over the final nine. The decoder still evaluated the complete network on every step, with no early exit or reuse of logits. Exact arithmetic agreement does not imply coherent text.

## Verification and provenance

- Python 3.12.16 from `$HOME/.venvs/aletheia-gpu/bin/python3`. CPU only, `CUDA_VISIBLE_DEVICES=""`. Nine main weight-only PPL runs repeated under `-I -B`, `-I -B -O` and `-I -B -OO`. All per-token loss hashes and score records agree exactly. Three isolated verification passes also returned byte-identical inventories. Extra controls, diagnostic fits and native A8 scores were run separately. No bare Python assertions.
- The independent PyTorch CPU SDPA baseline matched 16/16 top choices over 786,432 prefix logits. Max absolute difference 0.000123500824, RMSE 1.415685572e-05. This is a tolerance check. Direct NumPy enumeration and independent free-column solves reproduced 252 sampled feedback blocks, including 105 masked blocks. The new code and measurements carry no new Lean proof.
- Maximum reported process RSS **594,888 KiB (580.95 MiB)** from Linux ru_maxrss, below 1,572,864 KiB. Native benchmark peak 212,292 KiB, native score 442,768 KiB, calibration 309,308 KiB, layer metrics 78,236 KiB. RSS is a process high-water mark. Replays were scheduled in bounded batches. Weights stayed under `$HOME/.cache/huggingface/w3b`. The local repo has no remote. No pushes, PRs or paid APIs.
- Reproduce with `make all` in the [local study]([REDACTED_SECRET:unix_home_path]/Projects/astra-w3b-e8-real-llm/README.md). The [source list]([REDACTED_SECRET:unix_home_path]/Projects/astra-w3b-e8-real-llm/sources.txt) records both prior commits and hashes. The [SHA-256 manifest]([REDACTED_SECRET:unix_home_path]/Projects/astra-w3b-e8-real-llm/SHA256SUMS) has digest `a369978d20793e73d6ab0f046c3715930c7cb842a63af9feb4acb81d5b7f5007`. The inventory hashes use FP32 shared parameters followed by the exact logical projection stream. Scores and per-sequence NLLs retain floating-point precision in the JSON receipts.

| Stream | SHA-256 of complete FP32-shared + projection payload |
| --- | --- |
| FP32 | ba5d2a44d206bac592282880096792d5aac99ea18f4102b7eac197613f2787cf |
| INT2 RTN | b551e26a20948bdec83c00135aa7481885821e9b241059f509626a0c24456bba |
| INT2 WS | b1aa7fb9735b2b38274acdbeaf98aff6edc9efb0ab46d15f55bf4abe872b61ef |
| 5-trit RTN | 62c37d2476db03ee98b6bc6f86e1b47afc733e51c2b1a7aacf1055a55f9ec360 |
| 5-trit WS | 9ac305f68d781f997955bf65b9cedb13d013f3493e96220cf2bcd9c76b2c2128 |
| E12-cost-ws | 2538bb911789cf1f4e3cbb020fca09d3a99a12cbb7aaaba3cce3fd4540542323 |
| E15-cost-ws | eb26ab8f0f9956250dae39edf6aaf073efc8b6ea99abe945aa7714fe5502bfd7 |
| E15-weight-ws | 83e63102cdd44a52f0ca0160110fdeeb5d20eecd900187008d1b0f787bb06bfe |
| Q2_K | ffe885c0c2b9801aa79545629b7b388124fe8f501507f1b931c4772f30b61a32 |
| Mix12 | 2ac32b944a04b291cb8f9850514e6fb505ca66ed8538d014a3da6b8353df7fd5 |
| Mix15 | 239b7ab70db94d1d689fd980dbf4e7e1c8ae55300de2f1d76018b2d74fce430f |
| Mix15w | d23ba1c01b5a65d34506defd175cb1db97ad955ec669b2ae39ab656e5901051e |

| Artifact | SHA-256 |
| --- | --- |
| splits.json | de79575432efb49dd985da8529880549f6715c6facbb25fbd08a45eda706853c |
| capture.json | 3898d2532acf4c1393347caf4807eed6b90a442ad69abedf00e8b5f3c31378c3 |
| base.json | 528cf8b818ed61eaa5bac04b0f2c8ff23d9d5cc8aaff15dba6ed19c110ae71aa |
| main.json | 1a03c7632ffe9ec73dfcaa06df32325973660a6e5863019d99e4a35b716605c6 |
| abl.json | 9efad223dfe58905f9fb3a0813d0e32263a4aff356980ea2fa3287a845bca581 |
| mixed.json | fb59f1852f9bf3b34ca453f7d8a43d34d84fb724933bfd8294556076dcea68ad |
| q2.json | 17d0ab03e97b74e4c396b520c74d62d9c39fb2a48846ab51420489af57692cb4 |
| layers.csv | e4a06a05df4c034c8384d9024a3488b48a721830a783e4116225e56716ee00ac |
| metrics.json | 885af9cb94a038bebebce25ee4c7cc2270a402bbcda537f3f74fee79344a1cd4 |
| layers_zero.csv | dc806cf079c0873deaa692c119d54abb698fcd76a980328588e27086169038cf |
| metrics_zero.json | 777f230cb36bd095fe61369fc464158db394c7ff4d932de6a7d51baaee507270 |
| zero.json | 762bb15a2c75ff5d048826bb70862f6f6834ace03a1a6332ab180d589932322b |
| ppl_zero.json | 14d9688b219899f4f06d5a89e19deca857f5630c56074e35db3d0fd43f394532 |
| outliers.json | 80c660c6d2a014e49e5abbb5955e60e0d4c5104ff0d32b543cd4edfefaedc575 |
| paired.json | 4218e4a103346e0d5f72adfd32e7de0ac2fd8e62891f10059647b2602538fb10 |
| inventory.json | 0ef2ec79f984442b8bf52c0844dacbc2781d2e0bd3da7b85b548d8ebe8d116e7 |
| extra.json | 1b1d4a871ee355b2ffb58223f1727def968bd4a44b1477cbbad93de4d8e99e37 |
| native.json | 3d0f2ec6e4b567b592e654e214301cb909e841cf4e969fec8d1f97d19d0df3ee |
| decode.json | d9a832d22fa5a05f262dd12ba8abd8e8cff981216416248f28c8ee496e98e0ea |
| sanity.json | b76ae32f8918495b9c61d522386863933f19e7e27ec8038a7689c115a652f952 |
| oracle.json | 662f3d53e119d2de13067ed5e729b80938499c0e3bf7e8d7e06e00e741a67ecf |
| check.log | 264ae5896342f9ef0e57ad87a397a4f802f21726f13d5908f39adacbbb1d6d73 |
