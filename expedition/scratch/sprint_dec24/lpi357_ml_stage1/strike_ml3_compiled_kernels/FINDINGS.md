# LPI-357 Strike ML-3 · CPU kernel gates and model readiness

**KG-ML3A PASS on CPU fixtures.** Native NVFP4/MXFP8, 2304×2304 gate/up and 2304×1152 down, using synthetic packed bytes in the exact S-01 blob layout. Max error 3.8146973e-6, with 15,925,248 exact unpacked codes per ISA. Native C was ≥8.458× faster than one-thread eager PyTorch (AVX2-only ≥5.339×).
The pinned [LPI-353 S-01 receipt](../../new_models_v7/INKLING2_S01_LIVE_RECEIPT.md) measured 6.8373 tok/s at 5.315 GiB and Python PPL 4.508 vs 99.831/105.445. The CPU replay of its dispatch spent 95.15–97.89% in unpack/dequant/interleave. The historical run has no GPU operator profile. `c3599e3` packages Dory 2.0.

| Format / retained of 8 | Eager / predecoded Torch ms | Native C ms, 1 / 8 threads | Packed GB/s, 1 / 8 threads |
|---|---:|---:|---:|
| NVFP4 / 4 | 339.816 / 8.853 | 6.827 / 3.174 | 2.624 / 5.645 |
| NVFP4 / 8 | 797.362 / 12.537 | 13.478 / 3.327 | 2.659 / 10.772 |
| MXFP8 / 4 | 133.957 / 5.485 | 15.838 / 4.085 | 2.074 / 8.040 |
| MXFP8 / 8 | 301.193 / 10.865 | 31.649 / 4.242 | 2.076 / 15.485 |

At eight threads, the 44 W4 + 4 W8 application mix projects 1.033 / 1.973 tok/s per 5.315 GiB at 4 / 8 retained slots (6.411 / 6.122 expert-only tok/s). Full decode and the RTX 10 tok/s gate remain unverified.
**KG-ML3B KILL.** All 1,000 determinant signs matched (240 S₅ permutations/lifts). Max orthogonality ∞-norm was 1.4501e-14 FP64 and 7.7893e-6 FP32, with 7 / 282 failures. Single-block maxima were 5.9665e-15 / 2.3470e-6.
At B=64, k=5, WY / sequential / dense / Givens reached **197.990 / 308.720 / 562.151 / 1812.255 Mhead ops/s** and **79.196 / 98.790 / 157.402 / 202.973 logical GB/s** in FP64. FP32 reached **396.489 / 573.517 / 841.449 / 3339.464 Mhead ops/s** and **79.298 / 91.763 / 117.803 / 187.010 GB/s**.

Base safetensors only. Indexed sizes describe missing shards. Asterisks flag non-power-of-two widths for LPI-361 tiling. Factors and complete cache metadata are in [results_ml3.json](results_ml3.json).

| Base / architecture | Layers, hidden / FFN | Experts / top-k and active params | GiB local / indexed | RTX 3080 / Modal or HF Jobs candidate |
|---|---|---|---|---|
| Inkling-2-Mini · Inkling2LoopForConditionalGeneration | 24→48, 2304* / 1152* | 128/8, 3.138B unique / 5.378B loop applications | 18.777 incl. MTP / 18.185 main | S-01 5.315 GiB / L4 packed slice, H200 expanded base |
| Dory 2.0 4B · Dory2ForCausalLM | 52, 3072* / 12288* | Dense 4.116B | 7.667 / 7.667 | BF16 tight, W4 candidate / L4 |
| Decision 8B · NemotronForDecision (ministral3) | 34, 4096 / 14336* | Dense 8B nominal | 0 / unavailable | W4 candidate / L4 nominal, config only |
| Gemma-4-E4B-it · Gemma4ForConditionalGeneration | 42, 2560* / 10240* | Dense, 4.700B text with one PLE row | 14.894 / single file | QAT Q4 derivative / L4 |
| Gemma-4-E2B-it · Gemma4ForConditionalGeneration | 35, 1536* / 6144* | Dense, 2.299B text with one PLE row | 9.543 / single file | W4 candidate / L4 |
| Gemma-4-26B-A4B-it · Gemma4ForConditionalGeneration | 30, 2816* / 2112* dense, 704* expert | 128/8, 4B nominal, 1.427B routed | 0 / 48.067 | Full W4 exceeds 8 GiB / H200 |
| Qwen4-35B-A3B · Qwen4MoeForConditionalGeneration (prior audit) | 40, 2048 / 512 expert (prior) | 256/8 (prior), shared expert indexed, 3B nominal | 0 / 105.842 | Full W4 exceeds 8 GiB / H200, base config absent |
| Muse-Glimmer-1.5-30B · MuseGlimmerForConditionalGeneration | 52, 6656* / 19968* | Dense, 29.6B nominal | 0 / 55.463 | Full W4 exceeds 8 GiB / H200 |

**PR target** `Moissanite-Labs/kernels` `cpu/inkling_w4_kernel.c`, then `Moissanite-Labs/quant` `experiments/inkling2_stage2/` after GPU replay. R4 byte-identical in all three modes, peak 1191.1 MiB. Modal $32.64 buys ≤44.01 L4 h or 6.54 H200 h GPU-only. HF Jobs $7.19 buys ≤8.99 L4 h or 1.44 H200 h before runtime rounding. [Modal pricing](https://modal.com/pricing) · [HF Jobs pricing](https://huggingface.co/docs/hub/jobs-pricing)
