# Spark-X2.6-4B SphereMap-v2 on RTX 3080 Laptop GPU
**Hold Tier 1 for quality review.** PPL increased 62.13% over BF16. Tier 2 increased 4.75% and is the stronger audit candidate. Neither was uploaded.
`XHToken/Spark-X2.6-4B@12ccdad6047e5a42fc84915b73ec854b50b6cba5` • Apache-2.0 • 4,112,079,360 parameters • 290 BF16 tensors • 5 verified shards.
Transformers 5.24.0 lacks native Spark support and failed on the upstream tied-weight list. The reviewed pinned modules ran offline with 4.57.1 in the release root’s `deps/`.
Dory SOP-13 passages, 244 Spark predictions, BOS 0, reset per passage, 8-token logit chunks. Top-1 and KL compare against BF16. The reference streamed 11 of 36 layers.

| Arm | Payload GiB | Mean SQNR dB | PPL | Top-1 % | KL | Logit RMSE |
|---|---:|---:|---:|---:|---:|---:|
| BF16 | 7.659344673156738 | — | 40.255494956925084 | — | — | — |
| Tier 1 LUT4 | 2.1930361092090607 | 20.436514325446797 | 65.2679574348331 | 60.24590163934426 | 0.4040835470835479 | 6.845805044479755 |
| Tier 2 IH-4 | 2.1930360794067383 | 22.47473200500481 | 42.16599673450036 | 84.01639344262296 | 0.07147073149638172 | 0.5193291429055007 |

| Arm | Prefill tok/s | Decode tok/s | NVML W | J/tok | tok/J | Wh | Peak allocated MiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| BF16 | 45.95649720761458 | 3.5318225058632575 | 37.704719441972784 | 10.675334605341328 | 0.09367387880279246 | 0.14233779473788438 | 5879.64453125 |
| Tier 1 | 114.08174715750258 | 10.474937390337036 | 76.85687079898014 | 7.426689214952504 | 0.1346495014207209 | 0.0990225228660334 | 2333.02392578125 |
| Tier 2 | 125.09211510633364 | 9.956102979992185 | 78.03256752918962 | 7.85500556683514 | 0.12730735726300826 | 0.10473340755780187 | 2333.0234375 |

NVML integrated over three 16-token greedy runs including prefill. Uncontrolled laptop readings. CUDA only. ANE placement, fixed-point safety and Metal remain unverified.
All 9 samples passed math, code or prose checks without loops. NaN and Inf logits 0. Each GPU process ended at 0 allocated bytes and 2 MiB post-exit.
The two Tier 1 decoders matched on all 4,110,417,920 W4/W8 values and reproduced the same PPL. SQNR averages 180 W4 matrices and one tied W8 table.
Keeping 36 sigmoid gates BF16 adds 2,165,760 bytes to the blueprint. Payloads are 2,354,754,592 and 2,354,754,560 bytes.
- `$HOME/hf-releases/spark-x2.6-4b-spheremap-v2/tier1_ane_sm86/`
- `$HOME/hf-releases/spark-x2.6-4b-spheremap-v2/tier2_cuda_metal_ih4/`
- [Compact receipt](metrics/spark_x26_v2_eval_receipt.json) and [decoder replay](metrics/tier1_decoder_check.json). Full traces reside in the release root and tier receipts.
- 3× R4 SHA-256 `ff32ebd79b1d24b59f42ed657a0f165e5c17b1dfb9a9c45f03233c6db3ec34aa`
- WEIGHTS=0 in this directory. No added or changed checkpoint paths in expedition. All 990 pre-existing extension matches retained their sizes and mtimes.
