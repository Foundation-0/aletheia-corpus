# Wave 4b: rotation helps PTQ on continuous weights; ternary wins native QAT

**Experiment A: PASS for the relative PPL/KL comparison, not for dense-quality recovery. Experiment B: FALSIFY for an E8P16 QAT validation-loss advantage.** These are sampled, single-seed results (Law 4: N0), not a corpus-wide PPL or a claim about all models, training schedules or codecs.

## HF execution

| Wave 4b attempt (`l4x1`) | Outcome | Scheduling | Running | Total elapsed | Estimated compute |
|---|---|---:|---:|---:|---:|
| [ahrazzle/6b21215b382910e4f024bffb](https://huggingface.co/jobs/ahrazzle/6b21215b382910e4f024bffb) | ERROR: CuPy could not load `libnvrtc.so.12`; no experiment rows | 3 s | 24 s | 27 s | $0.005333 |
| [ahrazzle/6b2121ac382910e4f024c05d](https://huggingface.co/jobs/ahrazzle/6b2121ac382910e4f024c05d) | COMPLETED: GPU encoder checks, 8 A arms, 3 B arms, final `RESULT` | 138 s | 113 s | 251 s | $0.025111 |

Both launches preserved `-- IMAGE bash -ec COMMAND`, requested 15 minutes and one attempt. The first failed within the retry window. The retry used the matching CUDA 12.4 devel image, pinned the NVRTC wheel and loaded its shared library explicitly; the experiment code was unchanged. HF recorded the retry running from 11:19:18.445 to 11:21:11.977 UTC on 2026-12-15. At $0.80/hour, the two jobs together estimate to **$0.030444** on HF running seconds, or **$0.061778** if scheduling is included. Neither is an invoice. The two timeout ceilings sum to $0.40, below $0.50. All model and GPU work ran remotely; no checkpoint was loaded locally or written to the expedition tree.

## A. Continuous-weight PTQ

`HuggingFaceTB/SmolLM2-360M`, seed 71512; 128 fixed disjoint WikiText-2 test windows, 64 next-token predictions each. Top-1 counts agreement with FP16, not agreement with the ground truth. All projections, including the tied input/output matrix, were quantized in the low-bit arms. PC-WSC used separate training windows for calibration.

| Arm | Test PPL | KL(FP16 \|\| arm), nats/token | Top-1 / 8,192 | Avg W | J/token | Wh, scoring |
|---|---:|---:|---:|---:|---:|---:|
| FP16 | 36.965 | 0.000000 | 8,192 | 44.419 | 0.00968155 | 0.022031 |
| Ternary + FWHT | 2,902,815.203 | 10.968986 | 49 | 54.259 | 0.00687888 | 0.015653 |
| Uniform INT2 + FWHT | 98,695.137 | 7.951385 | 680 | 52.872 | 0.00688710 | 0.015672 |
| Rect-E8 + FWHT | 505,451.326 | 9.555755 | 70 | 52.211 | 0.00674335 | 0.015345 |
| Shifted E8P16 + FWHT | 49,316.401 | 7.090090 | 180 | 57.816 | 0.00722944 | 0.016451 |
| Shifted E8P16 + FWHT + PC-WSC | 5,406.277 | 5.002362 | 511 | 65.977 | 0.00845481 | 0.019239 |
| Hybrid E8P16/E8P12 + FWHT | 261,006.616 | 8.851844 | 45 | 57.062 | 0.00720151 | 0.016387 |
| Shifted E8P16 without FWHT (control) | 1,113,280.518 | 10.502371 | 27 | 60.261 | 0.00741553 | 0.016874 |

The unrotated control has 22.57 times the PPL of rotated E8P16. At 2.0 code bits/weight, rotated E8P16 also beats INT2 and Rect-E8 on both PPL and KL. That is the narrow PASS. INT2 still matches more FP16 top tokens (680 vs 180), and even the best quantized PPL, with PC-WSC, is 146.25 times FP16's. These results do not support deploying any arm as a dense-quality substitute. PC-WSC took 40.543 s to quantize versus 0.934 s for plain rotated E8P16; that setup is **outside** the scoring energy column.

## B. Native QAT

The 15,730,432-parameter transformer used the same FP32 master initialization in all arms (SHA-256 `33d593402f1daace5a879033f45891102ee5a0fca65f80e05f3568385ba2f2a3`), BF16 autocast, AdamW, the same batch order, 300 updates and 76,800 training targets per arm. Validation used the same 8,192 held-out targets. The tied vocabulary matrix stayed dense in every arm.

| Arm | Validation loss | Validation PPL | Training tokens/s | Avg W | J/train token | Wh, training |
|---|---:|---:|---:|---:|---:|---:|
| Dense (BF16 compute) | 6.55241743 | 700.937 | 24,319.02 | 62.863 | 0.00258495 | 0.055146 |
| Ternary QAT | 6.49170441 | 659.647 | 20,163.87 | 61.608 | 0.00305538 | 0.065181 |
| Native Shifted E8P16 + FWHT QAT | 6.57312417 | 715.602 | 8,020.65 | 53.732 | 0.00669916 | 0.142915 |

**FALSIFY:** E8P16 validation loss exceeds ternary by 0.081420 nats/token and also exceeds dense. It trains at 39.8% of ternary throughput. Training budgets matched; storage budgets did not. The row-padded ternary and E8P16 code rates were 1.619141 and 2.000000 bits/quantized weight; counting the dense weights, scales and decoder tables gives 13.134311 and 13.211516 bits/model parameter respectively. Those are storage ledgers, not training-memory measurements. This test does not establish the ordering at convergence.

## Energy and evidence

`nvml_avg_power_w` is time-weighted GPU board power; `energy_j_per_tok` divides its trapezoidal integral by the measured token count. Per-arm `energy_wh_run` is that integral divided by 3,600. The eight scoring windows used 0.137653 Wh and the three training windows 0.263242 Wh: **0.400896 Wh across metered windows only**. Whole-job Wh is unknown. These windows exclude downloads, PTQ setup and QAT validation. The scorer uses dense matmuls with reconstructed weights and transfers reference logits; this is not a packed-kernel energy or speed benchmark.

`hf_job_live.log` includes both full logs, labeled by attempt. `hf_job_live_results.json` preserves the final worker `RESULT`, all per-arm measurements at emitted precision, derived Wh, both HF durations and estimates. `hf_job_live_inspect_{1,2}.json` contain the exact submitted commands and timestamps. The original Wave 4 failure below predates, and is not charged against, this Wave 4b receipt.

---

## Archive: Wave 4 before the launcher correction

Job [`ahrazzle/6b2120c4382910e4f024bf5f`](https://huggingface.co/jobs/ahrazzle/6b2120c4382910e4f024bf5f) stopped before Python started. It scored no WikiText-2 tokens and took no optimizer steps. **Experiment A: NOT TESTED. Experiment B: NOT TESTED.** The execution gate failed; that is evidence about the launcher, not about which codebook yields lower perplexity.

## What ran

Three isolated stdlib-only runs (`CUDA_VISIBLE_DEVICES=""`, `python -I -B`) reproduced both frozen Wave-2 Q4 SHA-256 digests in Wave-3 wire order. The check covered all 65,536 E8P16 words and all 4,096 E8P12 words, not a sample. The representative tables have 2,048 and 128 int8 bytes respectively. The integer butterfly composed with itself gave `d * I` on every basis vector for `d=256,512`; this tests the exact reference transform, not CUDA rounding. The script contained zero Python `assert` statements. Output was byte-identical (SHA-256 `7a10fa30973d26bb24dd75c40a359a26e08887bd3edebf683010c33d663f3c9d`); peak RSS was 21,580 / 21,632 / 21,484 KiB. No local model weights or PyTorch runtime were loaded.

## GPU evidence

HF recorded `l4x1`, creation `11:13:08.030 UTC`, finish `11:13:12.944 UTC` (2026-12-15), `total_secs=4`, terminal `ERROR`, exit 126. `hf_job_inspect.json` records two container arguments: `bash` and the full command string. Bash needed three: `bash`, `-ec`, and the command string. The log ends `File name too long`. Without `--` before the image, the Jobs CLI stripped the shell flags from the container argv. One job was submitted; none was retried by the operator. At the listed $0.80/hour, four seconds prorates to $0.000889; the 15-minute timeout corresponds to $0.20. Neither figure is an invoice.

| Experiment A | Test PPL | KL(FP16 \|\| arm) | Top-1 match |
|---|---:|---:|---:|
| FP16 | N/A | N/A | N/A |
| Ternary + FWHT | N/A | N/A | N/A |
| Uniform INT2 + FWHT | N/A | N/A | N/A |
| Rectangular E8 + FWHT | N/A | N/A | N/A |
| Shifted E8P16 + FWHT | N/A | N/A | N/A |
| Shifted E8P16 + FWHT + PC-WSC | N/A | N/A | N/A |
| Hybrid E8P16/E8P12 + FWHT | N/A | N/A | N/A |
| Shifted E8P16 without FWHT (control) | N/A | N/A | N/A |

| Experiment B | Training steps taken | Validation loss | Validation PPL | Training tokens/s |
|---|---:|---:|---:|---:|
| Dense | 0 | N/A | N/A | N/A |
| Ternary STE | 0 | N/A | N/A | N/A |
| Native E8P16 + FWHT STE | 0 | N/A | N/A | N/A |

No arm-level wall time, NVML average watts, joules per token, achieved packed size, or bit-budget parity was measured. Even the FP16 self-KL is left unreported: no baseline forward pass occurred. The Wave-3 improvements were weight MSE, not PPL, and do not fill these cells.

## Interpretation limits of the prepared test

The submitted PTQ protocol uses 128 disjoint, seeded WikiText-2 test windows of 64 predicted tokens each, not a sliding-window PPL over the entire split. It quantizes every linear projection and the tied input/output matrix. Wide rotations use H512 blocks, then progressively smaller complete blocks for remainders. PC-WSC searches all 65,536 words with the full within-block activation Gram matrix plus `0.15 I`, at the same scale as Euclidean rounding; this is not full-layer Hessian optimization. The worker contains an independent exhaustive synthetic GPU check of its encoders, but never reached it.

The QAT protocol fixes the dense-master seed, optimizer and sequence order for 300 steps (76,800 target tokens per arm), keeps the tied vocabulary matrix dense across all three arms, and counts it separately. E8P16 and ternary do not have equal code rates. The byte ledger distinguishes idealized rates from row-padded packed codes, fp16 scales, decoder tables and dense parameters. Both experiments use reconstructed weights for dense matmuls: any eventual NVML figures from this harness would describe that workload, not energy for a packed-LUT inference kernel.
