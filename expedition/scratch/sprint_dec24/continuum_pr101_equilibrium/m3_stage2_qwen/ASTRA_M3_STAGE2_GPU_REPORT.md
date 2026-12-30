# VERDICT: STOP_KILL_GATE_TRIPPED

LPI-421 · M3 Stage 2 · Qwen2.5-1.5B-Instruct · residual-stream Mori–Zwanzig with H64+LUT4

[STAGE2_M3_VERDICT.json](STAGE2_M3_VERDICT.json) SHA-256 `24caf46ea10321129b8bf004954bd1d174483bc0c4f31afda00272bebfa9dcbe`

## Law-4 interpretation

**Stop before decode.** MZ1 lowered mean KL by 9.24% against compressed Markov and won 95 of 96 documents. It passed all four gates against each LUT4 control, including shuffled lag. This supports a benefit from the ordered lag within this LUT4 comparison. Prefill overhead was 5.6003% against a 20% ceiling, with zero nonfinite values.

Two independent results rule out promotion. All three directional ratios exceeded 0.2, so the calibration data fail the fast-memory criterion. The single-slot 8-bit gain control used 92 fewer bytes per token and achieved lower KL on every test document. MZ1 had 2.082 times its mean KL and higher mean NLL on both corpora. All four gates against that control failed. These results concern the frozen block window and prefill workload only. They establish neither a general memory-decay law nor a decode speedup.

The receipt lists seven failures including ‘fast_memory_block_21’, ‘fast_memory_block_22’, ‘fast_memory_block_23’, ‘single_slot_8bit_h64_gain:mean_kl’, ‘single_slot_8bit_h64_gain:bootstrap_kl’, ‘single_slot_8bit_h64_gain:holm_sign’, ‘single_slot_8bit_h64_gain:nll’.

## Held-out performance

Each corpus contributes 48 documents of 256 predictions each. NLL and teacher-to-arm forward KL are means in nats per token. MSE covers retained coordinates after blocks 20–23. Dashes indicate measurements or comparisons outside the frozen design.

| Arm | WikiText-2 NLL | WikiText-2 KL | CPython stdlib NLL | CPython stdlib KL | All NLL | All KL | All MSE | B/token | B/window | Median prefill (s) | Holm p vs MZ1 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| teacher | 2.364468654 | 0 | 1.62321401574 | 0 | 1.99384133487 | 0 | 0 | 3072 | 786432 | — | — |
| proj_only | 2.42134754608 | 0.0666730655357 | 1.6869891112 | 0.0622437077497 | 2.05416832864 | 0.0644583866427 | 0.116772774141 | 3072 | 786432 | — | — |
| h64_only | 2.41364879161 | 0.104583180044 | 1.68670428544 | 0.0670411107906 | 2.05017653853 | 0.0858121454172 | 3.21384646247 | 864 | 221184 | — | — |
| mz1_h64_lut4 | 2.46582899739 | 0.154801404414 | 1.73941380531 | 0.114240385126 | 2.10262140135 | 0.13452089477 | 3.28853212794 | 1656 | 423936 | 0.08293634001165628 | — |
| current_ridge_64x64 | 2.49154625833 | 0.18464974345 | 1.76957493151 | 0.154932640803 | 2.13056059492 | 0.169791192127 | 4.27627872924 | 1656 | 423936 | — | 6.310887241768094e-29 |
| markov_h64_lut4 | 2.47840498885 | 0.168081271773 | 1.74919205035 | 0.128355222909 | 2.1137985196 | 0.148218247341 | 3.32394664238 | 1656 | 423936 | 0.07853797700954601 | 3.672936374709031e-27 |
| scalar_gain_h64_lut4 | 2.4855245625 | 0.174339429165 | 1.75327888255 | 0.130976354703 | 2.11940172253 | 0.152657891934 | 3.38534948726 | 1656 | 423936 | — | 3.672936374709031e-27 |
| shuffled_lag_422 | 2.54302088668 | 0.237160779846 | 1.81426634888 | 0.188302581199 | 2.17864361778 | 0.212731680522 | 3.53291236609 | 1656 | 423936 | — | 6.310887241768094e-29 |
| single_slot_8bit_h64_gain | 2.42135987182 | 0.0668075614764 | 1.68709974612 | 0.0624385883566 | 2.05422980897 | 0.0646230749165 | 0.121048391331 | 1564 | 400384 | — | 1.0 |

State bytes are calculated from the protocol. Teacher and projection use one full BF16 residual including zero fill for projection. H64-only uses one full packed slot. The retained LUT4 arms use two slots, including the controls. Uniform8 uses one. These sizes exclude fitted parameters and temporary buffers. The runner measures VRAM across the run.

## Paired tests against mz1_h64_lut4

Ratios divide candidate KL by control KL. ΔNLL subtracts control from candidate. I verified the 96 document hashes in order and recomputed all five contrasts using 10,000 shared paired document resamples (PCG64 seed 421), percentile bounds and one-sided exact sign tests excluding ties. W/L/T counts candidate KL wins, losses and ties. Holm correction covers the five controls together.

| Control | KL ratio | 95% bootstrap interval | ΔNLL upper 97.5% | W/L/T | Sign p | Holm p | Failed gates |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| current_ridge_64x64 | 0.7922725147589695 | [0.7695788158733864, 0.8136523665521037] | -0.021155312734966476 | 96/0/0 | 1.262177448353619e-29 | 6.310887241768094e-29 | None |
| markov_h64_lut4 | 0.9075865973554538 | [0.8957418379159809, 0.9178886243693045] | -0.0074448344452927515 | 95/1/0 | 1.2243121249030103e-27 | 3.672936374709031e-27 | None |
| scalar_gain_h64_lut4 | 0.8811918798685882 | [0.868888529124539, 0.8912918210694433] | -0.012627376988530161 | 95/1/0 | 1.2243121249030103e-27 | 3.672936374709031e-27 | None |
| shuffled_lag_422 | 0.6323500779944208 | [0.6127169106971883, 0.6497924337774964] | -0.06681035235524178 | 96/0/0 | 1.262177448353619e-29 | 6.310887241768094e-29 | None |
| single_slot_8bit_h64_gain | 2.0816232428433925 | [1.9918491039650863, 2.1716653562564248] | 0.05399489435367286 | 0/96/0 | 1.0 | 1.0 | bootstrap_kl, holm_sign, mean_kl, nll |

Each comparison requires KL ratio ≤0.95, upper KL bound <1, Holm p ≤0.05 and upper ΔNLL ≤0.005.

## One-lag calibration diagnostic

Calibration dropped group 23 of 24. Only MZ1 was probed on the 32 calibration documents. At blocks 21–23 it recomputes u from the preceding packed input, costing three extra block calls. The shuffled control permutes that input. Each ratio divides the RMS change in discarded block output by RMS(u). Promotion requires positive denominators and ratios ≤0.2.

| Block | RMS change | RMS(u) | Ratio | Gate |
| --- | ---: | ---: | ---: | ---: |
| 21 | 0.571450363928007 | 0.6955495441003786 | 0.8215811062993635 | Fail |
| 22 | 0.814097689409855 | 0.922303116523898 | 0.8826791049759625 | Fail |
| 23 | 1.0394609850601 | 1.1068522722537668 | 0.9391144700309058 | Fail |

## GPU and execution receipt

The canonical guard at `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py` ran the locked BF16 runner offline on CUDA device 0 with expandable segments, a 10 GiB host floor, idle GPU check and 1,500 s timeout. [Combined stdout and stderr](m3_stage2_gpu_run.log) cover the guarded invocation. Wall time was **119.440 s** on 2026-12-29 from 11:24:47.952 to 11:26:47.393 UTC. Exit 1 is the runner’s specified non-promotion status.

Prefill medians were verified from 30 alternating pairs after five warmup pairs. The measured interval covers both arms, 15 documents per corpus each. The counter implies 402.591 J over this interval. Power comes from sampled NVML readings at nominal 50 ms intervals. Neither measurement covers the full run.

| Measurement | Recorded value |
| --- | ---: |
| GPU | NVIDIA GeForce RTX 3080 Laptop GPU |
| Prefill overhead fraction | 0.056003008602776516 |
| Peak observed VRAM (MiB) | 3527.25 |
| peak_nvml_device_bytes_observed | 3698589696 |
| peak_nvml_timing_device_bytes | 3698589696 |
| peak_cuda_allocated_bytes | 3128985088 |
| peak_cuda_reserved_bytes | 3164602368 |
| cuda_memory_cap_bytes | 5905580032 |
| peak_host_rss_bytes | 4123459584 |
| nvml_avg_power_w | 79.6665782795278 |
| power_samples | 98 |
| energy_method | nvml_total_energy_counter |
| energy_j_per_tok | 0.02621035156250097 |
| measured_tokens | 15360 |
| post_cleanup_cuda_allocated_bytes | 0 |
| cleanup_pending | False |

Immediately before launch, MemAvailable was 17,801,448 kB and nvidia-smi reported 2 MiB, 0% utilization. After exit it reported **2 MiB, 0%**. All measured peaks stayed below 5.5 GiB. The allocator released all live CUDA bytes.

The five locked files passed `sha256sum -c SHA256SUMS` before and after. The run directory contained zero weight files and zero `__pycache__` directories. Across expedition, sorted path inventories matched exactly before and after. The baseline included 189 cache directories and 1,395 paths matching .bin, .pt, .pth, .gguf, .ckpt or .safetensors. Extensions alone do not identify model weights. No new matching paths appeared. A literal project-wide zero cannot be certified.
