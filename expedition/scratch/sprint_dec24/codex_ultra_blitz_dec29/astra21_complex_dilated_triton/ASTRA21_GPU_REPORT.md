# ASTRA-21 GPU report

**ComplexSpinor won WikiText-2 test NLL on all 15 seed–length comparisons against Flash attention. Attention trained faster in 13 of 15 and decoded faster in 4 of 6.** No challenger achieved a sustained speed or energy crossover by T = 1024. The complex kernel passed all four numerical and compiler gates after an FP32 compensation fix.

At T = 512, the real and complex models completed **765/768** and **764/768** greedy oscillator sequences exactly. Attention completed **0/768**. Every real or complex rollout correct through T = 64 stayed correct through T = 512. The preregistered claim of an exact, uniquely complex solution failed.

[Preregistration](PREREGISTRATION.json) SHA-256 **`14c686c898735a6bb237c601509031aae78b0710a1fa8edd18e2ecec23a51a85`**. Sealed 2026-12-30 09:38:08.898 UTC. The first guarded worker began at 09:40:04.194 UTC. The source and split hashes, original numeric attempt, corrected run and all 72 training runs are retained. No training cell was repeated or selected by score.

| Arm | Mixer | Parameters, Wiki / joint |
|:---|:---|---:|
| A · CausalAttn-SDPA | Four full causal Flash SDPA layers with RoPE | 595,968 / 604,192 |
| R · RealDilated-1Step | Four independent real recurrence banks | 595,968 / 604,192 |
| C · ComplexSpinor-1Step | Four rotary recurrence banks | 595,968 / 604,192 |
| H · Hybrid-Spinor+LocalAttn | Three rotary banks then one **full causal** SDPA layer | 595,968 / 604,192 |

## Registered decisions

[Unrounded decisions and paired margins](VERDICTS.json) use positive margins for improvements. [Audit and negative controls](R4.json) are recorded separately to avoid self-certification.

| Gate | Rule | Result | Decision |
|:---|---:|---:|---:|
| A.forward | Relative ∞ < 1e−5 | 3.5252033e-07 | PASS |
| A.vjp | Each relative ∞ < 1e−4 | 4.36128518e-07 | PASS |
| A.ring | Absolute < 1e−5 | 3.33786011e-06 | PASS |
| A.resources | One per direction, no spills or shared bytes | 297 clean variants | PASS |
| B.match | Matched fit, inputs, telemetry, cleanup | 60 Wiki + 12 joint fits | PASS |
| B.osc_exact | 256/256 for every seed and length | A FAIL · R FAIL · C FAIL · H FAIL | FAIL for all |
| B.osc_unique | C exact, R and A miss at 512 on each seed | C missed, R exact on one seed | FAIL |
| C.audit | Three matching modes, ≥100 kills, zero survivors | 274/274 killed | PASS |

**B.race** requires strict wins against A on every seed at every measured length for each metric. Dominance requires all five plus A and B.match. The entries give wins, gate verdict and T★. T★ is the earliest measured length from which every paired observation wins through the end of the grid. A dash means no qualifying length. Joint T★ uses the common lengths 512 and 1024. No interpolation.

| Metric | R vs A | C vs A | H vs A |
|:---|---:|---:|---:|
| Wiki test NLL ↓ | 15/15 PASS · 64 | 15/15 PASS · 64 | 15/15 PASS · 64 |
| Train ms/step ↓ | 5/15 FAIL · — | 2/15 FAIL · — | 2/15 FAIL · — |
| Train tok/J ↑ | 6/15 FAIL · — | 3/15 FAIL · — | 2/15 FAIL · — |
| Decode ms/byte ↓ | 1/6 FAIL · — | 2/6 FAIL · — | 2/6 FAIL · — |
| Decode tok/J ↑ | 1/6 FAIL · — | 2/6 FAIL · — | 3/6 FAIL · — |
| Overall dominance · joint T★ | FAIL · — | FAIL · — | FAIL · — |

## A · Scan and incremental equivalence

[Kernel](triton_complex_dilated_scan.py) · [Dense oracle](numerical.py) · [Numerical records](NUM.json) · [Raw tensors](scan_arrays.npz) · [Sequential replay](CPU_REPLAY.json)

The measured primitive solves `z[t] = w[t] z[t−d] + v[t]` for normalized FP32 inputs `v` and `w`. For the unnormalized equation these are `r/(a+iω)` and `b exp(iφ)/(a+iω)`. Zero initial history grounds every residue chain. A single warp handles a pair and residue, scanning affine maps in time order. One grid covers both channel halves. A tile carries its last complex value in registers. With a real-valued loss and incoming complex gradient `g`, the reverse solve and stores are

$$
u_t=g_t+\overline{w_{t+d}}u_{t+d},\qquad
\nabla_{v_t}L=u_t,\qquad
\nabla_{w_t}L=u_t\overline{z_{t-d}}.
$$

Indices outside the sequence contribute zero. One forward and one VJP launch apply **per bank**. A four-bank training step uses four scan launches in each direction. Linear layers, coefficients, layout changes, gates, residuals and the optimizer all count in elapsed time. Exactness refers to solving the recurrence without an outer iteration. Floating-point ordering changes the last bits.

On 30 homogeneous cases (five lengths × six delays) each of four lanes has its own error denominator per real component. The last lane has radius .999 and phase 2π/32. Torch CPU complex128 triangular systems with real and imaginary FP64 gradients and a separate sequential CPU implementation give the following worst relative errors.

| Reference | z real | z imag | dv real | dv imag | dw real | dw imag |
|:---|---:|---:|---:|---:|---:|---:|
| Dense + autograd | 3.525203284e-07 | 3.425263171e-07 | 3.709095623e-07 | 4.004096254e-07 | 3.23358604e-07 | 4.361285176e-07 |
| CPU recurrence | 3.525203296e-07 | 3.425263179e-07 | 3.709095605e-07 | 4.004096242e-07 | 3.23358604e-07 | 4.361285176e-07 |

The maximum full-rollout absolute deviation from the scan was **3.337860107421875e-06** for the GPU ring and **1.3777800997871736e-06** for the CPU ring. A further 35 mixed-bank and real-channel fixtures passed sequential replay. The standalone audit reconstructs explicit real 2×2 matrices, their transposes and a FIFO, independently of the reduction script.

**Implementation repair.** The [first attempt](initial_numeric/NUM.json) used a single FP32 word per coefficient component. It failed ring parity at (512,1), (512,2) and (1024,1), peaking at 2.0503997802734375e−5. Nine real step variants also used 512 shared bytes. Its scan and VJP used zero shared bytes. The corrected implementation carries product residuals in additional FP32 registers using TwoSum and explicit fused multiply-adds. The incremental grid processes 32 indices per warp. All fixtures were rerun unchanged before training. The following counts use unique compiler hashes across the corrected numerical, Wiki and joint workers.

| Kernel | Variants | Registers/thread | Max spills | Max shared bytes |
|:---|---:|---:|---:|---:|
| forward | 129 | 10–59 | 0 | 0 |
| vjp | 105 | 16–70 | 0 | 0 |
| step | 63 | 16–20 | 0 | 0 |

## B · WikiText-2 byte language modeling

[Per-seed Wiki CSV](E_WIKI.csv) · [Training losses, window scores, hashes and decoded bytes](WIKI.json) · [Experiment code](experiment.py)

Four pre-norm blocks use width 128, four 32-wide query heads in attention, an untied byte head and 256-wide SiLU MLPs. Identical seeded Q/K/V projections are used throughout. R sets each coefficient to `.999 sigmoid(1+K)`. C uses this radius on even entries and angle `π tanh(K)` on the adjacent odd entries. Each recurrence consumes V and gates its output with SiLU(Q). Equal channel halves use (1,2), (4,8), (16,32), (1,1) by layer. H uses only the first three of those banks. There are no attention layers in R or C.

Each Wiki fit used 128 updates of 2,048 bytes (262,144 predictions), with fresh models at each T. The official WikiText-2 raw train, validation and test parquet splits were independently newline-joined after removing blank rows, then UTF-8 encoded. Training offsets were uniform. Evaluation used 32 validation and 64 test windows per cell, with no checkpoint selection. Seeds were 21017, 21043 and 21089. Initial parameters, embedding hashes and resident batches matched across arms. Order rotated by seed and length.

All fits used fused AdamW (learning rate .002, decay .01, global clipping 1), no dropout, FP32 parameters and losses, BF16 linear autocast and Flash-only BF16 SDPA. TF32 was off. Four throwaway training updates preceded each reset. The measured step includes forward, backward, clipping and optimizer. All tables use arithmetic seed means for NLL and latency and total tokens divided by total measured joules for efficiency. Bold indicates the best aggregate per length. Decisions use paired observations.

| T | Arm | Val nats/byte ↓ | Test nats/byte ↓ | ms/step ↓ | Train tok/J ↑ |
|:---|---:|---:|---:|---:|---:|
| 64 | A | 2.122127 | 2.145579 | 8.6434 | **8,474.18** |
| 64 | R | 2.054903 | 2.075228 | **7.4399** | 8,070.96 |
| 64 | C | **2.020098** | **2.043598** | 10.8702 | 5,837.58 |
| 64 | H | 2.042797 | 2.062141 | 10.1360 | 6,397.67 |
| 128 | A | 2.214004 | 2.184195 | **4.8132** | 7,990.53 |
| 128 | R | 2.095325 | 2.076693 | 5.0651 | **8,730.34** |
| 128 | C | **2.074676** | **2.046787** | 5.8330 | 7,879.62 |
| 128 | H | 2.083545 | 2.065278 | 5.5217 | 7,320.84 |
| 256 | A | 2.240597 | 2.222467 | 5.9421 | **8,510.21** |
| 256 | R | 2.117781 | 2.089504 | 6.9862 | 7,181.43 |
| 256 | C | **2.089588** | **2.060580** | **5.8493** | 8,156.26 |
| 256 | H | 2.102266 | 2.076534 | 7.9786 | 6,577.36 |
| 512 | A | 2.270252 | 2.261239 | **6.8057** | **9,818.41** |
| 512 | R | 2.087293 | 2.087362 | 6.8177 | 9,435.29 |
| 512 | C | **2.059781** | **2.060582** | 10.0297 | 6,103.94 |
| 512 | H | 2.083708 | 2.081025 | 11.0363 | 6,696.04 |
| 1024 | A | 2.333216 | 2.366639 | 7.8082 | 7,593.99 |
| 1024 | R | 2.102375 | 2.141403 | 9.5971 | 7,581.30 |
| 1024 | C | **2.075071** | **2.114000** | 8.1190 | 7,638.37 |
| 1024 | H | 2.097087 | 2.138322 | **6.5801** | **9,080.73** |

C had the lowest test NLL in every paired cell. Its mean differences from A in increasing T order were -0.101981, -0.137408, -0.161888, -0.200657, -0.252638 nats/byte. A won mean training latency at 128 and 512 and pooled training tok/J at 64, 256 and 512. R led latency at 64 and efficiency at 128. C led mean latency at 256. H led both training aggregates at 1024. Each training run contains a single timing window. For example, A at 1024 ranged from 4.795 to 10.682 ms/step. These timings cannot isolate a single cause of ASTRA-18’s speed gap.

### Incremental greedy decode

[Decode CSV](DECODE.csv). Batch one, first test row, first T−1 input bytes primed outside timing. Each measured block consumes the last prompt byte and follows greedy output for 32 predictions at context lengths T through T+31. Each layer writes only the new K and V or updates its own ring. SDPA uses a causal mask in batch mode and one unmasked query over **only the written prefix** in incremental mode. Repetitions start from the same prefix. A warm block precedes 7–22 measured blocks totaling at least .65 active seconds. Wall time includes host dispatch and synchronization.

| T | Arm | ms/byte ↓ | Decode tok/J ↑ | Cache bytes ↓ |
|:---|---:|---:|---:|---:|
| 512 | A | **1.349328** | **21.6848** | 1,112,064 |
| 512 | R | 1.442894 | 20.6311 | **22,016** |
| 512 | C | 2.256123 | 14.3394 | **22,016** |
| 512 | H | 1.993081 | 18.8731 | 299,520 |
| 1024 | A | 1.661930 | 16.9168 | 2,160,640 |
| 1024 | R | 1.972806 | 17.2315 | **22,016** |
| 1024 | C | 1.546953 | **17.3619** | **22,016** |
| 1024 | H | **1.321888** | 17.1276 | 561,664 |

At 512, A won both aggregate decode metrics and beat C on both for every seed. At 1024, H had the lowest mean latency and C the highest pooled tok/J. C beat A on both measures for seeds 21017 and 21089 but lost both on 21043. This aggregate reversal at 1024 fails the preregistered crossover criterion.

The pure rings allocate 128 × (2+8+32+1) FP32 elements, **22,016 bytes** at either context. Storage and step work per recurrent layer are independent of prefix length. A reserves two BF16 arrays per layer up to T+31, and H keeps one attention cache plus three rings. Capacities exclude parameters, temporary tensors and benchmark reset snapshots. The first incremental argmax matched the full batch calculation in all 24 trials. The largest first-logit differences were .03125 for C and .00048828125 for A, zero for R and H. The BF16 end-to-end logit diagnostic is separate from the FP32 kernel limit.

### Joint Wiki and mod-32 extrapolation

[Joint CSV](E_OSC.csv) · [Raw token predictions and losses](JOINT.json). Each of 12 fits trained for 512 updates at length 64. Each update summed mean cross-entropies for 16 Wiki rows and 16 oscillator rows. Initial phase was uniform on 0…31, speed uniform on odd 1…15. Evaluation enumerated all 256 phase–speed pairs. This tests longer sequences over the training rule and frequencies.

Teacher-forced oscillator NLL includes the ambiguous first prediction. Teacher-forced error counts exclude it. Greedy evaluation receives two symbols and then only its own predictions through index T. One wrong symbol fails the sequence. Counts pool three seeds, giving 768 sequences at each T.

| T | Arm | Wiki test ↓ | Oscillator NLL ↓ | Teacher errors ↓ | Greedy exact / 768 ↑ |
|:---|---:|---:|---:|---:|---:|
| 64 | A | 1.977634 | 0.043528 | 5 | 763 |
| 64 | R | **1.901339** | 0.040418 | **2** | **765** |
| 64 | C | 1.934698 | 0.041751 | 4 | 764 |
| 64 | H | 1.934696 | **0.039299** | 9 | 760 |
| 128 | A | 2.094872 | 0.051858 | 883 | 211 |
| 128 | R | **1.887017** | 0.020777 | **2** | **765** |
| 128 | C | 1.923175 | 0.021699 | 4 | 764 |
| 128 | H | 1.933519 | **0.020201** | 9 | 760 |
| 256 | A | 2.368168 | 0.530065 | 30,819 | 0 |
| 256 | R | **1.887263** | **0.011293** | **2** | **765** |
| 256 | C | 1.925849 | 0.011784 | 4 | 764 |
| 256 | H | 1.964076 | 0.011432 | 62 | 729 |
| 512 | A | 2.627188 | 1.231651 | 135,803 | 0 |
| 512 | R | **1.869298** | 0.007717 | **2** | **765** |
| 512 | C | 1.907002 | **0.006924** | 4 | 764 |
| 512 | H | 1.980464 | 0.007102 | 152 | 697 |

R had the lowest joint Wiki NLL at every length. At 512, C had the lowest oscillator NLL while R completed one more sequence exactly. Neither was exact across all seeds. A fell from 763 exact at 64 to 211 at 128 and zero at 256 and 512. H retained 697 exact at 512.

| T = 512 | 21017 | 21043 | 21089 | Joint train ms/step | Joint train tok/J |
|:---|---:|---:|---:|---:|---:|
| A | 0 | 0 | 0 | 8.3486 | 6,465.92 |
| R | 254 | 256 | 255 | 7.0063 | 6,661.91 |
| C | 256 | 255 | 253 | 11.1896 | 4,890.63 |
| H | 254 | 223 | 220 | 7.9011 | 6,291.99 |

All seven failed R and C rollouts first diverged at symbol index 2 or 3, counting from zero. Every R and C rollout correct through 64 remained correct through 512. This conditional result does not change the exactness gate. Two consecutive inputs determine the speed, so high scores alone cannot establish that a model stores long-lived phase internally.

## Board energy and timing

[NVML summary and per-run fields](NVML.json) · [Wiki trace](WIKI.1.power.json) · [Joint trace](JOINT.1.power.json) · [Corrected numeric trace](NUM.2.power.json) · [Initial numeric trace](NUM.1.power.json)

The RTX 3080 Laptop GPU ran Torch 2.15.0+cu132 and Triton 3.9.0. [The wrapper](guard.sh) used the required isolated GPU interpreter under the host guard with GPU 0, 12 GiB minimum available memory, idle GPU and a 900-second timeout on every invocation. [The worker](worker.py) used the pinned NVIDIA Python NVML binding. Power samples are board mW, monotonic nanoseconds and device memory bytes. For consecutive points, energy in joules is the sum of `Δns × (mW₁ + mW₂) / 2e12`. Synchronized endpoints enclose each interval. There is no idle subtraction or CPU energy estimate.

Whole traces include warmups, compilation, evaluation and gaps during monitoring. Each row below covers its first through last NVML sample. The first numeric run was superseded. Its raw trace remains available separately from the three final workers in `NVML.json`. Final allocated bytes were checked in the worker and device usage was measured by `nvidia-smi` after process exit.

| Worker | Polls | Seconds | Avg W | J | Wh | Final bytes | Post MiB |
|:---|---:|---:|---:|---:|---:|---:|---:|
| NUM.1 | 3639 | 20.697592473 | 20.02483138759213 | 414.465799400921 | 0.11512938872247806 | 0 | 2 |
| NUM.2 | 8076 | 45.392676129 | 20.757520623990505 | 942.239410925839 | 0.26173316970162197 | 0 | 2 |
| WIKI.1 | 19149 | 109.13974593900001 | 35.31666467178202 | 3854.451809691147 | 1.0706810582475408 | 0 | 2 |
| JOINT.1 | 13469 | 73.06111480300001 | 38.848344095202194 | 2838.303327846015 | 0.7884175910683374 | 0 | 2 |

**Energy precision.** The nominal 5 ms polling interval is much shorter than the board’s power refresh interval. The Wiki trace changed reported power 218 times in 109.14 seconds. Individual Wiki training windows contained 2–5 distinct power values and decode measurements 2–3. Board readings can reflect activity in neighboring intervals. Small efficiency differences are uncertain, especially at 1024. All reported energy figures are integrals of the actual returned samples. Printed digits preserve the calculation and do not imply comparable physical accuracy.

## C · Independent audit

[Verifier](verify_astra21_audit.py) · [Input and observation manifest](RECEIPTS.sha256) · [Mutation suite](mutations.py) · [R4 results](R4.json)

The offline verifier imports no training or reduction code. It checks the registration and all pinned inputs, reconstructs the Wiki windows and oscillator grids, checks raw scores and token streams, integrates 96 measurement records, and regenerates all 132 CSV rows and decisions without rounding. It verifies the archived observations without retraining the models. Both programs were run under `-I -B`, `-I -O -B` and `-I -B -W error`. Each program returned identical bytes across modes.

| Program | SHA-256 of each of three outputs |
|:---|---:|
| verify_astra21_audit | `4e27b66ccf666f705c1c963f2a2123fb5e70a7e0519b8b190c6b442dddade9ae` |
| mutations | `6ea08887bd5153391305089c7fbe5fecea2ed8b308a7fd7a0e3ecaa6703811df` |

All **274/274** negative controls were rejected, with **0 survivors**. There were 30 imaginary sign changes, 30 omitted conjugations, 30 extra-slot rings, 132 CSV perturbations, 28 verdict flips, 14 registration edits and 10 kernel source edits. The numerical, table and verdict tests exercise the comparison functions directly. Source and registration edits exercise the pinned hashes. Mutants ran in memory on CPU. See [rejection reasons](r4/mutations.0.json).

To repeat the CPU audit in this workspace, run the following from the experiment directory.

```bash
"$HOME/.venvs/aletheia-gpu/bin/python3" -I -B run_r4.py
```

For a new GPU replication, use an empty sibling directory containing the scripts and the two sealed preregistration files. Keep the pinned host inputs available. Run `./guard.sh NUM`, `./guard.sh WIKI` and `./guard.sh JOINT` in order, then run [summarize.py](summarize.py) with the same isolated interpreter. New measurements will have distinct hashes. The bundled verifier pins this archived run, including the earlier numeric attempt.

## Appendix · Exact active measurements

The per-run values below reproduce the fields `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j` and `energy_wh_run` from the synchronized intervals. One token is one byte for Wiki and decode. Joint training counts both kinds of token. Each joint training meter appears once here and repeats across its four evaluation lengths in the CSV.

<details>
<summary>Wiki training · 60 runs</summary>

| T | Arm | Seed | Tokens | Seconds | Avg W | J | J/token | Tok/J | Wh |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 64 | A | 21017 | 262144 | 0.7458106760000001 | 22.113293845043454 | 16.4923306311585 | 6.291324856246376e-05 | 15894.903265202474 | 0.004581202953099583 |
| 64 | R | 21017 | 262144 | 0.860062493 | 31.52069682463876 | 27.109769092096 | 0.00010341556202734374 | 9669.724559787177 | 0.0075304914144711105 |
| 64 | C | 21017 | 262144 | 1.135953395 | 24.728697628876755 | 28.090648025451 | 0.00010715731821232223 | 9332.073783505792 | 0.0078029577848475 |
| 64 | H | 21017 | 262144 | 1.018837819 | 35.07807353225568 | 35.738867932325 | 0.00013633296177797318 | 7334.983315543038 | 0.009927463314534722 |
| 64 | R | 21043 | 262144 | 0.922753793 | 41.367576126965325 | 38.1720877783735 | 0.00014561495887135888 | 6867.426312178774 | 0.010603357716214862 |
| 64 | C | 21043 | 262144 | 1.47059118 | 41.49904062621401 | 61.028123123372 | 0.000232803814404953 | 4295.4622653241395 | 0.01695225642315889 |
| 64 | H | 21043 | 262144 | 1.438249337 | 30.619370800377087 | 44.0382897529995 | 0.00016799274350356866 | 5952.638067243404 | 0.012232858264722084 |
| 64 | A | 21043 | 262144 | 1.2890829220000002 | 29.774441914961226 | 38.3817245846575 | 0.0001464146598230648 | 6829.9171763842005 | 0.01066159016240486 |
| 64 | C | 21089 | 262144 | 1.567611125 | 29.088844868274013 | 45.5999968289055 | 0.0001739501832157345 | 5748.772329603076 | 0.012666665785807085 |
| 64 | H | 21089 | 262144 | 1.435129595 | 30.06534354704461 | 43.147664308206 | 0.00016459527705461882 | 6075.508470806018 | 0.011985462307835 |
| 64 | A | 21089 | 262144 | 1.28418177 | 29.53572255682776 | 37.929236471256 | 0.00014468855465414428 | 6911.396705775009 | 0.010535899019793333 |
| 64 | R | 21089 | 262144 | 1.0741240870000002 | 29.93866470203642 | 32.157840889074 | 0.00012267242770795442 | 8151.791064090577 | 0.008932733580298334 |
| 128 | R | 21017 | 262144 | 0.630354504 | 34.68469640886472 | 21.8636546012005 | 8.3403223423769e-05 | 11989.94426053575 | 0.006073237389222361 |
| 128 | C | 21017 | 262144 | 0.757933556 | 31.502793890505618 | 23.877024597366 | 9.108362044283294e-05 | 10978.922391733788 | 0.006632506832601666 |
| 128 | H | 21017 | 262144 | 0.726894559 | 48.5668294225339 | 35.302964055121 | 0.00013467012044952775 | 7425.552131846383 | 0.009806378904200278 |
| 128 | A | 21017 | 262144 | 0.6590251380000001 | 52.57546097945963 | 34.648550427402 | 0.00013217373057328034 | 7565.799918506315 | 0.009624597340945 |
| 128 | C | 21043 | 262144 | 0.750057788 | 49.891856041863406 | 37.4217751819745 | 0.00014275274346151162 | 7005.119311557159 | 0.010394937550548473 |
| 128 | H | 21043 | 262144 | 0.69705753 | 51.2145931188047 | 35.699517779349 | 0.0001361828528570137 | 7343.068374767843 | 0.009916532716485833 |
| 128 | A | 21043 | 262144 | 0.601921465 | 52.916633465978826 | 31.85165753871 | 0.00012150443091854096 | 8230.15253386455 | 0.008847682649641668 |
| 128 | R | 21043 | 262144 | 0.6217598160000001 | 52.47383935318521 | 32.62612470105 | 0.00012445878868503572 | 8034.7881460639255 | 0.009062812416958334 |
| 128 | H | 21089 | 262144 | 0.69637656 | 52.30117956679214 | 36.421315510665 | 0.0001389362926889992 | 7197.543425449258 | 0.010117032086295835 |
| 128 | A | 21089 | 262144 | 0.587303407 | 54.35067877353723 | 31.920338816461 | 0.00012176642920097733 | 8212.444156915244 | 0.008866760782350278 |
| 128 | R | 21089 | 262144 | 0.692877902 | 51.366211118730405 | 35.590512593635 | 0.00013576703107313155 | 7365.558428256012 | 0.009886253498231943 |
| 128 | C | 21089 | 262144 | 0.731871951 | 52.61445972448533 | 38.50704728937 | 0.0001468927280020523 | 6807.688941456847 | 0.010696402024825 |
| 256 | C | 21017 | 262144 | 0.743569896 | 30.083261561179448 | 22.369007670387 | 8.533099239496994e-05 | 11719.071487781592 | 0.0062136132417741664 |
| 256 | H | 21017 | 262144 | 0.701676598 | 46.86605405279028 | 32.884813369446 | 0.0001254456076410141 | 7971.582415716664 | 0.009134670380401666 |
| 256 | A | 21017 | 262144 | 0.586164876 | 52.02495223735053 | 30.4951996771125 | 0.00011632995482296943 | 8596.238187505505 | 0.008470888799197916 |
| 256 | R | 21017 | 262144 | 1.418705064 | 39.519491883844786 | 56.0665032623175 | 0.0002138767366879177 | 4675.59032125672 | 0.015574028683977082 |
| 256 | H | 21043 | 262144 | 1.6575623210000001 | 29.772772038572718 | 49.3502251228605 | 0.00018825616883415413 | 5311.910925378273 | 0.01370839586746125 |
| 256 | A | 21043 | 262144 | 1.104759635 | 28.50782860519791 | 31.494298324521 | 0.00012014121370132828 | 8323.53835284206 | 0.008748416201255833 |
| 256 | R | 21043 | 262144 | 0.63836307 | 31.680211174553843 | 20.2234768636365 | 7.71464418931446e-05 | 12962.360615219275 | 0.00561763246212125 |
| 256 | C | 21043 | 262144 | 0.7397489260000001 | 46.47267823381334 | 34.378113811807 | 0.0001311420967552452 | 7625.316543980022 | 0.009549476058835276 |
| 256 | A | 21089 | 262144 | 0.590839695 | 51.48759185519518 | 30.420913068008 | 0.00011604657389834595 | 8617.22984494119 | 0.008450253630002222 |
| 256 | R | 21089 | 262144 | 0.6256363580000001 | 53.09653748406034 | 33.219124333938 | 0.00012672090276313018 | 7891.35792276689 | 0.009227534537205 |
| 256 | C | 21089 | 262144 | 0.762796166 | 52.01065550928648 | 39.6735286136305 | 0.00015134250112011147 | 6607.529230710677 | 0.011020424614897361 |
| 256 | H | 21089 | 262144 | 0.704544273 | 52.986736279518375 | 37.331501590696 | 0.00014240837703970337 | 7022.058819764518 | 0.010369861552971111 |
| 512 | H | 21017 | 262144 | 0.7890632270000001 | 33.45017479338002 | 26.3943028661785 | 0.00010068627497168922 | 9931.84026602611 | 0.007331750796160694 |
| 512 | A | 21017 | 262144 | 0.6059894800000001 | 34.31371773362138 | 20.793751966264 | 7.932186876779175e-05 | 12606.863851473518 | 0.005776042212851111 |
| 512 | R | 21017 | 262144 | 0.632949164 | 34.30365099315938 | 21.712467218268 | 8.282648932749939e-05 | 12073.432160645592 | 0.006031240893963333 |
| 512 | C | 21017 | 262144 | 0.7249238100000001 | 33.97971597626376 | 24.632705168231 | 9.39663130501976e-05 | 10642.111705136196 | 0.006842418102286389 |
| 512 | A | 21043 | 262144 | 0.610694461 | 37.85817483185098 | 23.119777673381 | 8.819495267250443e-05 | 11338.517337985477 | 0.006422160464828056 |
| 512 | R | 21043 | 262144 | 0.63680101 | 41.13304994041388 | 26.193567746436 | 9.99205312592926e-05 | 10007.953194374155 | 0.007275991040676667 |
| 512 | C | 21043 | 262144 | 1.424925762 | 41.11503588657905 | 58.585873840341 | 0.00022348737274300004 | 4474.525731482615 | 0.016273853844539166 |
| 512 | H | 21043 | 262144 | 1.776144151 | 26.278931847888906 | 46.6751710961555 | 0.00017805164755308343 | 5616.347917824602 | 0.01296532530448764 |
| 512 | R | 21089 | 262144 | 1.348231962 | 26.289293386533732 | 35.44406560212 | 0.00013520838013504028 | 7395.991276585396 | 0.009845573778366666 |
| 512 | C | 21089 | 262144 | 1.7015374040000002 | 26.811979843568277 | 45.6215865791255 | 0.00017403254157686424 | 5746.051806973894 | 0.012672662938645971 |
| 512 | H | 21089 | 262144 | 1.672722939 | 26.530288833622553 | 44.377822710296 | 0.00016928795894735718 | 5907.094670040686 | 0.012327172975082222 |
| 512 | A | 21089 | 262144 | 1.3967138490000002 | 25.906626966057594 | 36.1841446643695 | 0.00013803155771014976 | 7244.720095819565 | 0.010051151295658194 |
| 1024 | A | 21017 | 262144 | 1.367276819 | 26.206020446540606 | 35.830884274795 | 0.00013668397626798629 | 7316.146539660019 | 0.009953023409665277 |
| 1024 | R | 21017 | 262144 | 1.537056961 | 25.370096746546334 | 38.9952838055225 | 0.00014875520250519751 | 6722.453958980426 | 0.010832023279311804 |
| 1024 | C | 21017 | 262144 | 1.396679529 | 25.85655928542001 | 36.113327044321 | 0.00013776140992859267 | 7258.926868695236 | 0.01003147973453361 |
| 1024 | H | 21017 | 262144 | 1.042388652 | 25.65033290283699 | 26.7376159379395 | 0.00010199591040778922 | 9804.3146632243 | 0.007427115538316527 |
| 1024 | R | 21043 | 262144 | 0.810677568 | 35.18822277640597 | 28.526302862619 | 0.00010881920952842331 | 9189.553979794371 | 0.007923973017394167 |
| 1024 | C | 21043 | 262144 | 0.9017433960000001 | 36.68458655044255 | 33.080083656852 | 0.00012619050467243956 | 7924.526513272622 | 0.009188912126903332 |
| 1024 | H | 21043 | 262144 | 0.7518844600000001 | 39.86305116208945 | 29.97240869696 | 0.00011433566550048828 | 8746.177280926655 | 0.008325669082488888 |
| 1024 | A | 21043 | 262144 | 0.613767621 | 40.94901457709187 | 25.133179259276 | 9.587547019682313e-05 | 10430.196565890066 | 0.006981438683132223 |
| 1024 | C | 21089 | 262144 | 0.8192627760000001 | 41.21356942184445 | 33.764743293409 | 0.00012880227391589736 | 7763.838087617609 | 0.009379095359280278 |
| 1024 | H | 21089 | 262144 | 0.732476105 | 40.81286371070903 | 29.894447444716 | 0.0001140382669247284 | 8768.986297030064 | 0.008304013179087778 |
| 1024 | A | 21089 | 262144 | 1.0173205410000001 | 41.87052044463142 | 42.595740510684 | 0.0001624898548533783 | 6154.230372735231 | 0.011832150141856667 |
| 1024 | R | 21089 | 262144 | 1.337547035 | 27.0730766772527 | 36.211513437987 | 0.00013813596129603196 | 7239.24451401147 | 0.010058753732774168 |

</details>

<details>
<summary>Greedy decode · 24 runs</summary>

| T | Arm | Seed | Tokens | Seconds | Avg W | J | J/token | Tok/J | Wh |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 512 | H | 21017 | 576 | 0.670276773 | 32.13419647699623 | 21.538805517549 | 0.037393759579078124 | 26.742430054010985 | 0.0059830015326525 |
| 512 | A | 21017 | 672 | 0.653237339 | 42.09057566864989 | 27.495135646767 | 0.040915380426736606 | 24.44068684123829 | 0.0076375376796575 |
| 512 | R | 21017 | 672 | 0.6705018450000001 | 41.382984657554516 | 27.747367564497 | 0.04129072554240625 | 24.218513645951404 | 0.007707602101249167 |
| 512 | C | 21017 | 544 | 0.660730263 | 45.267449414004666 | 29.9095737566545 | 0.05498083411149724 | 18.188156221349256 | 0.008308214932404027 |
| 512 | A | 21043 | 704 | 0.6712454880000001 | 46.51719895366357 | 31.224459912045 | 0.044352926011427554 | 22.546426807159225 | 0.008673461086679166 |
| 512 | R | 21043 | 672 | 0.6676094250000001 | 47.476315581149855 | 31.69563574625 | 0.04716612462239583 | 21.20165707922442 | 0.008804343262847222 |
| 512 | C | 21043 | 224 | 0.6855541620000001 | 33.30720200596783 | 22.833890959766 | 0.10193701321324107 | 9.809979402752457 | 0.006342747488823889 |
| 512 | H | 21043 | 288 | 0.682315557 | 28.580232782565737 | 19.500737450226 | 0.06771089392439583 | 14.76867224816989 | 0.005416871513951667 |
| 512 | R | 21089 | 288 | 0.673184086 | 29.205697300282736 | 19.6608106430835 | 0.0682667036218177 | 14.648429570289151 | 0.005461336289745417 |
| 512 | C | 21089 | 288 | 0.7180653410000001 | 29.105452030986548 | 20.8996163375895 | 0.07256811228329688 | 13.780157269299282 | 0.00580544898266375 |
| 512 | H | 21089 | 288 | 0.704567954 | 28.385635477971228 | 19.999609111704 | 0.06944308719341667 | 14.4002814450738 | 0.0055554469754733335 |
| 512 | A | 21089 | 320 | 0.679177507 | 28.69899122214379 | 19.4917093116705 | 0.06091159159897032 | 16.417236420020004 | 0.00541436369768625 |
| 1024 | A | 21017 | 320 | 0.695250188 | 29.46682618674531 | 20.486816446098 | 0.06402130139405625 | 15.61980119468237 | 0.005690782346138333 |
| 1024 | R | 21017 | 320 | 0.675701666 | 24.29334623412857 | 16.4150545231155 | 0.05129704538473594 | 19.494300159002183 | 0.004559737367532083 |
| 1024 | C | 21017 | 320 | 0.6677369740000001 | 21.001042495146446 | 14.0231725665545 | 0.043822414270482814 | 22.81937261210101 | 0.0038953257129318054 |
| 1024 | H | 21017 | 448 | 0.691091533 | 36.44946743688003 | 25.189918327987 | 0.05622749626782813 | 17.784892914966466 | 0.006997199535551945 |
| 1024 | R | 21043 | 544 | 0.661238675 | 43.14452559319296 | 28.5288289367465 | 0.052442700251372244 | 19.06843078649127 | 0.007924674704651805 |
| 1024 | C | 21043 | 512 | 0.6626921050000001 | 47.12535731498793 | 31.2296022379465 | 0.06099531687098926 | 16.39470128690523 | 0.008674889510540695 |
| 1024 | H | 21043 | 544 | 0.659914305 | 48.60563635569545 | 32.0755547347515 | 0.05896241679182261 | 16.95995609424694 | 0.00890987631520875 |
| 1024 | A | 21043 | 672 | 0.674024622 | 47.214626394333706 | 31.823820708312 | 0.04735687605403571 | 21.11625772905645 | 0.008839950196753333 |
| 1024 | C | 21089 | 544 | 0.685363704 | 49.61054842493089 | 34.001269225982 | 0.06250233313599632 | 15.999402739480782 | 0.009444797007217223 |
| 1024 | H | 21089 | 544 | 0.658224452 | 49.24486835310624 | 32.4141764855355 | 0.05958488324546967 | 16.782780220955313 | 0.00900393791264875 |
| 1024 | A | 21089 | 384 | 0.695086673 | 41.762735404793176 | 29.028720807897 | 0.07559562710389843 | 13.2282783847484 | 0.008063533557749166 |
| 1024 | R | 21089 | 288 | 0.746305141 | 29.35847257075977 | 21.9103790114655 | 0.07607770490092187 | 13.144455413084923 | 0.00608621639207375 |

</details>

<details>
<summary>Joint training · 12 runs</summary>

| T | Arm | Seed | Tokens | Seconds | Avg W | J | J/token | Tok/J | Wh |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 64 | R | 21017 | 1048576 | 5.469894273 | 28.72308409523686 | 157.1122331954335 | 0.00014983390159171439 | 6674.057001631857 | 0.04364228699873153 |
| 64 | C | 21017 | 1048576 | 3.1470818620000003 | 49.58905049004823 | 156.060801351033 | 0.00014883117804625798 | 6719.0222715914515 | 0.04335022259750917 |
| 64 | H | 21017 | 1048576 | 2.914874647 | 52.90719022013196 | 154.217827416669 | 0.00014707358113924884 | 6799.3176765934795 | 0.042838285393519165 |
| 64 | A | 21017 | 1048576 | 6.022139093000001 | 35.68444655565198 | 214.896700614861 | 0.00020494146405683613 | 4879.442062162059 | 0.0596935279485725 |
| 64 | C | 21043 | 1048576 | 7.248790468 | 34.077430039699415 | 247.02015004571 | 0.0002355767727334118 | 4244.900668248989 | 0.06861670834603056 |
| 64 | H | 21043 | 1048576 | 6.26883746 | 29.94094821752118 | 187.694937773917 | 0.00017899984147445392 | 5586.597126359554 | 0.052137482714976945 |
| 64 | A | 21043 | 1048576 | 4.348966279 | 31.10588591780295 | 135.278448934946 | 0.00012901158231253242 | 7751.2420363738 | 0.03757734692637389 |
| 64 | R | 21043 | 1048576 | 2.669594112 | 59.079948381966986 | 157.719482337763 | 0.00015041301950241375 | 6648.360649285101 | 0.04381096731604528 |
| 64 | H | 21089 | 1048576 | 2.952421004 | 53.53067060762212 | 158.045076260149 | 0.00015072353006377124 | 6634.66414021022 | 0.04390141007226361 |
| 64 | A | 21089 | 1048576 | 2.4523308790000002 | 55.59368329488807 | 136.3341062214005 | 0.0001300183355535512 | 7691.222901312452 | 0.03787058506150014 |
| 64 | R | 21089 | 1048576 | 2.622133566 | 60.01390457198262 | 157.3644736049165 | 0.0001500744567917981 | 6663.359117716641 | 0.043712353779143474 |
| 64 | C | 21089 | 1048576 | 6.791400973 | 35.35859045422144 | 240.134365614708 | 0.00022900997697325516 | 4366.621983970526 | 0.06670399044853 |

</details>

