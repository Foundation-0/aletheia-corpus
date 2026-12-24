# Wave 1B-2 | Qwen3-0.6B diffusion | 0/2 gates | No staging or upload
**KG-BRAID-1 FAIL.** At 80% PCWSC beat RandProt by 2.64× but KL 0.034814 exceeded 0.030. VB missed at 50% and 80%.  
**KG-BRAID-2 FAIL.** At cap 32 DSSC and CG used 178/640 pads (27.8125%, need <25%). Speed 1.443× and 1.567× (need ≥1.50×). Both had ΔNLL +0.02465 (limit +0.05) and beat random 4/7 vs 2/7 on Python + maths. Only pads blocked CG.

## Paper 2 | Layer, top 1% SwiGLU energy (%), max/median RMS, single-layer Q4 KL (millinats)
`dllm-hub/Qwen3-0.6B-diffusion-mdlm-v0.1` at `c8d24a3f4adaeef46881b450e1bf7d1005203bd7`. Two calibration chats, 195 activation sites, 64 masked predictions. L27 reached 10.72× median KL. L2 led on energy. The top six by energy and KL overlap at 2, 26 and 27. The late spike alone cannot prove value braking.

| L0–6 | L7–13 | L14–20 | L21–27 |
|---|---|---|---|
| 0 · 30.929 · 18.3 · 0.4125 | 7 · 75.612 · 115.5 · 0.3624 | 14 · 22.410 · 19.8 · 1.2044 | 21 · 28.240 · 28.3 · 0.6477 |
| 1 · 41.940 · 27.5 · 0.2423 | 8 · 31.498 · 16.8 · 0.2790 | 15 · 23.051 · 17.3 · 0.6899 | 22 · 37.039 · 37.9 · 1.0442 |
| 2 · 99.995 · 6942.3 · 2.2298 | 9 · 28.291 · 19.8 · 0.5422 | 16 · 22.943 · 24.0 · 0.5146 | 23 · 48.696 · 55.3 · 1.0533 |
| 3 · 44.219 · 40.6 · 0.2301 | 10 · 36.865 · 45.5 · 0.4644 | 17 · 32.079 · 21.6 · 1.4410 | 24 · 37.689 · 52.2 · 0.7229 |
| 4 · 45.409 · 29.9 · 0.1679 | 11 · 42.777 · 60.0 · 1.0800 | 18 · 29.520 · 27.9 · 0.7744 | 25 · 51.669 · 56.8 · 0.9480 |
| 5 · 36.133 · 22.6 · 0.2558 | 12 · 17.478 · 13.8 · 1.2086 | 19 · 24.595 · 19.2 · 0.9512 | 26 · 55.277 · 74.4 · 1.5495 |
| 6 · 48.436 · 49.9 · 0.2253 | 13 · 12.648 · 10.9 · 0.4018 | 20 · 28.395 · 35.8 · 1.2216 | 27 · 88.677 · 302.1 · 7.5747 |

## Paired KL (FP32 ‖ Q4) and short A2/16 regressions
Base uses G32 INT4 with a G128 INT8 tied head. VB protects all seven matrices in 27,2,26,17,20,12 at INT8. PCWSC adds GPTQ (ridge 0.15). RandProt uses 15,11,6,10,21,4 (seed 2102). KL pools sites at 20/50/80% (18/44/68 short including Tokyo, 107/266/427 long). Gate on 12 short chats. J/L flag Jupiter and `lighthouseighthouse`. FP32 short NLL 0.13413.

| Arm | File bytes | Payload bytes | Short KL | Long KL | RandProt/arm | J/L | Short NLL | ΔNLL short/long16/long32 |
|---|---:|---:|---|---|---|---|---:|---|
| Base | 405,926,920 | 405,870,592 | 0.035381 / 0.130754 / 0.109968 | 0.018491 / 0.030756 / 0.056709 | 0.913 / 0.837 | 1/1 | 0.67841 | +0.54428 / +0.11630 / +0.17761 |
| VB | 448,689,144 | 448,632,832 | 0.014337 / 0.034567 / 0.043890 | 0.012599 / 0.021383 / 0.036731 | 3.455 / 2.096 | 1/0 | 0.30169 | +0.16756 / +0.33249 / +0.03413 |
| PCWSC | 448,689,144 | 448,632,832 | 0.014501 / 0.020207 / 0.034814 | 0.014829 / 0.018075 / 0.036721 | 5.910 / 2.643 | 1/0 | 0.35364 | +0.21951 / +0.09226 / +0.09986 |
| RandProt | 448,689,144 | 448,632,832 | 0.032544 / 0.119431 / 0.092011 | 0.015221 / 0.021524 / 0.049116 | 1.000 / 1.000 | 1/0 | 0.66797 | +0.53384 / +0.11686 / +0.15018 |

VB and PCWSC cleared storage (3.35× vs 1,503,264,768 BF16 bytes, need ≥2.8× and ≤535 MB) and ≥2× vs RandProt at 50/80%. Both exceeded +0.05 ΔNLL and answered Jupiter. FP32 said “The Red Planet is Red.” L missed PCWSC’s `theighthouse`. **SOP-27.** PCWSC cut Tokyo’s 80% KL from 1.6464/2.9862 to 0.0947/0.0288. Prose contributed 53.2% of short KL. Even zero Tokyo error leaves 2.244 nats over 68 sites, above 2.040.

## Paper 3 | 10 prompts × 64 slots, FP32 or Q4 expanded to FP32 for A2
Raw pads, visible tokens, forwards (NFE), decode seconds and FP teacher NLL (mean nats, alternating masks through EOS). Flips count unresolved proposal changes. Python runs five hidden tests in isolation. Maths uses the last number. Facts require all keys. D2 averages distinct word bigram fractions on explanations. NR counts those with no repeats.

| Arm | Cap | Pad/640 | Visible | NFE | s/chat | NLL all/facts | Py/4 | Maths/3 | Facts/3 | D2 | NR/3 | Flips |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| A0 stock | 32 | 221 | 40.4 | 32.0 | 19.313 | 0.14746 / 0.16391 | 4 | 0 | 3 | 0.9333 | 0 | 1865 |
| A1 random | 32 | 87 | 53.3 | 32.0 | 19.635 | 0.52207 / 0.78834 | 2 | 0 | 3 | 0.9391 | 1 | 1322 |
| A2 DSSC | 32 | 178 | 44.2 | 22.2 | 13.387 | 0.17211 / 0.32606 | 4 | 0 | 3 | 0.9302 | 1 | 1656 |
| A2-CG | 32 | 178 | 44.2 | 22.2 | 12.329 | 0.17211 / 0.32606 | 4 | 0 | 3 | 0.9302 | 1 | 1656 |
| A0 stock | 16 | 169 | 45.3 | 16.0 | 9.185 | 0.43449 / 1.00656 | 3 | 0 | 3 | 0.9606 | 1 | 1453 |
| A1 random | 16 | 73 | 54.7 | 16.0 | 8.821 | 0.54561 / 0.61113 | 0 | 0 | 3 | 0.9388 | 0 | 1119 |
| A2 DSSC | 16 | 163 | 45.9 | 14.0 | 8.032 | 0.34555 / 0.50328 | 2 | 0 | 3 | 0.9556 | 1 | 1404 |
| A2-CG | 16 | 163 | 45.9 | 14.0 | 7.529 | 0.34555 / 0.50328 | 2 | 0 | 3 | 0.9556 | 1 | 1404 |
| A0 stock | 64 | 269 | 35.1 | 64.0 | 34.825 | 0.18796 / 0.20359 | 3 | 0 | 3 | 0.9881 | 2 | 2317 |
| Base | 32 | 147 | 47.4 | 21.7 | 12.657 | 0.34973 / 0.77400 | 3 | 1 | 3 | 0.9554 | 1 | 1559 |
| Base | 16 | 142 | 48.0 | 13.6 | 8.446 | 0.46185 / 1.22512 | 3 | 0 | 1 | 0.9467 | 1 | 1326 |
| VB | 32 | 157 | 46.4 | 22.4 | 13.608 | 0.20624 / 0.37488 | 4 | 0 | 3 | 0.9497 | 1 | 1831 |
| VB | 16 | 153 | 46.8 | 13.9 | 8.859 | 0.67804 / 0.95175 | 2 | 1 | 2 | 0.9271 | 0 | 1401 |
| PCWSC | 32 | 166 | 45.4 | 22.7 | 11.864 | 0.27197 / 0.28855 | 4 | 0 | 3 | 0.9153 | 0 | 1641 |
| PCWSC | 16 | 151 | 47.0 | 13.9 | 7.282 | 0.43781 / 0.80583 | 3 | 0 | 2 | 0.9427 | 0 | 1336 |
| RandProt | 32 | 174 | 44.7 | 21.3 | 10.797 | 0.32229 / 0.84766 | 4 | 0 | 3 | 0.9618 | 1 | 1684 |
| RandProt | 16 | 150 | 47.1 | 13.8 | 7.121 | 0.46241 / 1.17847 | 1 | 0 | 3 | 0.9038 | 0 | 1379 |

**SOP-27.** At cap 32, 4/10 A2 replies reached 48 tokens despite 48–60 token references. 48/222 cycles exceeded two commits. Code averaged 14.25 forwards, maths 26 and explanations 29. Only code reached 1.50×. Median paired speedups 1.135×/1.221×. Gate means include the 39.36 s stock outlier. The quota forced a commit each cycle, so CG never smoothed logits. All 20 paired traces matched. No CG effect isolated.

## Real AVX-512 packed forward | i9-11900H, 4 threads, median of 5 warm runs, 94 positions, 64 predictions
Native FP32 390.90 ms / 5,233,196 KiB, BF16 985.80 ms / 2,114,516 KiB. Fresh process peaks include loading and repacking. Host load varied. Packed linears read nibbles or bytes directly with FP32 activations. **VB packed was fastest** on this forward probe.

| Arm | Expanded ms / peak KiB | Packed ms / peak KiB | FP32/packed time | RSS saved vs FP32 | Packed vs expanded KL | Top-1/64 |
|---|---:|---:|---:|---:|---:|---:|
| Base | 385.24 / 3,517,264 | 316.35 / 1,618,496 | 1.236× | 69.07% | 2.841e-11 | 64 |
| VB | 391.45 / 3,624,916 | 308.99 / 1,702,780 | 1.265× | 67.46% | 3.374e-11 | 64 |
| PCWSC | 386.94 / 3,625,020 | 328.54 / 1,701,992 | 1.190× | 67.48% | 3.083e-11 | 64 |
| RandProt | 457.92 / 3,624,752 | 344.78 / 1,701,176 | 1.134× | 67.49% | 3.129e-11 | 64 |

**R4 PASS** `-I -B`, `-I -O -B`, `-I -B -W error` matched on 230 traces, grades and teacher/GPTQ/packed probes. AST scan of 14 scripts found 0 bare asserts. R4 SHA-256 `e7b0ddcc16c18b769531c76e3213ea13d6f538390910bbb709fc26c099c8a321`. Data in `~/hf-releases/diffusion/qwen3-0.6b-braid-exp/`. WEIGHTS=0 added. Verified `SHA256SUMS` SHA-256 `b25d657441736f27db51cc90bb92484878f5505009bf71e9cc36c9e439806bda`.
