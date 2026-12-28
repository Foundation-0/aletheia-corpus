# RTX 3080 Laptop GPU strike 1

SM 86, driver 615.78.08, PyTorch 2.15.0 with CUDA 13.2, Triton 3.9.0. Three seeds, 256 joint updates each.
Each accuracy cell pairs exact S5 and graph counts out of 192 each. Training seconds sum all seeds. Rates are median prefill and cached decode records/s at 4096.

| Path | 16 | 64 | 256 | 1024 | 2048 | 4096 | Train s | Rates |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Dense | 0/89 | 1/97 | 0/110 | 0/94 | 0/99 | 0/93 | 11.810 | 469823.4/280.13 |
| Loxo | 0/102 | 0/88 | 0/105 | 0/86 | 0/97 | 1/99 | 13.099 | 401638.8/260.80 |
| Meridian neural | 0/88 | 0/91 | 0/107 | 0/96 | 0/97 | 1/94 | 17.741 | 393421.7/219.49 |
| Meridian soft executor | 192/116 | 192/89 | 192/88 | 192/83 | 192/80 | 192/92 |  |  |
| Meridian hard executor | 192/105 | 192/96 | 192/96 | 192/80 | 192/80 | 192/94 |  |  |
| Meridian hard assisted | 192/96 | 192/91 | 192/107 | 192/96 | 192/97 | 192/94 |  |  |
| Age | 2/92 | 0/90 | 1/104 | 1/98 | 0/108 | 0/98 | 16.928 | 278130.8/134.77 |
| Global | 0/117 | 0/92 | 0/92 | 0/89 | 0/91 | 0/98 | 16.583 | 278424.4/134.76 |
| Freeze | 0/118 | 0/90 | 0/96 | 0/107 | 0/94 | 0/84 | 16.375 | 282625.4/137.26 |

Meridian used a supplied operation library. Its training and rates include bridge work. The graph task remained near chance.
ClockGate saved 300473/497664 logit iterations with 0 exit flips. Full-depth cached versus prefill changed 1/270 component decisions.
The corrected births had zero loss shock. Longer-length joint counts out of 640 per seed follow.
* Age scored 188, 146, 166.
* Global scored 155, 149, 158.
* Freeze scored 149, 148, 174.

The fresh clock restored learning-rate mass. Reliable graph or group learning remains unproved.
On 39 real Qwen and Dory tiles, mean relative weight errors were 0.079198 Mixed-4, 0.079396 LUT-4 and 0.090441 v3.
W80 beat RVQ on 36/39 and the extra high-kurtosis tile. Fold80 lost to signed VQ on all 40. No crossover established.

| Tiled LUT-4 | Batch | Packed µs | FP16 µs | Ratio | GB/s | W | mJ/vector |
|---|---:|---:|---:|---:|---:|---:|---:|
| 4096×4096 | 1 | 109.012 | 98.933 | 0.9075 | 82.06 | 50.42 | 5.5364 |
| 4096×4096 | 4 | 410.954 | 107.189 | 0.2608 | 22.01 | 79.70 | 8.2237 |
| 4096×4096 | 16 | 1637.419 | 124.625 | 0.0761 | 5.76 | 79.86 | 8.1427 |
| 4096×11008 | 1 | 330.239 | 253.591 | 0.7679 | 72.72 | 76.51 | 25.4271 |
| 4096×11008 | 4 | 1316.407 | 282.253 | 0.2144 | 18.38 | 79.71 | 26.2235 |
| 4096×11008 | 16 | 5187.790 | 290.405 | 0.0560 | 4.80 | 79.14 | 25.8876 |
| 11008×4096 | 1 | 284.127 | 275.255 | 0.9688 | 84.52 | 77.60 | 22.1618 |
| 11008×4096 | 4 | 1115.602 | 270.630 | 0.2426 | 21.69 | 79.81 | 22.2180 |
| 11008×4096 | 16 | 4397.839 | 275.932 | 0.0627 | 5.67 | 79.79 | 22.1116 |

Packed lost all nine cells. Maximum relative FP32 error was 3.904e-7. Device figures below use sampled laptop board power, excluding host energy.
* A took 193.462 s, averaged 51.252 W, used 2.754241 Wh and peaked at 775 MiB.
* B took 33.353 s, averaged 73.377 W, used 0.679813 Wh and peaked at 597 MiB.

Including three interrupted attempts, A used 270.271 s and 3.801329 Wh. The first two failed the in-process zero-allocation check. The third exposed BF16 shock of 0.000395.
Both completed runs ended at zero allocated bytes. All five process exits returned 2 MiB in nvidia-smi.

All 38 hashes passed. Both documents had zero strict failures or warnings in three Python modes.
Manifest SHA-256 `7953cd0ac12ce2cf11a50995d44e8dc2a0a529252c9f62f5076adadb2c9b98f1`
