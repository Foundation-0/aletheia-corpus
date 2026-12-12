# Native-width whitened merging · 11 December 2026
Local `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3v-whitened-merge` · `a40a15d1ef3482a8a02733384a26e57d7672091a` · preregistered `3f08ceb`.
120 frozen checkpoints, 60 pairs, 11 α values. G geometry, K lookup, suffix = affine depth. Hard = K2 subset.
Clean midpoint CE barrier (nats) / accuracy loss (pp), lower is better. Full precision in `results/midpoint.csv`.

| Method | G2 | K2 | 6108/6109 | G3 | K3 | G4 | K4 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Perm 1× | 0.475980/15.57129 | 0.866154/31.27930 | 0.540998/22.16797 | 0.798218/15.72266 | 1.459649/36.55273 | 0.755573/16.37695 | 1.620989/38.13477 |
| Joint Linear 1× | 0.074652/4.22363 | 0.338517/11.12305 | 0.559109/22.36328 | 0.112011/4.16016 | 0.886989/20.70312 | 0.168278/5.54688 | 0.897293/20.63477 |
| Joint SVD 1× | 0.053150/3.34473 | 0.239679/8.32031 | 0.318836/11.03516 | 0.070871/3.01758 | 0.696458/16.19141 | 0.159730/5.39062 | 0.631048/14.47266 |
| M1 1× | 0.075360/4.21387 | 0.231600/8.11523 | 0.329119/13.86719 | 0.098347/3.88672 | 0.666804/15.44922 | 0.162548/5.41992 | 0.611057/14.66797 |
| M2 1× | 0.047425/2.98340 | 0.222613/7.91016 | 0.313900/10.44922 | 0.073563/3.03711 | 0.646589/14.98047 | 0.153424/5.20508 | 0.634194/15.05859 |
| M3 1× | 0.027724/1.77246 | 0.260225/8.69141 | 0.302753/9.57031 | 0.041589/2.05078 | 0.724066/16.61133 | 0.114705/4.09180 | 0.674609/14.91211 |
| M4 1× | 0.026779/1.71387 | 0.266755/8.68164 | 0.303158/9.66797 | 0.041284/2.01172 | 0.713696/16.37695 | 0.114396/4.00391 | 0.679671/15.38086 |
| M5 1× | 0.026504/1.71387 | 0.238248/8.33008 | 0.311261/9.37500 | 0.040893/2.06055 | 0.637515/14.62891 | 0.114335/4.06250 | 0.627723/14.00391 |
| Balanced-Product 2× | 0.026269/1.63574 | 0.198802/7.26562 | 0.257997/7.12891 | 0.039908/2.05078 | 0.613778/14.58984 | 0.113508/4.09180 | 0.571657/13.16406 |
| M5 gap closed % | 99.1249/95.4286 | 3.4999/-0.9259 | 12.4498/42.5000 | 96.8186/98.9899 | 71.2905/97.5610 | 98.2113/102.2556 | 5.5995/35.8209 |

M5 closed 57.738799% CE / 74.784748% accuracy overall, 41.436713/58.657244% on L2 and 62.776784/83.396226% on L3–4.
M5 beat SVD on 50/60 CE, wide on 13/60 and independent correction on 36/60. M2 led K2 CE. M5 slightly worsened K2 accuracy vs SVD.
All 2,160 exact integer minors were nonzero. All 19,440 weighted residuals matched tails within 7.11e−14. Equal M4/M5 tails yielded different CE on 60/60.
Fresh unlabeled calibration had zero identical full inputs in train/dev/test. All 64 lookup symbols recur. M5 folds sequential readout updates into the native weights.
C11 -O3 median ms/pair including alignment for Linear / SVD / M5 / wide were 0.4877435 / 0.550703 / 4.652794 / 0.554727.
Native vs wide inference was 0.763712 vs 0.872214 ms/1,024. L2/3/4 saved 21.416/9.148/6.925% time and 38.372/22.000/15.421% dense FLOPs.
Release + ASan/UBSan passed 4,320 merges, max absolute error 4.20e−13 or less, zero label changes. Raw-pair midpoint parameter error ≤7.21e−14.
100% kills on 46/46 source and 73/73 result mutants. All 76/76 audit guard deletions detected. Three isolated byte-identical replays.
CPU only, peak RSS 79,632 KiB including builds. WEIGHTS=0. Clean Git, no remotes, pushes, PRs or Lean builds.
`sha256sum -c SHA256SUMS` passed. Manifest SHA-256 `55e373ae5ca7b7a0b54a96faaca545da032d3427cf9a29e94562f39fb533b714`.
