# Wave 3T · SmolLM2-135M · 11 December 2026
[Report](../../astra-w3t-e8-2bpw-wall/README.md) · [All controls](../../astra-w3t-e8-2bpw-wall/ACCURACY.md) · [Native timing](../../astra-w3t-e8-2bpw-wall/native/RESULTS.md)
Repo `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3t-e8-2bpw-wall` at `07f8fbd8e45e63c20072d9c29f5e821d5a75b4f1`. Registration `92c553452c617b148f31d20f2e99dda365281ad0` preceded scoring.
CPU only, offline, zero downloads. Cal 3ad26b10, val 327bcc47, test 1d570a1d. 96 distinct windows with no shared 16-token spans. Each evaluation uses 4,064 labels.
| 210 projections | bpw | Linear / total B | Val PPL | Test PPL | Test A8 | Test teacher MSE |
|---|---:|---:|---:|---:|---:|---:|
| FP32 | 32 | 424673280 / 538060032 | 36.90742 | 37.89682 | — | 0 |
| Wave 3I H128 E15 G | 1.921875 | 25505280 / 138892032 | 170.97205 | 179.56604 | 181.11980 | 0.18247115 |
| Shifted E8 half-row | 2.046875 | 27164160 / 140550912 | 99.72676 | 109.84738 | 110.02601 | 0.13911081 |
| Group 64 | 2.25 | 29859840 / 143246592 | 99.18019 | 101.66531 | 102.26797 | 0.13048880 |
| **Group 64 distilled** | **2.25** | 29859840 / 143246592 | **82.01929** | **87.66564** | **87.98782** | 0.14393207 |
| Group 32 | 2.50 | 33177600 / 146564352 | 90.84771 | 98.94119 | 103.73875 | 0.12488849 |
| **Group 32 small step** | **2.50** | 33177600 / 146564352 | **76.05778** | **82.11654** | **83.24885** | 0.12724686 |
| Q2_K | 3.28125 | 43545600 / 156932352 | 9225.93239 | 9050.77761 | — | 1.79861645 |
All five new arms beat E15 and Q2_K in 32/32 windows on each split. Primary 2.25 bpw test ratio to E15 0.4882 [0.4454, 0.5349]. Best remains 2.17× FP32, above 55 PPL.
Equal-byte scalar LDLQ test PPL at the four rates was 352.25, 145.11, 125.89 and 128.71. At group 32 the larger calibration step regressed to 125.28 validation PPL.
Fixed-step nearest E15 weight SSE was 91.205% Voronoi, 0.258% radius, 8.537% missing orbits. Feedback cut validation activation MSE 2.729125 → 0.172232.
Down alone added 0.44514 validation nats, above the 0.39892 allowance for 55 PPL. Seven isolated families added 1.23649 nats plus 0.29659 joint interaction.
Shifting 256 magnitude patterns, 8-column feedback and calibration-only scale distillation improved PPL even where local MSE rose.
| C11 VNNI median linear / full tok/s | 1T | 4T | 8T |
|---|---:|---:|---:|
| H128 E15 G | 66.28 / 43.99 | 195.62 / 94.09 | 321.44 / 116.25 |
| Group 64 distilled | 231.58 / 80.80 | 552.89 / 145.44 | 528.94 / 123.56 |
| Group 32 small step | 213.75 / 80.18 | 466.10 / 131.31 | 525.94 / 126.65 |
| INT2 WS | 322.24 / 94.23 | 701.73 / 156.15 | 741.03 / 143.49 |
| Q2_K | 117.10 / 61.01 | 314.67 / 121.01 | 348.90 / 114.33 |
Seven shuffled rounds on a shared host. INT2 WS still led 8T. E15’s +1.762 ms linear gap included +1.732 ms dispatch and +0.028 ms conversion. Common head took 4.87–5.52 ms.
NumPy vs 1T/8T on eight streams and three tokens gave 0 mismatches, 0 ULP. ASan+UBSan clean. 28/28 mutants killed per mode. Three isolated audits identical.
Peak process RSS 1,436,352 KiB. No remote or tracked weights. All SHA256SUMS entries verified. Manifest SHA-256 `44cccd1dfdaca5a325a59578e2f951fa429736190f814d39ce8caeaf666bb3fd`.
