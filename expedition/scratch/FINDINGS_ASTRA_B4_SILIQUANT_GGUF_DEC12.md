# SiliQuant GGUF v3 · CPU verification
[PR #153](https://github.com/Moissanite-Labs/siliquant/pull/153) · `b10bbfc0c3c03eb64b3d05238104b481947bf934` · `feat/gguf-pcwsc-bridge`
GGUF v3 round trip matched gguf 0.19.0 byte for byte, 672 bytes, SHA-256 `14fcbed128ee9ac38020ebb503e33876fda97e817d317ecbfb8ca16f8df65d71`.
Q4_K 144 B/256, Q4_0 18 B/32, Q8_0 34 B/32, 32 B alignment. Zero FP32 byte mismatches vs llama.cpp b13171, including 8,192 PC-WSC blocks also checked against gguf. Q4_0/Q8_0 also matched 4,152 reference blocks each.
Python and C11 Q4_K packed bytes matched. A synthetic one-layer Llama ran on llama.cpp CPU. Real checkpoints and Ollama were untested.
1024 × 1024, seed 20261212, 4.50 bpw. Hₐ = H + 0.15 tr(H) I/K. Gaussian κ = 4.3834, spiked Wishart κ = 10,000 with heavy-tailed weights.
Loss is tr(ΔW Hₐ ΔWᵀ)/tr(W Hₐ Wᵀ). F and worst row are unsquared relative norms. C11 single-thread pack/decode medians exclude calibration.

| Layer | Codec | Loss | F | Worst row | Mparams/s pack / decode | Packed MB/s pack / decode |
|---|---|---:|---:|---:|---:|---:|
| gaussian | RTN Q4_K | 0.006143577 | 0.078385820 | 0.085366226 | 205.03 / 1912.99 | 115.33 / 1076.06 |
| gaussian | PC-WSC Q4_K | 0.004860221 | 0.071480589 | 0.078338298 | 7.92 / 1633.57 | 4.46 / 918.88 |
| gaussian | SQ4_E8Y | 0.006330892 | 0.079600532 | 0.088237252 | 2.28 / 466.31 | 1.28 / 262.30 |
| gaussian | PRQ | 0.005992490 | 0.077420078 | 0.081892381 | 4.19 / 611.56 | 2.36 / 344.00 |
| gaussian | E2M1→E4M3 | 0.008339462 | 0.091311749 | 0.096614178 | 4.44 / 379.98 | 2.50 / 213.74 |
| spiked | RTN Q4_K | 0.010894201 | 0.103460853 | 0.151285413 | 216.96 / 2230.57 | 122.04 / 1254.70 |
| spiked | PC-WSC Q4_K | 0.003869047 | 0.103932809 | 0.143295583 | 7.93 / 2134.87 | 4.46 / 1200.86 |
| spiked | SQ4_E8Y | 0.006306859 | 0.079289440 | 0.089649700 | 2.39 / 546.55 | 1.34 / 307.43 |
| spiked | PRQ | 0.011676597 | 0.105587167 | 0.162023335 | 4.71 / 581.17 | 2.65 / 326.91 |
| spiked | E2M1→E4M3 | 0.010700374 | 0.102894907 | 0.121198060 | 4.59 / 381.18 | 2.58 / 214.41 |

PC-WSC cut loss vs RTN by 20.89% and 64.49%, with 66.8 and 61.1 ms setup. Spiked loss reduction was 153.14% of E8Y’s. E8Y won spiked F and worst row. PRQ beat RTN only on Gaussian.
Spiked loss fell 63.40% at 4096 × 1024 and 65.06% at 4096 × 4096. Two runs matched all 30 hashes and distortion triples. Peak benchmark RSS 372,876 KiB.
E2M1→E4M3 passed 16/16 patterns including ±0 at 0 ULP and 65,536/65,536 packed words. Five operations emulated on CPU.
PASS in -I -B, -I -O -B and -I -B -W error, including 31 package tests with optional checks. Legacy tests used synthetic KV data and 0600 fixture copies where required.
PASS C11 -O3 -Wall -Wextra -Werror and ASan/UBSan. PASS aletheia audit-check --safety-scan on package and 24 PR files, 0 secrets, 0 host paths, 0 bytecode files, WEIGHTS=0.
GitHub checks passed 10/10 on the PR head, including CodeQL with zero new alerts.
