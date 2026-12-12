# Adaptive RoPE-DPCM KV cache
[PR #12](https://github.com/Moissanite-Labs/pc-wsc/pull/12) · `8345bd2652ff00735af4f10ba660718e6a38645e` · [GitHub CPU PASS](https://github.com/Moissanite-Labs/pc-wsc/actions/runs/49014370184)
Each cell lists 2 / 3 / 4-bit codes in order. All methods pay **2.3671875 / 3.3515625 / 4.3359375** sealed bpe (64×64, Q8 anchor, ranges, coefficient and scales).

| Measure | RTN | KIVI | Hadamard RTN | DPCM retaining bias | DPCM removing bias |
|---|---|---|---|---|---|
| Smooth rel L2 | 0.14543/0.04304/0.02062 | 0.09921/0.03367/0.01811 | 0.13165/0.04162/0.02066 | 0.03732/0.01659/0.01236 | 0.03388/0.01646/0.01232 |
| Mixed rel L2 | 0.16082/0.05606/0.02707 | 0.12572/0.04520/0.02336 | 0.15431/0.05423/0.02637 | 0.10219/0.03942/0.02104 | 0.09974/0.03882/0.02076 |
| White rel L2 | 0.72281/0.28186/0.13028 | 0.69836/0.27565/0.12845 | 0.71431/0.28106/0.13001 | 0.72281/0.28186/0.13028 | 0.72281/0.28186/0.13028 |
| Trained rel L2 | 0.37430/0.15113/0.06764 | 0.34909/0.14162/0.06415 | 0.35342/0.13884/0.06346 | 0.37140/0.14993/0.06690 | 0.37110/0.14956/0.06683 |
| Trained KL (µnat) | 1150.54/95.80/26.87 | 595.50/73.00/21.49 | 553.62/101.34/18.95 | 1134.94/95.67/27.25 | 1139.63/95.68/27.18 |
| Trained ΔPPL | +0.03972/-0.01468/+0.00456 | -0.00335/-0.00824/+0.00261 | +0.02536/+0.00094/+0.00490 | +0.04436/-0.01288/+0.00453 | +0.04493/-0.01253/+0.00495 |

Four-layer CPU byte LM, 96 steps in 2.46 s. Held-out PPL 19.71254 over 1,024 targets. Only past blocks compressed. Peak benchmark RSS 673.4 MiB.
Mean pre-RoPE key ρ by layer, four heads each (median −0.0207 across heads).
L0 −.0143/−.0311/−.0379/−.0222 · L1 −.0097/−.0232/−.0051/+.0010 · L2 −.1341/−.0135/−.0942/−.0073 · L3 −.1252/−.0112/−.0192/−.0336
**WIN** on smooth and mixed streams at all rates for output L2 and softmax KL vs both controls. First sampled ≥3 dB key gain vs RTN at AR ρ 0.76/0.72/0.72.
**OBSTRUCTION** on trained caches at all rates. DPCM L2 ran 4.17–6.31% above KIVI and 5.00–7.72% above Hadamard. White noise tied RTN exactly (α=0).
**Throughput OBSTRUCTION** from serial feedback and the adaptive RTN trial. Single-thread C11 timings below include fit and guard for adaptive.

| Method | Pack Mparams/s | Decode Mparams/s | Pack MB/s | Decode MB/s | Fused K Mparams/s |
|---|---|---|---|---|---|
| RTN | 218.277/215.929/215.712 | 1660.782/1562.124/1449.561 | 64.588/90.462/116.914 | 491.423/654.445/785.651 | 657.517/637.335/611.415 |
| KIVI | 206.154/207.526/202.052 | 1577.102/1494.763/1368.228 | 61.001/86.942/109.511 | 466.662/626.224/741.569 | 644.187/622.023/540.086 |
| DPCM α=.95 | 188.631/185.024/187.392 | 1088.299/1045.440/990.391 | 55.816/77.515/101.565 | 322.026/437.982/536.784 | 483.382/483.828/470.108 |
| Adaptive DPCM | 71.644/69.966/70.697 | 1093.406/1051.599/987.127 | 21.199/29.312/38.317 | 323.537/440.563/535.015 | 498.136/484.499/466.760 |

32/32 pytest PASS in each of `-I -B`, `-I -O -B`, `-I -B -W error`. Byte-exact parity, fused scores within 1e-6. Strict C11 -O3, ASan and UBSan PASS.
`aletheia audit-check --safety-scan .` PASS. Zero secrets, host paths, bare assertions or bytecode. WEIGHTS=0. CPU only.
[Full metrics, per-head ρ, crossover, training and timings](https://github.com/Moissanite-Labs/pc-wsc/tree/8345bd2652ff00735af4f10ba660718e6a38645e/studies/rope_dpcm/results)
