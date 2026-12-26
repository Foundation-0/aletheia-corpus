# LPI-357 Strike ML-2 · LPI-361 / 361b / 361c
**0/4 passed. No Stage 2 promotion.** The tests used cached weights with synthetic Gaussian probes. End-to-end model quality remains untested.
Seeds 101, 202, 303, 404, 505. Independent held-out draws for A and C pruning. Column-scrambled nulls scored separately for every gate. No smoothing of reported scores.
BF16 mmap slices, FP16 scales per 64 weights unless stated. Full snapshot IDs, offsets by row/column, slice hashes and per-seed measurements are in `results_ml2.json`.
## KG-ML2A · FALSIFIED
Inkling-2-Mini L0 mlp.gate 128×2304, F32 bias, sigmoid top-8. Top 16 singular directions, 256 probes per split. All paired figures below use W3/W4 order.
Protected drift fell 84.3367%/84.7192% vs RTN and 5.1220%/4.3462% vs random order. Calibration flips fell 5.7627%/10.7071% and 0%/1.1186% respectively (required 30% and 15%).
Held-out perpendicular Frobenius ratios were 1.015770/1.019252 and KL ratios 1.034205/1.038849 vs RTN. Scrambled guard flip rates were 0.95546875/0.73671875.
Live projection residual ≤8.12e−16. Final hinge norms were 0.03633709/0.01557930. Rounding broke exact cancellation.
## KG-ML2B · FALSIFIED
32 rows per seed. Prime widths 31/61/127/257 from Inkling gate and Gemma-4-E4B-it L0 q_proj. Native widths 2304/2560 plus Dory2.0-4B L1 up_proj 3072 and Gemma L0 down_proj 10240.
Unitary quadratic chirp on paired real rows, binary FWHT factors, one scale per prime or padded row. Zero QRD padding, max unitarity error 2.589e−14 or less. Haar reference used a random orthonormal frame.
Across 12 cases mean MSE gains vs identity were 8.4298%/7.3148% (required 20%). QRD/padded FWHT ratios were 1.238388/1.293380 (required ≤1), native alone 1.580428/1.582005.
## KG-ML2C · FALSIFIED
Gemma L0 q/o, L1 q/o, L2 q, leading 1024×1024 slices. W3 RMS-normalized stack, 128 probes. Worst adjacent error amplification beat all 0°/90°/60° controls in 1/5 seeds at 67° and 0/5 at golden (required 4/5).
Random-angle mean worst amplification 1.397184. Separate 2:4 SIMP p=1→3 with Helmholtz increased held-out MSE 7.4932% vs magnitude (0/5 wins, required 10% reduction).
## KG-ML2D · FALSIFIED
Dory L1/3/6 up[:1024,:] and down[:,:1024], hidden 3072. Squared ReLU residual RMS stack. Dense W4 and W3+sign both 4.25 bits/weight.
Normalized mean shifts were 0.05025233 single, 0.05983317 unpaired and 0.07475616 bilateral. Bilateral increased shift 48.7616% vs single and won 0/5 vs unpaired (required 25% cut and 4/5).
Paired mean/third-moment sign balancing left nonzero net RMS 0.00036788/0.00380208/0.01373659 by layer. Relative output drift increased 28.1629% vs single.
## R4 and Moissanite-Labs/quant
CPU only, CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1, [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3. Zero bare asserts or stderr. Byte comparison passed for JSON and stdout.
`-I -B`, `-I -O -B`, `-I -B -W error` took 12.714/13.022/13.024 s and peaked at 306.098/306.473/306.109 MiB. `r4.json` records timings separately, including quantizer and transform latency.
JSON SHA-256 `30e355455e1da2b865b190c9b32377f59281bd9c71cb1587157f040744d2db8f`
stdout SHA-256 `c1232f49e8decab487c01add7fa034435b32c9ccc660cf386425202c4e378842`
Recommend a benchmark-only PR with per-bit top-8 flip tests, native-width padding/bit accounting, exact 2:4 mask checks and post-rounding moment residuals. Keep all four operators out of production defaults.
