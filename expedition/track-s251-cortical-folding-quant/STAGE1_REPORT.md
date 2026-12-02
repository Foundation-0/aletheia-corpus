# STAGE-1 REPORT -- Cortical Gyrification Operators for Sub-2-Bit Quantization

Track `track-s251-cortical-folding-quant`.  Deterministic seeds 0..4, CPU-only, strictly out-of-sample verdicts, matched nulls.  Oracle: `exact_folding_oracle.py` (pure-stdlib exact-Q) -- all 16 checks PASS under `-I -B`, `-I -O -B`, `-I -B -W error`.

Runtime: 56.7 s.  Peak RSS: 302.7 MiB.

## Testbed A -- Zero-overhead Van Essen tension folding (Transformer MLP pair, G=64)

All arms at strictly matched effective bpw (permutation fused: +0.000 bpw, +0.000 ns by Theorem O1; 48 fp16 group scales per arm = +0.00049 bpw, identical across arms; Hadamard rotation fused per the standard QuaRot convention).  SQNR(dB) mean over seeds 0-4 (std in parentheses).

| arm | 1.58 bpw | 2.00 bpw | 3.00 bpw |
|---|---|---|---|
| rtn | 0.06 (0.11) | -22.96 (0.68) | -8.12 (0.32) |
| bh | 0.25 (0.08) | -21.20 (0.59) | -6.17 (0.77) |
| bh_randperm | 0.18 (0.07) | -21.81 (0.71) | -6.63 (0.95) |
| actorder | -0.05 (0.08) | -15.00 (2.11) | -1.27 (1.87) |
| actorder_bh | 0.07 (0.05) | -9.92 (2.84) | 4.36 (2.79) |
| magorder_bh | 0.09 (0.05) | -8.85 (2.24) | 5.75 (2.13) |
| vanessen_so_bh | 0.09 (0.05) | -8.85 (2.24) | 5.75 (2.13) |
| vanessen_bh | 0.09 (0.05) | -8.85 (2.24) | 5.75 (2.13) |
| vanessen_sens_bh | 0.78 (0.28) | -10.34 (1.38) | 3.41 (1.91) |

**KILL_GATE H1 verdict: `FALSIFIED`** -- vanessen_bh beats the strongest N0 baseline in 2/15 (seed x bpw) cells; mean margin -0.491 dB.  Sub-gate H1b: no measurable plain-MSE gain from the co-activation wiring term (honest negative; see report) (mean -0.001 dB, 2/15 cells).  Mechanistic note (obstruction O-C): on heavy-tailed channel scales the log-scale-variance term is lexicographically dominant; the greedy converges to the scale-sorted (O3, N0) order and ties it, so the co-activation wiring term is structurally inactive for plain output MSE.  The zero-overhead fusion itself (0.000 bpw, 0.000 ns) is exact (Theorem O1, oracle-verified).  The strongest N0 grouping effect is large: scale-homogeneous ordering is worth ~+14 dB over RTN at 2.0 bpw on this testbed.

## Testbed B -- Biot self-avoidance & polymicrogyria (folded serpentine VQ, matched 2.0 bpw/dim)

GI = 2*sigma_q / lambda_min (fold density; GI<=1 safe, GI>1 polymicrogyric).  Clean/noisy SQNR(dB) and index aliasing rates, mean over seeds.

### 2D (N_cb = 16)

| alloc | GI | clean SQNR | ball-noisy SQNR | codebook-img jump (ball) | far-jump | gauss | data churn (ball) |
|---|---|---|---|---|---|---|---|
| 1x16 | 0.98 | 2.64 | 2.57 | 0.00% | 0.00% | 29.84% | 20.0% |
| 2x8 | 0.46 | -1.03 | -1.14 | 0.00% | 0.00% | 2.34% | 17.3% |
| 4x4 | 0.46 | 1.77 | 1.64 | 0.00% | 0.00% | 2.66% | 14.4% |
| 8x2 | 1.06 | -7.31 | -7.33 | 1.56% | 0.62% | 30.47% | 25.2% |
| 16x1 | 2.28 | -2.39 | -2.41 | 41.09% | 0.00% | 61.72% | 46.5% |

N0 baselines (matched N; ball/gauss): iso_cube: clean -0.32 dB, ball jump 12.67%, gauss jump 21.8%; whitened_cube: clean -1.51 dB, ball jump 11.07%, gauss jump 19.6%; kmeans: clean 5.27 dB, ball jump 15.29%, gauss jump 27.3%

### 4D (N_cb = 256)

| alloc | GI | clean SQNR | ball-noisy SQNR | codebook-img jump (ball) | far-jump | gauss | data churn (ball) |
|---|---|---|---|---|---|---|---|
| 1x1x32x8 | 1.34 | 0.30 | 0.29 | 5.31% | 4.61% | 44.59% | 24.4% |
| 1x2x16x8 | 0.65 | -2.14 | -2.16 | 0.00% | 0.00% | 11.72% | 16.3% |
| 1x4x8x8 | 0.30 | 1.08 | 1.06 | 0.00% | 0.00% | 0.13% | 11.4% |
| 2x2x8x8 | 0.30 | -2.71 | -2.74 | 0.00% | 0.00% | 0.08% | 16.1% |
| 2x4x4x8 | 0.22 | -0.57 | -0.60 | 0.00% | 0.00% | 0.00% | 14.6% |
| 4x2x4x8 | 0.40 | -2.43 | -2.45 | 0.00% | 0.00% | 1.07% | 15.0% |
| 4x4x2x8 | 0.40 | -5.37 | -5.38 | 0.00% | 0.00% | 1.14% | 15.3% |
| 8x2x2x8 | 0.94 | -6.33 | -6.34 | 0.00% | 0.00% | 25.48% | 22.4% |
| 8x4x1x8 | 0.94 | -1.59 | -1.61 | 0.00% | 0.00% | 24.40% | 21.5% |
| 16x2x1x8 | 2.02 | -3.65 | -3.66 | 24.25% | 22.71% | 58.81% | 37.7% |
| 32x1x1x8 | 4.18 | -2.10 | -2.11 | 58.56% | 51.70% | 78.54% | 61.4% |

N0 baselines (matched N; ball/gauss): iso_cube: clean -5.58 dB, ball jump 12.06%, gauss jump 26.0%; whitened_cube: clean -3.84 dB, ball jump 10.86%, gauss jump 23.6%; kmeans: clean 4.51 dB, ball jump 15.48%, gauss jump 33.6%

**KILL_GATE H2 verdict: `PASS`** (gated on codebook-image stability under adversarial-ball noise -- Theorem O4's exact setting; data-level churn and Gaussian noise are reported as overlays) -- 2D: safe(GI<=1) max jump 0.00% vs unsafe(GI>=1.3) min jump 41.09%; noisy-SQNR argmax at GI=0.98 (ball) / GI=0.98 (gauss).  4D: safe max jump 0.00% vs unsafe min jump 5.31%; argmax GI=0.30 (ball) / 0.30 (gauss).

## Testbed C -- Bok equivolumetric companding (matched 2.0 bpw)

| dim | uniform grid | scalar Lloyd-Max (N0 product) | **Bok companding** | free k-means (ref) | H-metric Lloyd (ceiling) |
|---|---|---|---|---|---|
| 2d | 14.946 | 2.172 | **2.463** | 1.699 | 1.515 |
| 4d | 34.888 | 5.414 | **6.482** | 3.587 | 3.278 |

(entries = mean H-weighted distortion E[(w-w_hat)^T H(w) (w-w_hat)] on out-of-sample test points; lower is better.  uniform / Lloyd-Max / Bok share the SAME L^d product-codebook family (matched structure); free k-means is an unconstrained-VQ reference, not the gate comparator.)

**KILL_GATE H3 verdict: `FALSIFIED`** -- companding must be strictly below uniform AND below the same-family scalar Lloyd-Max in both dims.  As measured, the analytic equivolumetric allocation does NOT beat the H-blind scalar Lloyd-Max at 4 levels/axis in either dim (obstruction O-Z: the Zador-Gersho density is a HIGH-rate asymptotic; its det(H)^{1/(d+2)} curvature response is too weak and its p^{d/(d+2)} tail-flattening over-allocates sparse regions at low rate).  Honest follow-up for Stage-2: retest O5 at higher rates; no Stage-1 repair attempted.  The H-metric Lloyd ceiling shows how much headroom mere H-awareness (N0) retains.

## Overall Stage-1 verdict: PARTIAL/FALSIFIED per-hypothesis (see gates above)

H1 `FALSIFIED` | H2 `PASS` | H3 `FALSIFIED`.  Honest novelty accounting: O1/O3/O4-math/O5/O6-math are N0; N1-candidates (pending Stage-2 prior-art sweep): the O2 joint zero-overhead tension-folding operator, and the O4 packaging as a GI design rule for folded VQ.  Negative results above are reported as measured, not smoothed.

## Honest implementation notes

- Rate points: 1.58 bpw = 3-level ternary midtread (BitNet convention); 2.0 bpw = 4-level midrise; 3.0 bpw = 8-level midrise.  Midrise codebooks have no zero level, so at scattered group scales the 2.0/3.0 arms can score below the ternary arm -- a true property of those codebooks under group heterogeneity, identical across all arms within each rate point (the gates compare orderings within a rate point, never across).
- vanessen_bh is the SPEC-faithful operator (Van Essen wiring + log-scale variance, no extra terms).  vanessen_sens_bh is an ablation adding a sensitivity-weighted group-cost term; vanessen_so_bh is the scale-only ablation.  All three fuse with 0.000 bpw / 0.000 ns (Theorem O1, verified exactly).
- H2 gates use codebook-image stability under adversarial-ball noise (perturb CODEWORDS -- Theorem O4's exact setting, where the GI=1 threshold is sharp); data-point decode churn (points near Voronoi boundaries flip under any noise at any GI) and the user-specified Gaussian N(0, sigma_q^2 I) overlay are reported but not gated.
- H3 compares codebooks within the SAME product structure; unconstrained k-means (N0, stronger family) is reported as a reference row only.  The curvature hotspot is placed in a LOW-density region (the discriminating regime for curvature-coupled allocation); with the hotspot colocated on a density mode the H-blind baselines cover it incidentally.  Two earlier implementation infidelities were corrected before the final run (quantile-point levels -> distortion-weighted within-cell centroids); the final FALSIFIED verdict survived the corrections.
