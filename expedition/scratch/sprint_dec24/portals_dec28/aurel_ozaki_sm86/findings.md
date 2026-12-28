## SM 86 evidence and controls

Driver 615.78.08, CUDA headers 13.4, PyTorch 2.15.0+cu132. The GPU guard denied admission while Lean was active. All GPU jobs waited for admission with the requested limits. In the two compile jobs the original monitor counted driver reservation and rejected the idle reading of 299.3125 MiB. Both compiles produced objects and logged zero torch allocation. The idle receipts show 2 MiB used and 299 MiB reserved after rounding. The NVML v2 check separated 298.25 MiB reserved from 1.0625 MiB allocated. All benchmark processes used v2. Device caps, allocator high-water marks and 20 ms polling constrain peak use. Sampling alone could miss short transients.

| Kernel | Target | Registers / thread | Shared B | Stack B | Spill stores / loads B | Blocks / SM |
|---|---|---|---|---|---|---|
| Upstream v9 | 86 | 128 | 24320 | 1248 | 224 / 240 | 4 target |
| Upstream v9 | 120 | 128 | 24320 | 1120 | 0 / 0 | 4 target |
| Oz2 | 86 | 38 | 0 | 0 | 0 / 0 | 12 |
| Oz3 | 86 | 40 | 0 | 0 | 0 / 0 | 12 |
| Oz3Long | 86 | 42 | 0 | 0 | 0 / 0 | 10 |

The first two rows come from cross-compiling ray.cu with the Cargo bound. Only SM 86 ran on silicon. Upstream four blocks would use 65,536 registers. The local projection blocks use no shared staging. CUDA predicts 100%, 100% and 83.33% warp occupancy for the three local kernels. Runtime occupancy of opaque cuBLAS variants was unmeasured. The local implementation packs B once and includes splitting A per call. The two-product variant retains LH, discarding HL. Main sums reset every 64 K values except in Oz3Long. The long control reproduces the arithmetic ordering, without reproducing the entire fused board evaluator.

At M64, N1536, K8960 heavy, the longer-settled SGEMM/Oz2/Oz3 measurements were 399.443/568.940/785.481 µs and 55.258/38.725/28.056 useful GFLOP/J. At M256 these were 1096.672/2596.081/3484.214 µs and 80.454/33.987/25.296 GFLOP/J. The full tables include HGEMM, half-input FP32-output GemmEx, TF32, small batches, real activations, ULPs and energy. Ordered FP32 spacing through zero explains very large ULP distances for sign changes.

The quantisation test used a shared projection budget of 696,041,472 B before the 51,918,944 B residual. NF4 has the base budget. The equal-byte norm control stores FP16 corrections for largest-norm output channels. The candidate ranks rows by total squared residual. Both retain floor(N/50) rows and one int32 index per retained row. The measured 8.0403% latency increase is close to the threshold. The rate counts one graph step with a fixed 127-token prefix and reset position. The logical byte increase cannot establish physical DRAM traffic. Dory uses the real packed layer and original weights with Gaussian inputs. Its full-model perplexity was outside this test.

The linear pilot implements α=1, β=0.5 and γ=0.55 or 1.0. It trains four independent rank-12 factors per side. The explicit matrix includes every axial and diagonal site at distance d with normalised weight proportional to 0.25^(d−1). The target sums only the distance-two ring of a king graph. The typed reference recovered every entry of that mask via both composition and BFS on 420 arcs. HoloSphere at 7d5ab7fd6ae7256a3b35f9906163f187cc6fcf23 checks unit S³ quaternions in holosphere/e2e_engine.py. The linear update has neither that invariant nor a discrete witness.

## SOP-27 recursive checks

T1 fixes confounds, T2 tests competing explanations, T3 states the regime and T4 gives a falsifiable prediction. Causes without an isolating control remain hypotheses.

| Finding | T1 | T2 | T3 | T4 |
|---|---|---|---|---|
| Shipped dimensions disagree | Pin model and decoder together | Header and tensor dimensions independently give R=8. Dispatch selects 338. | v9 only | A genuinely untied export must supply four independent parameter banks. |
| Four blocks and spills | Same source, launch bound and compiler | Register budget fits exactly, yet SM 86 spills. A target alone cannot predict speed. | ptxas for both targets, visits from upstream | Compare bounds 3 and 4 on identical boards and clocks. Reject a spill explanation if traffic and speed stay unchanged. |
| Three products lose precision on long sums | Same split, inputs and tile shape | Resetting only the main sum restores precision. The effect survives zero low planes on Qwen. | Long worst 1.98e-5 vs 3.87e-7 chunked | Sweep chunk lengths 16 to K. A flat error curve would challenge accumulated rounding as the cause. |
| TF32 gain disappears | Same cuBLAS request and FP64 target | TF32 and SGEMM have identical L2 at all eight M1 cells. Dispatch remains untraced. Actual half inputs yield zero tails. | Synthetic M≥8 differs from M1 and Qwen | Trace the selected kernels or force rounded TF32 operands. A persistent M1 tie on unrounded FP32 inputs would challenge the dispatch hypothesis if tensor instructions were confirmed. |
| High occupancy loses speed and energy | Same operands and useful FLOPs, weight packing excluded | A split launch, repeated tile loads and multiple MMA products remain. Long power settling preserves losses. | All 16 large cells and 8 decode cells | Compare pre-split A and a shared B tile separately. If neither helps, reject staging as the dominant cost. |
| Heavy error below Gaussian | Same seed and RMS, rescale after spikes | Spikes concentrate denominator energy. Top rows benefit more from norm selection, 0.04134 vs 0.04909. | Synthetic relative L2 only | Normalise each row before scoring to test whether energy concentration explains the ranking. |
| Better KL, worse PPL | Exact FP16, LUT and NF4 reproduction | KL weights all teacher outcomes, loss uses the observed label. Tail KL falls in 8/8 contexts, target loss rises in 5/8. Mean changes −0.002233 and +0.001958 nats. | Eight fixed contexts. No population claim. | Test a disjoint corpus with paired intervals. A universal PPL benefit already fails here. |
| Sparse overhead and cold power | Equal bytes for norm and error ranks | Qwen shows similar latency for both. Dory settling changes M1 base power from 52.61 to 79.84 W. Launch and conversions remain. | Dory settled penalties 15.04% and 10.77% at M1/8 | Fuse correction into the epilogue. If the penalty persists, launch cost alone cannot explain it. |
| Damping nearly ties, dense wins | Identical fields, batches, optimiser and almost equal bytes | With v₀=0 four simultaneous steps span only I,G,G². Even per-site coefficients cap Gaussian sign agreement at 80.80224%. Damping changes coefficients within this span. | Linear pilot only. Mean damping gain 0.0244 pp, BCE slightly worse. | Higher rank alone cannot exceed the population bound. Extra spatial bases or nonlinear gates can change it. |
| Permutation remains above chance | Conjugation preserves the spectrum | A permuted ray still covers some true neighbours. The projected upper bounds are 58.73%, 58.24%, 58.76%. | Three fixed permutations yield 57.93% mean | Redraw a permutation per board to remove persistent site alignment and remeasure against a global-mean predictor. |

## Audit

The package is a negative research record. No upload or release. The stage contains text only, including the upstream MIT notice. Prior reference kernels are external inputs and their hashes are listed. The local reproduction paths remain outside the package. `audit.log` records manifest verification, strict prose checks, source parsing, the leak scan and three matching CPU replays. The three Python modes also reproduced the wave training byte for byte. GPU timing was measured separately, with no claim of bitwise timing parity. Match verification, compiler logs, guard wrappers and the upstream clone remain beside the report.
