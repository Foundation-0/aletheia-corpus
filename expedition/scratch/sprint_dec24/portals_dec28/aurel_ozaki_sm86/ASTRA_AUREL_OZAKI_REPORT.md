# Astra Aurel | SM 86 decision | 28 December 2026

**No release.** Retain the chunked three-product kernel as a precision reference. The [audit package](deliverable/README.md) contains measurements, independent source and replay checks. No PR opened.

Aurel HEAD `2b9d852e83f026798c3397abb9b5dd516ca55122` · q8 SHA-256 `a4c566ff5e87becccba6cb5a5d852366d7f3c92b87c614cd58f4ff2b1c272527`

CPU replay verified 962W/124D/914L over 2,000 games, **51.20%**, paired 95% CI [50.051,52.349]%. The artifact uses 44 state features, rank-8 rays and two parameter sets over four steps.

| Gate | Decision | Measured evidence |
|---|---|---|
| K-A1 | Absolute pass, combined fail | Oz3 worst relative L2 3.867509e-7. Heavy TF32/Oz3 error >771× at M≥8 (16/16), >100× at M1 in 0/4. Long reduction worst 1.978898e-5. |
| K-A2 | Fail | M≥64 joint wins 0/16 each. Median Oz2/Oz3 time vs SGEMM 1.905×/2.593× and GFLOP/J 0.540×/0.399×. At M1 time 2.286×/3.561×. |
| K-A3 | Fail | Tail adds 7.4592% projection bytes and 8.0403% time. PPL misses 8.64. Heavy output L2 0.0633724 → 0.0622458. Dory settled M1 81.3231 → 93.5539 µs. |
| B | Dense wins | Three-seed accuracy at 19,620 B wave / 19,588 B MLP. Damped 80.1463%, dense 92.1519%, undamped 80.1219%, permuted 57.9302%. |

| Qwen 4,096 targets | PPL | KL | Median µs | tok/J |
|---|---|---|---|---|
| LUT-4 | 8.7214247 | 0.06644847 | 7574.85 | 1.6722 |
| LUT-4 + residual | 8.7385218 | 0.06421536 | 8183.89 | 1.5539 |
| LUT-4 + norm control | 8.7346706 | 0.06423786 | 8193.42 | 1.5477 |
| NF4 | 8.6431492 | 0.07352649 | 7689.60 | 1.6270 |

| RTX 3080 Laptop 8 GiB | s | nvml_avg_power_w | energy_j | Peak MiB |
|---|---|---|---|---|
| Synthetic 280 cells | 125.820 | 77.892 | 9800.312 | 1316.9375 |
| Qwen transfer | 67.742 | 74.010 | 5013.598 | 3656.9375 |
| Dory v4 | 10.467 | 62.513 | 654.335 | 1308.9375 |
| Qwen real GEMM | 19.957 | 63.022 | 1257.710 | 3296.9375 |
| Context replay | 53.031 | 71.052 | 3767.982 | 3656.9375 |
| Settling check | 62.958 | 77.153 | 4857.351 | 1308.9375 |

NVML samples cover the board, including setup in this table. Rates use timed windows. Short readings lag. Qwen replays one cached position. All runs exited at 0 torch bytes and 1.0625 MiB used. Final idle 2 MiB, 0%.
[Tables](deliverable/RESULTS.md) · [Full grid](deliverable/bench.csv) · [Manifest](deliverable/SHA256SUMS) SHA-256 `3f0b9aa234c877444813b1b5f504c807ca40f2b74454fc5f5a5304fbbed30019` · 29/29 · R4 identical · apros 0/0.

## Source audit

I used the depth-one [Aurel tree](https://github.com/WissiW/aurel/tree/2b9d852e83f026798c3397abb9b5dd516ca55122), MIT, copyright 2026 Wissam Gaaloul (WissiW). The full notice is in `deliverable/LICENSE.aurel`. The CPU verifier replayed the records, checked move legality, paired openings, counts and scores, and checked the weight digest. This verifies the logs. It cannot authenticate the clocks, executables or search settings. The solver-off set scored 91/22/87, 51.00% [47.892,54.108]. See `verify.log` and `q8.log`.

| Object | SHA-256 |
|---|---|
| Main match | 56df43c8ed1f8499121115f24af1023a8513274c997935775511579a20fcb3dc |
| Verifier | 41ec311518bc23eeb92db8f5a3b836db758942982de2a61251c81019c0a9d5a1 |
| carbon_tc.cuh | 630f73ab71afd83386ec9673c224595a49a0f41213c5eb02bf5714a8261de483 |
| Qwen Instruct checkpoint | dd924a11b4c220f385b51ffa522daea7c9f3d850e31b162bb5661df483c6d3ee |
| Dory v4 checkpoint | 58042494b1ed744d2aa2bf0e50cb095127e6d30e18afe3cb06068e13ecdfccee |
| Qwen tokenizer | c0382117ea329cdf097041132f6d735924b697924d6f6fc3945713e96ce87539 |
| Dory config | 90c3845241ff3cbeeee0888bded6aae735b53e53e3814bae9eed420a1f3d5345 |
| Dory original first shard | 70f5fb2adc2f8669d6911e2c8c0cc727cd71d9de1add331210d93b37776a04d5 |

### Where the three products go

Under `crates/aurel`, see `ray.cu:268-295` and `carbon_tc.cuh:51-128`. For x with binary exponent e in the normal half range, h = RN16(x) rounds to an 11-bit significand on a local grid of 2^(e−10). The second half is l = RN16(2^11 (x−float(h))). This is a fixed shift of a rounded residual, with no shared exponent search. A and B each have two planes. For each 16-wide K tile the warp issues m16n8k16 row.col FP16 MMA with FP32 accumulators in the order HH into main, LH then HL into correction. One FMA adds correction times 2^−11 to main. LL times 2^−22 is omitted. For normal operands the omitted product is at most about 2^−22 relative to a single product. Residual rounding also costs order 2^−22 per operand. Subnormals and cancellation invalidate a uniform relative bound, and long MMA reductions introduce their own rounding.

One board occupies one 128-thread CTA. In the 64-row helper each warp owns 16 rows and walks N by eight, holding four main and four correction floats per lane. The shared operand stride is Kpad/2+4 words. The 74,752-byte packed weight slab uses one uint4 per lane per tile. Dynamic stages also reform transposed operands. TcMeta and work occupy 832 + 23,488 bytes. Four CTAs use 97,280 bytes and 16 warps. Cargo sets a four-block launch bound while the header fallback is three. This is a residency target, subject to spills. The README reports 31,161 to 51,945 visits per move, 46.75% to 50.75% across 400 games. More independent warps can hide stalls and more visits can help search. This comparison also changed arithmetic, fusion and layout. It cannot isolate the contribution of the fourth block.

### What is actually stored

The local parser `q8.py` follows `src/q8.rs` and `src/model.rs:170-230`. The header is CRBNQ8v9, H=22, R=8, loops=4, records=40. The exact accounting is 24 + 40×8 + 562×(2+32) = 19,452 bytes. Each block holds one little-endian binary16 scale and 32 signed bytes including padding. Decode multiplies in float. Scales span [0.0005950927734375, 0.07757568359375]. The zero mix record is implicit. The model uses FP32 and split half arithmetic after loading. 338 is the CUDA dispatch identifier at `ray.cu:541`. The actual state has 44 features and 44 slow-memory values per site.

In `src/kernel.rs:704-784,973-1059`, each directional scan writes a·tanh(projection) and keeps (1−a) times the previous ray state, where a is the sigmoid of a projection. Four axes in both senses share parameters by straight or diagonal family and by parity. Symmetric sums and products feed 56 odd and 72 even features projected to 22 each. Two separate row-normalised Gaussian Green matrices use lengths 0.7281494 and 2.3118744. The channel memory adds ψ(KᵀV/64 + mix), with FP64 dot accumulation in Rust. Tactical planes, orbit biases, quadrant pooling and a policy epilogue supply additional structure.

Let z be source + ray + regional injection + φψ + memory readout. The bounded target is z/√(1+z²). Then ψ′=(1−α−γ)ψ + α target + γ slow, and slow′=(1−β)slow + βψ′. Ray and relaxation parameters switch at step 2, so steps 0/1 and 2/3 form two tied pairs. The 44-channel means of α, β, γ are (0.543399,0.179137,0.098498) then (0.527716,0.164703,0.099770). Full values are in the log. The README's four untied rank-12 operators and per-channel scale breakdown disagree with the artifact.

Sharing along lines, bounded nonlinear targets and tactical inputs offer a plausible way to reuse parameters without a separate MLP or LayerNorm. The 36,547,114-byte pattern file is about 1,879 times the learned payload. This ratio excludes code, expanded tensors, transposition tables and search. The match confounds the evaluator with training, PUCT and exact endgames. It cannot establish why omitting either layer helped.

### Optional upstream fixes

Reconcile the public shape and byte table with a test that reads the 40 record headers. Guard the host splitter against finite values outside half range. For example, 65536 rounds to infinity, then the residual rounds to negative infinity. The Q8 decoder checks finite scales but a scale of 1024 and signed code 64 already reach that value. Reject nonfinite packed planes or fall back to FP32. The sealed file's largest scale times 128 is below 10, so this example concerns other inputs. The device splitter also type-puns half2 through a uint32_t pointer. Use a bit copy as in the host packer. No upstream action taken.

## Operator comparison

The local [Graph-Depth record](https://github.com/Moissanite-Labs/weft-loom/pull/87) at f3e3e3f7e5975231f538f453c5568de02bf28767 uses deterministic typed frontiers. In `unified_graph_engine/memory.py:75-105`, shortest uses BFS, compose follows positive edges for a given relation sequence and keeps a witness per endpoint. Boolean reachability, explicit facts and path certificates differ from signed superposition, which can cancel evidence. Both advance local messages and depend on depth. One ray scan can traverse more than one adjacent square.

The SpinorFlow description in the local guided expansion note uses constrained S²/S³ dynamics. BAOAB splits half kick, half drift, dissipative or stochastic velocity update, half drift, half kick. Damping contracts phase volume. Only the conservative substeps have the usual symplectic interpretation. The supplied simultaneous recurrence shares a two-state representation and decay, without a split integrator, sphere constraint, or guaranteed conservative force. I found no BAOAB implementation in the inspected HoloSphere checkout. This comparison concerns the stated operator, with no claim that the repositories implement the same update.

Directional prefix recurrences cost O(Nr) for a fixed number of directions. Channel factors cost O(NCr) per step. Dense attention uses O(N²) token pairs. The separate Gaussian preprocessing in Aurel and the explicit 64-square matrix in this pilot both have dense spatial work. The pilot tests the inductive bias, with no linear-time speed claim.

## Baseline lineage

I used local receipts for [kernels 78](https://github.com/Moissanite-Labs/kernels/pull/78) at 0870bb1cdbc4f284d4e9d18016b77212db2bb2bf. The released pair-table and rotation sources match the earlier chunk experiment byte for byte. Its prior Dory run reported 21.016333 PPL, KL 0.051950, 36.885 tok/s against custom NF4 at 21.205797, 0.060461, 24.710. Layer 1 down is 3072×12288. The two 2560 shapes are requested stress tests.

The 8.721425 figure instead belongs to [kernels 69](https://github.com/Moissanite-Labs/kernels/pull/69), bb632d68558014b473de08739d5ac84ce7bb77b8. That study used 196 Qwen2.5-1.5B-Instruct projections, including 1536×8960 down, and NF4 at 8.643149. Its synthetic grid used 4096×4096 and both orientations of 4096 by 11008 and 14336. This study holds the Qwen fixture fixed.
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
