## Source audit

I used the depth-one [Aurel tree](https://github.com/WissiW/aurel/tree/2b9d852e83f026798c3397abb9b5dd516ca55122), MIT, copyright 2026 Wissam Gaaloul (WissiW). The full notice is in `deliverable/LICENSE.aurel`. The CPU verifier replayed the records, checked move legality, paired openings, counts and scores, and checked the weight digest. This verifies the logs. It cannot authenticate the clocks, executables or search settings. The solver-off set scored 91/22/87, 51.00% [47.892,54.108]. See `verify.log` and `q8.log`.

| Object | SHA-256 |
|---|---|
| Main match | 56df43c8ed1f8499121115f24af1023a8513274c997935775511579a20fcb3dc |
| Verifier | 41ec311518bc23eeb92db8f5a3b836db758942982de2a61251c81019c0a9d5a1 |
| carbon_tc.cuh | 630f73ab71afd83386ec9673c224595a49a0f41213c5eb02bf5714a8261de483 |
| Qwen Instruct checkpoint | dd924a11b4c220f385b51ffa522daea7c9f3d850e31b162bb5661df483c6d3ee |
| Dory v4 checkpoint | 58042494b1ed744d2aa2bf0e50cb095127e6d30e18afe3cb06068e13ecdfccee |

### Where the three products go

Under `crates/aurel`, see `ray.cu:268-295` and `carbon_tc.cuh:51-128`. For x with binary exponent e in the normal half range, h = RN16(x) rounds to an 11-bit significand on a local grid of 2^(e−10). The second half is l = RN16(2^11 (x−float(h))). This is a fixed shift of a rounded residual, with no shared exponent search. A and B each have two planes. For each 16-wide K tile the warp issues m16n8k16 row.col FP16 MMA with FP32 accumulators in the order HH into main, LH then HL into correction. One FMA adds correction times 2^−11 to main. LL times 2^−22 is omitted. For normal operands the omitted product is at most about 2^−22 relative to a single product. Residual rounding also costs order 2^−22 per operand. Subnormals and cancellation invalidate a uniform relative bound, and long MMA reductions introduce their own rounding.

One board occupies one 128-thread CTA. In the 64-row helper each warp owns 16 rows and walks N by eight, holding four main and four correction floats per lane. The shared operand stride is Kpad/2+4 words. The 74,752-byte packed weight slab uses one uint4 per lane per tile. Dynamic stages also reform transposed operands. TcMeta and work occupy 832 + 23,488 bytes. Four CTAs use 97,280 bytes and 16 warps. Cargo sets a four-block launch bound while the header fallback is three. This is a residency target, subject to spills. The README reports 31,161 to 51,945 visits per move, 46.75% to 50.75% across 400 games. More independent warps can hide stalls and more visits can help search. This comparison also changed arithmetic, fusion and layout. It cannot isolate the contribution of the fourth block.

### What is actually stored

The local parser `q8.py` follows `src/q8.rs` and `src/model.rs:170-230`. The header is CRBNQ8v9, H=22, R=8, loops=4, records=40. The exact accounting is 24 + 40×8 + 562×(2+32) = 19,452 bytes. Each block holds one little-endian binary16 scale and 32 signed bytes including padding. Decode multiplies in float. Scales span [0.0005950927734375, 0.07757568359375]. The zero mix record is implicit. The model uses FP32 and split half arithmetic after loading. 338 is the CUDA dispatch identifier at `ray.cu:541`. The actual state has 44 features and 44 slow-memory values per site.

In `src/kernel.rs:704-784,973-1059`, each directional scan writes a·tanh(projection) and keeps (1−a) times the previous ray state, a a sigmoid of a projection. Four axes in both senses share parameters by straight or diagonal family and by parity. Symmetric sums and products feed 56 odd and 72 even features projected to 22 each. Two separate row-normalised Gaussian Green matrices use lengths 0.7281494 and 2.3118744. The channel memory adds ψ(KᵀV/64 + mix), with FP64 dot accumulation in Rust. Tactical planes, orbit biases, quadrant pooling and a policy epilogue supply additional structure.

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
