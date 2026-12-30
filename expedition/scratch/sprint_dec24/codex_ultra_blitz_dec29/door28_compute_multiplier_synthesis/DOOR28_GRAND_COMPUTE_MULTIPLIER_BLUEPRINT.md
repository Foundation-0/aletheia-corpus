# Door 28 · A tied octonion language model with contractive quaternion memory

29 December 2026 · Requests 3, 50 and 57 · **CPU verified, device performance unmeasured**

**Start with the packed decode experiment. Keep direct Zorn in the race.** For one 4096 × 4096 projection, the implementation stores 1,114,656 bytes including scales, signs and its lookup table, versus 33,554,432 bytes in dense FP16. That is **30.103×** smaller. Both 21-product and 32-product kernels use precisely this format. A win by the direct formula would keep the compression and retire the 21-product schedule for that cell.

For large prefill, use the dense library as the default challenger to beat. At the historical laptop calibration, the scalar packed Z21 kernel needs 23.08 effective TFLOP/s to catch a saturated 33.722 TFLOP/s dense kernel. The same laptop sustained 17.14 TFLOP/s on an easier FP32 FMA stream. The alternative worth testing there is 21 batched matrix products with transforms shared across rows. All these rates are conditional. **No Door 28 GPU, Metal, tokens/s or joules result has been measured.** The roofline predicts where to spend a hardware slot. Only paired device measurements decide a win.

[Exact CPU receipt](verification/exact.json) · [Roofline grid](verification/roofline.json) · [Upstream receipts](verification/upstream.json) · [RTX protocol and launch](PREREG_DOOR28.md) · [M1 Max handoff](M1_MAX_HANDOFF_SPEC.md) · [Replay](verify.sh)

## What runs together

```text
byte IDs → shared embedding → residual stream
  ┌─ RMSNorm → Z21 q, v, read projections  +  dense α gate
  │             q → per-head whitening → normalize → multiply by α
  │             v → injection
  │             ordered quaternion affine scan or single cached update
  │             → position scaling × sigmoid(read) → Z21 out
  └─ add each bank output to the residual
  ┌─ RMSNorm → Z21 up → split → SiLU(gate) × value → Z21 down
  └─ residual add
repeat → RMSNorm → transpose of shared byte table → next-byte logits

training    FP32/64 tied weights → scheduled bank birth → optimize old and new groups
inference   freeze metric → signed block rotation → pack LUT4 → optional scale fit
            on CUDA, activation rotation → fused unpack + product + reduction
```

[Door28LM](door28_lm.py) is a runnable two-layer causal model. [BraidedBlock](braided_stack.py) separates memory heads from the residual width. [SchemeLinear](z21_octonion_linear.py) implements Z21, O24, F20, F21T and O28T. [The kernel](triton_z21_block_gemm.py) specializes Z21 and its direct control. The uncompressed training path uses differentiable batched products. Packing snapshots inference weights. The default block implementation is portable PyTorch. The LM selects the local Door 26 scan by default, with a byte-identical [snapshot](door26_scan_snapshot.py) if the tree is absent. Use `backend="torch"` on hosts without Triton.

A minimal CPU session from this directory uses the Python environment in the preregistration.

```python
import torch
from door28_lm import Door28LM

torch.set_num_threads(1)
model = Door28LM()
ids = torch.tensor([list(b"left products, ordered memory")])
opt = torch.optim.AdamW(model.parameters(), lr=0.003, betas=(0.9, 0.95))
loss = model.loss(ids)
loss.backward()
opt.step()
opt.zero_grad(set_to_none=True)
before = model.loss(ids).detach()
model.grow(opt, heads=128)
torch.testing.assert_close(model.loss(ids).detach(), before, rtol=0, atol=0)
packed = model.pack()
with torch.no_grad():
    prefix, cache = packed.prefill(ids[:, :-1])
    next_logits, cache = packed.step(ids[:, -1], cache)
```

This example is a wiring check. Real growth must continue training after birth. Reset caches after model changes or at document boundaries. Keep the residuals, metric and recurrent state in FP32 or FP64. Disable autocast around the block. CUDA scan uses FP32. Switch packed models with `.to(device)`. Quantized buffers retain their storage dtypes. Only projections with K divisible by 512 and N divisible by 8 are packable. The raw layer needs multiples of 8. Keep an unmatched fringe dense or explicitly account for padding.

## Evidence audit

The [extractor](source_receipts.py) reads original JSON, checks the board, recomputes growth differences and throughput ratios, and records SHA-256 pins. Paths below are relative to this directory. These measurements came from other experiments.

| Source | Verified observation | Consequence |
|---|---|---|
| [Door 8B](../../portals_dec29_gln_pnp/shtuka_legs_door/door8b_shtuka_reversible_gpu/PREREG_DOOR8B_STAGE1.md) | 576/576 at L=1024 on binary tetrahedral 2T in three seeds. Separate speed task at width 32 and 32 rows gave 8.086–8.321× over dense residual + RMSNorm, with L/4 active events. | The speed control was not attention. Genuine S₄ has nine involutions, 2T has one. Do not transfer the accuracy claim. |
| [Door 23 GPU](../../portals_dec29_gln_pnp/shtuka_legs_door/door23_shtuka_stage2_real_lm_mqar/gpu/STAGE1_VERDICT.json) | Overall KILL. KG-1 and KG-5 passed. KG-2, 3 and 4 failed. Differential beat freeze and single cosine in all seeds, which was the growth gate. | Carry the birth mechanism into a fresh test. Differences vs full scratch are informative secondary comparisons. |
| [Door 26 GPU](../../portals_dec29_gln_pnp/shtuka_legs_door/door26_csp1_fused_triton/gpu/STAGE1_VERDICT.json) | Later device receipt supersedes CPU-only status for that experiment. KG-1, 2 and 5 passed. KG-3 and 4 failed. Pure got 23, 28 and 25 of 576 genuine S₄ words at L=1024. | The speed result survived its designated gate. There is no matched-quality win. |
| [LFM3 study](../../gpu_strike18_lfm3_deconv/deliverable/README.md) and [Strike 21](../../gpu_strike21_lfm3_breakthrough/ASTRA_GPU_STRIKE21_REPORT.md) | Signed H64, 16 Gaussian centroids, FP16 scales, disjoint calibration and readout control. Strike 18 selected S+R. The later study kept M2. | Transfer the codec primitives and validation controls. The tied model has different coordinates, activations and loss. |
| [Door 19](../../portals_dec29_gln_pnp/shtuka_legs_door/door19_eim1_bare_chip_signal/DOOR19_EIM1_BARE_CHIP_SIGNAL_REPORT.md) | Fixed-rate switching and pulse counts under explicit signaling assumptions. | Preserve as an independent link design. No factor on GPU joules. |

The [local shipping receipt](../../gpu_strike18_lfm3_deconv/SHIP_LFM3_DECONV_KERNELS_PR_RECEIPT.md) identifies **Moissanite-Labs/kernels #81**. It is distinct from siliquant #81. Inspection also covered the local silikernels and HoloSphere READMEs and CUDA layout, weft-c11-port, the weft-loom experiment index and publish worktrees. The concrete packing contract here comes from [lut4.py](../../gpu_strike21_lfm3_breakthrough/deliverable/lut4.py). No checkpoint import or published-runtime compatibility is asserted. HoloSphere's four-coordinate state layout is useful for mapping, with register usage measured separately for this kernel.

### Which multipliers survived controls

Door 23 used WikiText-2 byte validation, 9.0 seconds per arm, and a 3.6-second split. Negative bpb differences favor differential growth. All differential births recorded exactly zero loss and logit change.

| Seed | Δ bpb vs full scratch | Extra steps | Δ bpb vs freeze | Δ bpb vs single cosine |
|---|---:|---:|---:|---:|
| 2303 | −0.051243 | 75 | −0.035014 | −0.017669 |
| 2311 | −0.073868 | 82 | −0.047646 | −0.022524 |
| 2333 | −0.061697 | 76 | −0.039629 | −0.016782 |

Door 26 measured batch eight, FP32 full-model forward, cross entropy and backward without optimizer. Its Pure/RoPE ratios depend strongly on length. Whole-board energy uses sampled gross GPU watts. The diagonal control had higher throughput than Pure at every tested length.

| L | Pure tokens/s | RoPE tokens/s | Diagonal tokens/s | Pure/RoPE speed | Pure/RoPE tokens/J |
|---:|---:|---:|---:|---:|---:|
| 128 | 201,429 | 148,521 | 483,271 | 1.356 | 1.497 |
| 512 | 582,275 | 1,019,662 | 1,888,019 | 0.571 | 0.776 |
| 1024 | 1,256,519 | 765,038 | 2,286,037 | 1.642 | 1.561 |
| 2048 | 1,916,738 | 505,373 | 2,417,003 | 3.793 | 3.772 |

At L=1024 Pure lost 0.0758–0.1135 bpb against Diag, above the allowed 0.05. No fixed candidate cleared all nine language cells. These are the only measured scan-versus-attention ratios used here. They say nothing about Z21 versus cuBLAS. Do not multiply them by compression, a rank ratio or a training step advantage.

## Algebra, capacity and arithmetic

Let X have M = batch × positions rows and K = 8I columns. Let N = 8J, P = IJ = KN/64. Use a bias-free map with weights w[j,i,:] **on the left** and activation x[m,i,:] on the right. The output octet is the sum over i of the products. Every layer is real-linear in X for fixed weights. It has 8P parameters. A free dense map has 64P. Tying restricts the hypothesis class. An arbitrary trained dense matrix does not in general admit this representation.

In Zorn order (a,b,u₁,v₁,u₂,v₂,u₃,v₃), write the right operand as (c,d,x,y) with its vectors grouped for display. The direct product is

```text
(ac + u·y, bd + v·x, a x + d u − v×y, c v + b y + u×x)
```

Re-interleave the last vectors. This order gives 32 nonzero entries per 8 × 8 action, each a signed copy of a coefficient. Each coefficient occurs four times. The eight basis matrices have disjoint support and Frobenius norm 2. Thus a least-squares initializer for a free block A is w_l = ⟨A,L(e_l)⟩/4. Measure the discarded residual. As a warning, an isotropic zero-mean dense block retains only 8/64 of its expected squared energy under this orthogonal projection. The proper experiment trains tied weights from scratch or distills and evaluates the student. Do not advertise a drop-in conversion of LFM3.

For one input pair the [Door 25 witness](schemes_door25.json) gives W diag(1/d) ((Uᵀw) ⊙ (Vᵀx)). The same tensor can be evaluated by contracting the input-block index first. For each rank s multiply the M × I right-form matrix by the I × J transpose of the left-form matrix, then mix rank outputs with W/d. For fixed indices and output cotangent g, set t = Wᵀg / d. The two contributions are U(t ⊙ Vᵀx) and V(t ⊙ Uᵀw), summing over tokens for dw and outputs for dx. The verifier instead contracts an independently coded sparse tensor for these gradients.

| Name in JSON | Direct products | Scheme products | Left + right + output CSE additions | Extra nonunit coefficients / divisors |
|---|---:|---:|---:|---:|
| Z21 | 32 Zorn, 64 dense | 21 | 20 + 19 + 32 = 71 | 0 / 0 |
| F20 | 42 | 20 | 34 + 34 + 54 = 122 | 88 / 16 |
| F21T | 42 | 21 | 27 + 20 + 37 = 84 | 0 / 0 |
| O24 | 64 | 24 | 48 + 48 + 53 = 149 | 122 / 24 |
| O28T | 64 | 28 | 24 + 29 + 56 = 109 | 0 / 0 |

A subtraction costs one addition. Signs and copies are free in this table only. The Z21 schedule reduces 112 naive additions to 71. No shift or division is required by its transforms. **21 counts variable products, not ternary-valued weights.** It saves 64/21 = 3.048× versus a general dense implementation and 32/21 = 1.524× versus the sparse formula. Yet 21 + 71 = 92 operations exceed 32 + 24 = 56 for direct Zorn before block accumulation. The balanced cost depends on FMA opportunities, reuse and the issue mix.

Fano is the imaginary compact cross product in seven coordinates. A possible 7-channel branch replaces two linear forms by their antisymmetric interaction. Its direct form uses 42 products and 35 adds. Compare those 77 operations to F21T's 105 or F20's 142 plus constants. F20 has rational scaling with common denominator 24. The compact eight-coordinate product also needs a scalar dot and real-imaginary cross terms if assembled from Fano. Keep O24 as a separate witness and sensitivity control. No Fano or compact kernel speed is assumed. Neither split nor compact octonions are associative, so **none** of these products is the operator of the parallel prefix scan.

## LUT4 × Z21 decode contract

The transfer from SphereMap is a shared orthogonal mixing of **input blocks**. Applying an arbitrary 64-scalar transform across the eight components and then pretending the multiplication table is unchanged would generally break the map. For each group of 64 input octets draw D, a diagonal of ±1 shared by all components and output blocks. Set R = H₆₄D/8 with H the unnormalized Sylvester matrix. Apply R to each component stream of both weights and inputs. By bilinearity and RᵀR = I,

```text
Σ_t (Σ_i R[t,i] w_i) ⋆ (Σ_l R[t,l] x_l)
  = Σ_i,l (Rᵀ R)[i,l] (w_i ⋆ x_l) = Σ_i w_i ⋆ x_i .
```

This identity is exact before quantization and rounding. The normalized Hadamard is its own inverse, while the signed rotation inverts in reverse order. Reusing the same forward rotation on both operands is intentional.

1. **Offline pack.** Seed 28 generates I CPU sign bytes. Rotate weights in FP32. For each (j, group, component), divide the 64 values by RMS floored at 1e−20, bucketize at adjacent midpoint thresholds of the 16 fixed half centroids with ties assigned to the lower bucket, then fit gain s = (c·w′)/(c·c). Store s as FP16. A zero vector produces exactly zero scale. Reject nonfinite or overflowing scales. The study layout is a new format for tied weights.
2. **Addressing.** For zero-based j,i,c let b = jI+i. Read byte Q[4b+floor(c/2)] and extract (byte >> (4(c mod 2))) & 15. Scale offset is 8 floor(b/64)+c. Read the FP16 LUT entry. Multiply by the gain in FP32, round to half, re-promote to FP32. Use the same rounded weights in the dense decoded control. Q has logical shape [J,I,4], gains [J,I/64,8], LUT [16], signs [I].
3. **Activation kernel.** Load half input, promote, apply signs, execute six butterflies across blocks, scale by 1/8 and store half. One warp per group of 512 scalars on RTX. A future producer could emit rotated inputs once for q/v/read sharing a sign seed. The timed implementation calls a separate rotation per packed projection. No hidden free transform.
4. **Fused core.** For each output octet and row tile load contiguous X octets and packed bytes. Decode into registers. Evaluate the seven shared signed wires for each of the three stages, signed forms, 21 products and eight outputs, or call direct Zorn as a control. Accumulate in eight FP32 vectors over input tiles. Reduce each vector once and store half. No global expanded weights, term tensors or atomic reductions. The core fuses lookup and multiplication. It does not fuse the separate activation transform or sequence scan. Tails are masked. Integer offset checks and launch limits are in the wrapper.
5. **Optional Deconv adaptation.** Hold codes and centroids fixed. For each output octet form a calibration design matrix with one column per gain, its contribution to all output values. Solve a ridge problem for fractional scale deltas, penalizing by 0.01 times the mean Gram diagonal with a floor. Clip deltas to ±0.25 before half rounding. This fits an unrounded surrogate. Freeze the metric, fit q/v/read against teacher outputs, then out against teacher output using the student's features. No added inference slots. The explicit CPU design matrix is for small probes. For wide layers stream normal equations over windows and select penalty on disjoint validation. Keep flat pack unless held-out error improves.

### Exact logical bytes

Decimal GB/s and TFLOP/s are used throughout. MiB and GiB are binary. Assume one compulsory read of each stored operand, one output write and no bias or padding. D is **logical traffic**, not a DRAM counter. A cache hit can avoid a DRAM read. Reloads, store transactions and temporaries can add traffic.

| Representation | Weight bytes | Activation and output bytes | 4096² weight bytes |
|---|---:|---:|---:|
| Dense FP16/BF16 | 128P | 2M(K+N) | 33,554,432 |
| Tied half | 16P | 2M(K+N) | 4,194,304 |
| Tied code payload | 4P | incomplete without metadata | 1,048,576 |
| Tied LUT4 complete | (4 + 16/64)P + I + 32 | 2M(K+N) + 4MK | 1,114,656 |

Two nibbles per byte give **32× payload-only** versus dense FP16. The gain overhead is 0.25 bit per tied scalar. The asymptotic ratio is 128/4.25 = 30.1176×. Here 65,536 gain bytes and 544 bytes of signs and LUT give 30.10295×. A dense 4.25-bit codec already has the quantization factor, leaving about 8× from tying. 64× would require changing the denominator to dense FP32 for the payload-only comparison or using fewer bits. It does not follow for dense FP16. The separate activation transform writes and rereads 2MK bytes, hence +4MK. M=1 gives 33,570,816 vs 1,147,424 logical bytes including activations, a 29.258× ratio. The comparable decoded dense core is conservatively allowed to skip rotation.

The GPU source requests additional data at the cache hierarchy. With T = ceil(M/R) row tiles, source requests before broadcast/coalescing include 2MKJ X bytes, 4PT code bytes, 16PT gain bytes and 16PT LUT bytes. For M=1 that is 4 MiB of X references to 8 KiB of unique X, plus 4 MiB each of gain and table references. At M=1024 the input is 8 MiB. Reuse across programs is not guaranteed. Counters and issue stalls are essential. A rotation tensor can stay in cache, but its launch still costs time.

## Rooflines and dispatch regions

For a kernel with F scalar operations and D logical bytes define arithmetic intensity A = F/D. With an effective bandwidth B, relevant arithmetic rate C and launch/serial cost τ, the one-stage scenario is t = τ + max(D/B, F/C). For disjoint stages sum those maxima. In a real profile also bound time by bytes at each cache level divided by that level's measured service rate, integer instructions/issue rate and the dependency path. An ideal combined maximum for two sequential kernels is optimistic. Calibrations are empirical reference points, not absolute ceilings.

Let t₀ be paired dense wall time in seconds. Given extra overhead δ including any separately measured front end, the corresponding core model beats dense by a factor s exactly when

```text
budget = t₀/s − δ > 0
B_core > D_core / budget       and       C_core > F_core / budget
```

Every other active resource must fit that same budget. Use s=1 for break-even and 1.10 for the registered margin. For the complete path use both kernels' totals only as a necessary screen. The primary test replaces t₀ by the faster control in each round. A single launch already above budget kills that regime even with perfect compression.

### Operation ledger

Count a conventional dense MAC as two FLOPs, giving F_dense = 2MKN = 128MP. The exact scalar dot without initial zero addition would subtract MN. For one octet pair the abstract Z21 schedule is 92 operations before summation. Summing across I in the algebraic minimum adds 8MJ(I−1). The implementation instead starts accumulators at zero. For full tiles with R rows, C input blocks per vector and T = M/R, its source counts are

```text
Z21       21MP products + 20PT left adds + (19+32+8)MP adds + 8(C−1)MJ reduction adds
Zorn      (32+24+8)MP + 8(C−1)MJ
LUT4      add 8PT scale products, 8PT lookups, 4PT masks, 4PT shifts
rotation  add 8MK FLOPs (one sign multiply, six adds/subtracts, one normalization)
A         divide FLOPs by the corresponding logical bytes, omit integer and lookup work
```

These counts describe a particular evaluation order. Compilers can contract operations, hoist broadcasts or remove zero adds. The formulas omit address arithmetic, shuffle operations, conversions, control flow and inactive lanes. In the Triton kernel (R,C,warps) is (1,128,4) for decode and (4,32,1) otherwise. One program owns one output octet and one row tile. For nondivisible shapes charge rounded-up tile work and masked memory separately. The [grid calculator](roofline.py) deliberately accepts only full tiles.

At 4096² and M=1, dense performs 33,554,432 conventional FLOPs. Raw Z21 charges 26,734,592, packed Z21 28,864,512, packed Zorn 19,427,328. At M=1024, packed Z21 charges 23,517,462,528, packed Zorn 17,880,317,952 and dense 34,359,738,368. **The packed source counts exclude the cost of all LUT instructions except the FP scale product.** Arithmetic intensity alone does not measure efficiency.

### RTX 3080 Laptop · SM 8.6 · 8 GiB

Use the [local S49 AC calibration](../../../../track-s49-rtx3080-siliquant-a16-cuda-tomography/RTX3080_SILIQUANT_A16_REPORT.md) for this specific board. It recorded 356.5679 GB/s STREAM Triad at 6001 MHz memory, about 93% of the 384 GB/s nominal point for a 256-bit bus at 12 Gb/s. FP16 and BF16 4096³ GEMMs achieved 33.722 and 35.031 TFLOP/s. FP32 FMA measured 17.1444 TFLOP/s, strict FP32 GEMM 7.6297. These were different kernels, clocks and power states. No desktop RTX number enters the model. [NVIDIA's laptop specifications](https://www.nvidia.com/en-my/geforce/laptops/30-series/) list multiple laptop configurations. Recalibrate after thermal soak.

The calibrated FP16, BF16 and FP32-FMA balances are 94.57, 98.25 and 48.08 FLOPs/B. For square width S dense intensity is M/(1+2M/S), so the modeled dense knee is M = (C/B)/(1−2C/(BS)) when the denominator is positive. At S=4096 this gives M≈99 and 103 for FP16 and BF16. These transitions assume the square-GEMM rate is available for thin matrices. Measure that assumption.

The table uses one ideal logical stream, the S49 FP16 dense rate and the **optimistic** FP32 FMA rate for all scalar code. Times are microseconds. Required C is effective packed Z21 throughput for equality with modeled dense, zero fixed overhead. None of these are Door 28 timings.

| M | A dense | A packed Z21 | A packed Zorn | Dense model µs | Packed Z21 µs | Packed Zorn µs | Required C TFLOP/s |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1.00 | 25.16 | 16.93 | 94.15 | 3.22 | 3.22 | 0.307 |
| 4 | 3.99 | 73.74 | 56.07 | 94.29 | 5.36 | 4.07 | 0.974 |
| 16 | 15.88 | 224.21 | 170.46 | 94.84 | 21.43 | 16.30 | 3.875 |
| 32 | 31.51 | 339.73 | 258.30 | 95.57 | 42.87 | 32.59 | 7.690 |
| 64 | 62.06 | 457.64 | 347.94 | 97.05 | 85.73 | 65.18 | 15.146 |
| 128 | 120.47 | 553.72 | 420.99 | 127.36 | 171.47 | 130.37 | 23.081 |
| 256 | 227.56 | 618.67 | 470.37 | 254.73 | 342.93 | 260.73 | 23.081 |
| 1024 | 682.67 | 678.34 | 515.74 | 1018.91 | 1371.73 | 1042.93 | 23.081 |

* **Single-row decode.** The two scalar arms have the same one-stream memory floor. Z21 must beat the direct control despite the extra operations. Keeping the entire packed layer in L2 can flatter a repeated call. The preregistered eight-layer queue stresses a larger working set. To catch the nominal 94.15 µs dense time, packed Z21 needs 12.19 GB/s of effective logical bandwidth and 0.307 TFLOP/s under the combined model. The optimistic 3.22 µs memory time would itself require about 8.97 TFLOP/s, including the costs hidden from the FLOP count. A fast dense cache hit changes both targets.
* **Small batches.** For divisible M≥4, F_q/M = 22,966,272. Equating that arithmetic time to the dense memory line gives M≈72.74 with FP32 FMA calibration. The direct control crosses at M≈96.76. With scalar throughput reduced to 7.63 TFLOP/s the Z21 crossover is around 32. These are sensitivity calculations. Repeated loads, low occupancy, dispatch and rounding move the thresholds. The registered grid measures discrete cells, without interpolation claims.
* **Compute-saturated prefill.** At M≥4 the packed Z21 count is 87.609375 per MP including reduction and rotation. The required rate is 87.609375/128 times the effective dense rate. The corresponding direct figure is 66.609375/128. Both lose to the calibrated dense line at the optimistic scalar FMA rate once dense saturates. **KILL a blanket scalar prefill win.** If a measured cell reverses the ordering, inspect its actual tensor utilization and occupancy before enabling a shape-specific dispatch.

[Offline SM86 assembly](verification/offline_sm86.json) used explicit target 86, aligned pointers, Triton 3.9 and driver access blocked. Stack, spill-load and spill-store bytes were zero in all 17 variants. This is a compiler observation. There is no measured board occupancy or achieved bandwidth.

| Kernel | Registers/thread, M=1 | Registers/thread, M=16/256/1024 |
|---|---:|---:|
| Z21 raw | 52 | 93 |
| Zorn raw | 45 | 75 |
| Z21 LUT4 | 54 | 100 |
| Zorn LUT4 | 46 | 80 |
| H64 | 44 | 44 |

Reported shared bytes per program were 16 for decode, 8 for the row tile and 1024 for H64. For example, 54 registers × 128 threads consume at least 6,912 registers before allocation granularity. A 65,536-register SM can host at most nine such programs under that constraint alone. At 100 registers × 32 threads, the register bound is 20 programs before rounding and the 8.6 block limit further caps one-warp programs. Compare to 48 warps per SM. The [Ampere tuning guide](https://docs.nvidia.com/cuda/ampere-tuning-guide/) describes the limits and MMA formats. Spill-free code can still lose to more resident warps, fewer loads or shorter dependency chains.

### Prefill, training and alternative precision

For the rank-batched path transform weights once per forward, activations once per input octet and outputs after the I reduction. With CSE forms the mathematical operation count using the GEMM convention becomes

```text
F_rank = 20P + 19MI + 42MP + 32MJ .
```

The 42MP term is 21 real batched GEMMs with one FMA charged twice. Asymptotically the product phase alone needs throughput above 21/64 of dense, about 11.065 TFLOP/s for the S49 FP16 calibration. Let τ_f cover transforms, intermediate traffic that does not overlap, layout and dispatch. For positive t_dense−τ_f the required product rate is 42MP/(t_dense−τ_f). At 1024 × 4096 × 4096, achieving 20 TFLOP/s in the product leaves only about 455 µs for everything else against 1019 µs. Measure the complete call.

The reference uses ordinary coefficient matrix multiplies for the transforms, so it actually requests 2·8·21(P+MI+MJ) transform FLOPs. A specialized CSE implementation would need to remove that cost. A materialized half A, B and rank-output tape occupies 2·21(P+MI+MJ) bytes before copies. Writing and reading each once costs 4·21(P+MI+MJ) bytes, 105 MiB at M=1024 versus 48 MiB for all operands of ideal dense. The reference additionally casts FP32, permutes and can retain gradients. A tiled MMA path needs to keep forms on chip, reuse them and pay for fragment layout. Materializing all 21 weight forms for decode costs 42P bytes in half versus 16P tied or 4.25P packed, before metadata.

Dense forward plus input and weight gradients cost approximately 6MKN conventional FLOPs. The ideal three rank-product calls cost 126MP plus all forward, reverse and reduction overhead. An independent free dense weight gradient has 64P outputs versus 8P tied. Compare both a free dense layer and the tied expansion including its gradient contraction. FP32 parameters, gradients and two FP32 Adam moments require 16 bytes per trainable scalar before activation storage, workspaces, optimizer temporaries or mixed-precision replicas. At 4096² the isolated persistent cost falls from 256 to 32 MiB. Quantized inference bytes do not buy another 4× for Adam. On 8 GiB avoid retaining expanded copies for every layer. Reuse a single expansion scratch buffer, account for allocator peaks, and never treat host offload as free.

* **INT8.** A Gaussian LUT index is not a signed integer weight for an INT4 MMA. To use integer products one must quantize levels and activations or their forms and account for scale changes. The maximum absolute column sums of Z21 U and V are 7 and 5. With symmetric inputs bounded by 127 the worst individual forms can reach 889 and 635. They overflow INT8. The largest sum over terms of |W_cs|‖U_s‖₁‖V_s‖₁ is 60. With I=512, integer accumulation of unscaled terms has a conservative output bound 60·512·127² = 495,482,880. This assumes a common scale and no wider activation butterfly. Per-component gains cannot generally be factored outside the forms. Widen, or recalibrate and check saturation and quality. S49 measured 41.2554 TOPS for dp4a versus 22.5759 for its INT8 matrix benchmark. Neither measures this pipeline.
* **BF16/FP16.** Prefer matrix units for sufficiently large aligned problems. Keep whitening, norm, rotor products and final mixed sums at adequate precision. Check error after cancellation in the U, V and W forms. The raw kernel accepts BF16. The frozen packed ABI uses FP16 operands.
* **FP8.** SM 8.6 has no native FP8 matrix path. [NVIDIA's Hopper FP8 description](https://developer.nvidia.com/blog/new-cublas-12-0-features-and-matrix-multiplication-performance-on-nvidia-hopper-gpus/) concerns later hardware. On this pair of devices budget conversion, storage and numerical error. No FP8 speed factor is used.
* **Sparsity.** The direct matrix has four nonzeros per row, but e.g. row 0 occupies columns 0,3,5,7 while row 2 occupies 1,2,5,7. Check every row and orientation before considering structured sparse MMA. The shown Zorn table actually has two entries in each four-column half of each row. That makes a **2:4 expanded control** plausible after packing indices and repeated signed coefficients. It is not an executed comparison. Include metadata, layout conversion, shape constraints, and transposed-gradient support. It cannot improve the original parameter tie.

### M1 Max · unified 64 GB

[Apple specifies up to 400 GB/s and 64 GB](https://www.apple.com/newsroom/2021/10/introducing-m1-pro-and-m1-max-the-most-powerful-chips-apple-has-ever-built/). The peer reports for [V007](../../m1_max_peer_pingpong/raw/kernels_47_peer_comment.md) measured 302–352 GB/s on 128 MB single-pass Metal reads and 546–607 GB/s on resident 16 MB buffers. A repeated 643 GB/s result was a cache artifact. A full dense 32 MiB matrix may benefit from system cache. Use the 64-projection queue. Unified memory avoids a discrete host-device copy for suitable shared buffers. CPU, GPU, display and other clients still contend for it.

| M | Dense transfer at 400 GB/s, µs | Packed transfer, µs | Metal Z21 TFLOP/s required to match that dense transfer time |
|---:|---:|---:|---:|
| 1 | 83.927 | 2.869 | 0.339 |
| 16 | 84.541 | 4.097 | 5.388 |
| 64 | 86.508 | 8.030 | 21.064 |
| 256 | 94.372 | 23.758 | 77.233 |
| 1024 | 125.829 | 86.673 | 231.700 |

These are bandwidth-only comparisons using the Metal shader’s own operation counts. For decode, substituting peer DRAM measurements gives 95.37–111.16 µs dense and 3.26–3.80 µs packed at M=1. The Metal shader assigns one 32-lane SIMD group per (row, output octet), with no four-row reuse. Substitute R=1, C=32 in the operation ledger for all rows. Then packed Z21 costs 108.609375 MP and packed direct 72.609375 MP for this width. The large-M bandwidth-only targets are deliberately stringent. Measure dense MLX/MPS time t₀ and replace the bandwidth-only term with max(D/B,F/C_library). In the compute-bound region the Metal Z21 shader would need 0.849× the library rate before launch and shuffle costs, and packed direct 0.567×. There is no measured M1 GEMM rate for this experiment.

The [MLX harness](run_door28_metal.py) generates Metal expressions from the stored signed pairs. It uses a separate six-stage activation rotation, SIMD shuffles from lanes holding half centroids and eight SIMD sums. Source replay checks algebra and indexing on CPU. Compilation and Apple parity remain open. [V009](../../m1_max_peer_pingpong/raw/kernels_49_peer_comment.md) reported a 388.8 MHz floor in a synchronous command-buffer test. Separate latency and queued throughput, measure clocks, include command submission, evaluate lazy outputs and synchronize once per queue. One queue cannot be described as 64 autoregressive steps.

For CPU inference compare NEON vector unpack and direct Zorn against Accelerate at the same dimensions. [V008](../../m1_max_peer_pingpong/raw/kernels_46_peer_comment.md) reported an SGEMM penalty at a 4096-byte row stride and recovery with +128 bytes. Sweep natural and padded leading dimensions. Record thread count, affinity/QoS, power and AMX attribution. AMX is an Accelerate-side hypothesis, separate from Metal SIMD. Do not add CPU and GPU bandwidth roofs. The Apple protocol reserves this as a diagnostic.

## Ordered state, growth and total cost

### Why the scan remains associative

The per-head state is a quaternion. For post-projection q use the whitening transform C⁻¹ with CCᵀ = L_q L_qᵀ + 10⁻³ I₄ for the head's four real output rows. The block computes the exact row Gram from the tied coefficients by contracting their 8 × 8 covariance against a fixed signed table. Applying whitening **after** projection keeps the learned Zorn tie. A general 4 × 4 whitening matrix cannot simply be folded into that tie. Freeze 16 FP32 values per head in the inference snapshot. Normalize the resulting q, replacing zero by the identity, and let a = sigmoid(g) q_unit.

The public right action is h_t = h_{t−1} a_t + v_t. Conjugating maps it to the left action z_t = A_t z_{t−1} + b_t, with z = conjugate(h), A = conjugate(a), b = conjugate(v). For a later map 2 after map 1, composition is (A₂A₁, A₂b₁+b₂). Associativity is quaternion associativity plus distributivity. Reversing order generally changes the answer. The homogeneous map has norm α ≤1. Strictly smaller gains lose information, α=0 erases it, and unconstrained cumulative injection need not be bounded. Reversibility of the unitary boundary cannot be assumed in training or quantized decode.

Primitive costs for Hamilton multiplication are 16 products and 12 adds. One serial affine update adds four more, totaling 32 operations/head. A parallel combine uses two Hamilton products and four adds, totaling 60. Parallel work depends on the scan tree. Door 26 uses one program per batch/head, 128-token tiles, sequential carries and masked tails. Reverse scan computes db_t = g_t + conjugate(A_{t+1}) db_{t+1} and dA_t = db_t conjugate(z_{t−1}), with terminal and initial zeros. The subsequent VJP crosses the normalization and gain computation.

State is 4BH FP32 scalars or 16BH bytes per bank for batch B and H heads. A single cached token logically reads and writes 32BH bytes of state and consumes another 32BH bytes of (A,b) if materialized. An FP32 prefill that reads A,b and writes all z has 48BLH logical bytes excluding conversion, projections and copies. The saved A,z for backward occupy 32BLH bytes if retained. Backward can read A,z,g and write dA,db for approximately 80BLH bytes, with boundary exclusions and extra layout costs. The code still uses linear training memory. A full ungrouped FP16 attention KV cache of width 4H would occupy 16BLH bytes. Compare actual KV head counts, precision, sliding windows and attention quality before substituting a recurrence.

### Growth policy

At the training split keep old layers in place. Add an independent bank with normally initialized input projections and exactly zero output weight. For finite internal features the added residual is exactly zero. Avoid a widened shared RMSNorm, shared softmax denominator or any rebasing of the old optimizer. Old AdamW moments and step counts remain intact. New parameters receive fresh state. Old LR becomes 0.00105 and new LR 0.003. A zero-output bank has zero incoming data gradient at birth. The output can learn on that step, then gradients can reach incoming parameters. These are checked on the actual block and on all layers of the LM. Recalibrate and pack after training. Changing the old gains during this transformation would be a separate intervention.

Door 23's extra steps buy quality only under a wall budget. If early and final step times are t₁ and t₂, budget T, birth at fraction f and post-birth overhead h, the approximate update advantage over full scratch is fT(1/t₁−1/t₂)−h/t₂. Exact boundaries use whole steps. Do not multiply this advantage by an inference rate. Use [the learning gate](PREREG_DOOR28.md#subsequent-learning-gate) before adopting it in a trained model.

### Parameter and byte balance

For residual width D, H heads and FF width F, each raw bank has four tied projections totaling 2DH trainable scalars and a dense contraction gate DH+H. A free dense bank has 17DH+H. SwiGLU costs 3DF/8 tied or 3DF free. Add two D-wide norm vectors per layer, a shared 256D table and one final norm. For depth two, D=F=512, H=128 this gives 723,712 tied parameters versus 3,934,976 for a free same-width design. Equal width, equal trainable parameters and equal quality are distinct experiments.

The verified packed state_dict contains 12 projection payloads including gains, signs and LUTs, two dense FP32 gates, two frozen metrics, five FP32 norms and a shared FP32 byte table. Each 512² projection costs 17,504 bytes. The 512→1024 up map costs 34,912. That gives 2·(5·17,504+34,912) + 2·(512·128+128)·4 + 2·128·16·4 + (256·512+5·512)·4 = **1,321,088 bytes**. This is a 2.19× reduction from the model's own 2,894,848 FP32 parameter bytes. It excludes serialization headers, allocator overhead, transient activations and a batch-one 4,096-byte FP32 recurrent cache. A dense expanded half control retaining the same FP32 gates, norms, embedding and metrics costs 8,416,256 bytes before any separate signs needed for the rotated control. Keeping all layers half, tying every map or calling this a 30× smaller LM would each describe a different system.

For a larger model, charge every dense exception, tied group, head, sign vector, table, state and workspace. Keep the peak within the free budget on the actual host. An ideal 8 GiB or 64 GiB divided by payload is not a deployable context limit. If fraction p of measured wall time accelerates by factor s, overall speedup with fractional new overhead h is 1/((1−p)+p/s+h). Even granting 30.103× to 70% of the path bounds that example at 3.09× before overhead. Token/J ratio equals throughput ratio times old/new average power at the same measurement boundary. Neither power nor p follows from the codec.

### Door 19 link accounting

For a prospective custom link, Bronze 48→60 at rate 0.8 with externally supplied frame boundaries reduced expected edges/bit from 0.764435 to 0.633346 versus six 8b/10b data characters, 17.1484%. Q5 12→32 at 3/8 bit/slot used 11791/49152 pulses/bit versus 1/3 for 8-PPM, 28.0334% less. Its silent runs can reach 61 slots and its minimum distance falls to one. These are different uniform-payload comparators. Packed nibble streams need their own measured distribution and framing. Test on a serializer or interconnect model with gain = saved transitions × joules/transition minus codec, buffering, clock, receiver and error-control costs. Neither platform exposes user-selectable DRAM line codes for these kernels. **Credit zero GPU bandwidth or board-energy reduction to EIM-1.**

## What to keep, what to kill

| Scope | Keep only if | Otherwise |
|---|---|---|
| Algebra | All exact residuals 0/1, FP64 forward and both adjoints <10⁻¹², CSE reconstruction and corruption controls pass | Reject the mapping |
| Packed arithmetic | Exact coordinate contract, all finite, equal rounded-operand reference within tolerance, rotation included | Reject the implementation, isolate lookup, cancellation or axis error |
| Z21 decode | In the primary queue median paired wall ratio >1.10 versus the faster decoded dense and packed direct control, ≥16/21 wins | KILL rank-specific claim. Evaluate direct tying separately |
| Large prefill | Full transform-inclusive latency clears the same margin at the stated shape, including any expansion and workspace costs paid online | Keep library GEMM, expand once where memory allows |
| Training | Forward, weight and input gradients agree. Full step including optimizer and birth achieves time-to-quality gains under matched budgets | Do not promote a forward-only result |
| Scan | Full workload beats both relevant dense and diagonal baselines with retained accuracy and stability at the target length | Keep a validated dense/diagonal path. Door 26 already failed the joint quality test |
| Power | Same workload and energy boundary, valid counters and repeated sustained windows with matched quality | Leave tokens/J unclaimed |
| Deconv and whole model | Held-out loss, null controls, all seeds and complete model budget pass | Keep flat packing as the experimental baseline. No deployment recommendation |

The frozen GPU and Metal tests can nominate a projection candidate only. Later gates require new measurements. A shape dispatcher should store device, dtype, shape, cache regime, library version, quality eligibility, measured latency and working-set limit with each decision. Do not use a winning queued M=1 measurement to select a synchronous one-layer path.

## CPU verification and transfer

[Exact proof and numerical checks](verify_door28_exact.py) tested all 2,222 structure coefficients across five witnesses and rectangular rational products. Basis equality proves the bilinear identity over ℚ by linearity. FP64 checks are numerical tests of the implemented contractions and adjoints. For Z21 the max errors were 1.9984×10⁻¹⁵ forward, 2.2205×10⁻¹⁵ dx and 5.3291×10⁻¹⁵ dw. The 24→16 test used 48 instead of 384 trainable scalars. All five witnesses returned 0/1. The verifier rejects a changed coefficient, zero divisor and bad wire. The block rotation preserved the raw FP64 output to 6.44×10⁻¹⁵. It also checked all 256 nibble pairs explicitly.

* [Stack checks](verification/exact.json) gave maximum Door 26 CPU scan/gradient discrepancy 5.33×10⁻¹⁵. Both uncompressed growth probes returned exactly 0.0 nats and 0.0 logit shock. All 22 old LM optimizer states survived. Repacking after zero-output birth preserved logits on the short synthetic case. The packed LM's stepped versus prefetched logits differed by up to 0.001726, so floating execution is not bitwise prefix invariant.
* [Codec checks](verification/exact.json) separated 0.000216 relative L2 to the rounded decoding reference from 0.09843 to raw on one random projection. A scale fit reduced **training** relative L2 to 0.09291. On a different integrated probe with 32 fit and five held-out tokens, MSE rose from 0.006175 to 0.006634. This small reversal is enough to withhold the refit default. It is not a general claim about LFM3.
* [CPU smoke](verification/cpu_smoke.json) covers actual Triton projection expressions via its CPU interpreter, raw and packed controls, training VJPs, scan, residual block and the byte model. Power and timing are null. [Interpreter checks](verification/interpreter.json) include masks and multiple groups. [Metal smoke](verification/metal_smoke.json) replays generated arithmetic and indexing. None tests a real warp, Metal compiler or hardware scheduling.
* [R4](verification/R4.txt) records SHA-256 per stream under isolated normal, optimized and warnings-as-errors Python. The six streams are exact checks, CPU suite, Metal smoke, Triton interpreter, offline assembly and the roofline grid. Each matched byte for byte in all three modes. CPU tooling used Python 3.12.16, PyTorch 2.15.0+cu132 and Triton 3.9.0. The full Linux replay requires the corresponding Triton compiler toolchain. The M1 peer can use the standalone handoff and smoke.

Run the following from this directory. The replay compares against sealed files using temporary storage. It does not rewrite evidence. The local live scheme is hash-pinned and preferred when present. The independent source extraction also reruns if the original expedition tree is present.

```bash
export CUDA_VISIBLE_DEVICES=""
sha256sum -c PREREG_SHA256SUMS
sha256sum -c SHA256SUMS
./verify.sh
```

Preregistration SHA-256 is `7b69f5a131abf3611a9ffdb1deaa85a561929253090898ace5a2c31a1252a07b`. [The release manifest](SHA256SUMS) adds this blueprint and the receipts. It excludes itself, the pre-existing live worker log and future device measurements. For the peer, transfer only its listed files plus SHA256SUMS, preserving relative paths. No external submission is part of this release.
