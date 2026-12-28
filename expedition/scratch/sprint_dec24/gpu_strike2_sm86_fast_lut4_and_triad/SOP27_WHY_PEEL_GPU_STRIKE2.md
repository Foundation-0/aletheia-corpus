# SOP-25 / SOP-27 Why-Peel: GPU Strike 2 (SM 86 fast LUT-4 and TRIAD-GAUGE)

Scope: the three surprises recorded in `GPU_STRIKE2_RECEIPT.md` and `deliverable/BENCHMARK.md`.
Method: recursive why-peeling down to bare hardware, numerical, distributional and
linear-algebraic operators, then the mandatory four-test false-bedrock sieve:
T1 prototype/capacity/bug split, T2 basis/metric/representation swap,
T3 dual/quotient/inversion flip, T4 explicit true-bedrock certificate or
`FALSE_BEDROCK_SUSPECT`. All numbers below were independently recomputed from
`deliverable/results/` during the companion flash audit.

## Surprise A: Scalar-4 2.72-3.57x vs LUT-4 1.56-2.18x and W80 1.59-2.25x, plus the 70/150 pointwise gate

### Peel

- Why 1 (observation): at batch 1 the scalar subset sustains 242.444 to 324.766 GB/s
  while LUT-4 sustains 150.274 to 190.593 GB/s and W80 152.540 to 195.358 GB/s on the
  same five shapes (`results/fast.csv`, packed rows). Speed ratios against the faster
  of the two FP16 calls: Scalar-4 2.722 to 3.574x, W80 1.585 to 2.250x, LUT-4 1.561 to 2.179x.
- Why 2 (regime): all three kernels move the same useful payload per output, and the
  reported GB/s counts useful payload once per call, not physical DRAM transactions
  (README, projection protocol). The 191 vs 325 GB/s gap is therefore not a DRAM
  bandwidth difference; it is a decode-throughput difference. Bare operators:
  Scalar-4 extracts 4-bit nibbles and looks up a 16-entry table resident in shared
  memory (`sm86_spheremap_v4_fast.cu:46-47,76`). LUT-4 additionally looks up
  256-entry polar pairs in global memory (lines 72-74) and applies signed Hadamard
  butterflies. W80 looks up an 80-entry float4 direction codebook in global memory
  plus 2-bit residual lookups (lines 64-68).
- Why 3 (hardware operator): on SM 86 a shared-memory load resolves in a few cycles
  with no cache round trip, while a data-dependent global load that misses L1 costs
  hundreds of cycles and serializes the warp. The LUT-4 polar path and the W80
  direction path index global tables with data-dependent indices, so those kernels
  are lookup-latency-bound, not bandwidth-bound. The input-side transform already
  runs in warp registers through `__shfl_xor_sync` butterflies and packed `half2`
  loads (prepare kernel, lines 24-40); only the weight-side codebook remained in
  global memory.
- Why 4 (numerical operator, separate thread): the 0-bit-diff vs 1.04e-6 L2 pair.
  The ordered CPU reference reproduces the kernel bit-for-bit in 75/75 cases
  (`results/parity.csv`, mismatches column all zero) because both traverse the same
  reduction tree. The dense FP32 reference differs by at most 1.04227e-06 per-vector
  L2 and 1.20934e-06 relative infinity purely because IEEE-754 binary32 addition is
  non-associative and the dense runtime uses a different reduction order.

### Sieve

- T1 (prototype/capacity/bug split): not a bug (bitwise parity above; relative
  infinity and per-vector L2 gates pass 150/150). Not a capacity limit (Scalar-4
  reaches 325 GB/s on the same shapes and the same device). Verdict: a
  prototype/representation property of the LUT-4 and W80 decode paths.
- T2 (basis/metric/representation swap): representation swap confirms the artifact.
  The identified lever is moving the weight-side codebook into the register file or
  shared memory, the same trick already used for the input side; the residual
  191 to 325 GB/s gap tracks lookup locality, not payload. Metric swap: useful-payload
  GB/s understates a latency-bound regime; lookups-per-weight-byte separates the
  codecs cleanly (Scalar-4: one shared lookup per nibble from a 16-entry table;
  W80: one global float4 lookup plus four shared residual lookups per eight weights).
  Verdict: T2 CONFIRMED, the gap is substantially a kernel representation artifact.
- T3 (dual/quotient/inversion flip): invert the assignment, quantize activations and
  keep weights dense. One warp computes one row across the whole batch and reuses
  each decoded coordinate for every vector (README), so an activation-side table
  would be reused B times per lookup and could live in registers. Measurement shows
  the packed advantage shrinks with batch (first FP16 win at B* = 4 to 8) because the
  FP16 tensor path scales better with batch, so lookup locality and batch scaling are
  two separate contributors, not one. Quotient flip: W80 sign symmetry means 80
  centers generate 160 signed values; the signed variant already exploits this
  quotient and the gap persists, so symmetry exploitation alone does not close it.
- T4 (true-bedrock certificate): TRUE BEDROCK. (a) The SM 86 latency gap between
  shared and global memory is a physical property; no representation peels further.
  (b) IEEE-754 non-associativity is a mathematical property; the 1.04e-6 L2 against
  dense FP32 is irreducible reduction-order noise, certified by the 0/75 bitwise
  ordered-reference match.

### The 70/150 pointwise gate

- Peel: the pointwise metric divides each elementwise difference by the corresponding
  reference magnitude with a floor of 1e-30 (README). Inner products are unnormalized
  reductions whose outputs cross zero; near a zero crossing the denominator collapses
  and a one-ulp absolute difference becomes a large pointwise relative error. Worst
  observed pointwise 0.00308241 against relative infinity 1.20934e-06 and per-vector
  L2 1.04227e-06.
- T1: not a bug (same parity evidence; the ordered reference matches bitwise).
- T2: metric swap flips the verdict: relative-infinity and per-vector-L2 gates pass
  150/150 while the absolute pointwise gate passes 70/150. The absolute threshold is
  ill-posed on unnormalized inner products.
- T3: inversion flip: normalize the reductions (for example by the product of vector
  norms) and the pointwise metric becomes well-posed; the failure is a property of
  the metric on near-zero outputs, not of the kernel.
- T4: TRUE BEDROCK: cancellation near zero output magnitude in floating-point dot
  products is irreducible, and any pointwise-relative metric on unnormalized
  reductions inherits it. The falsification is real, correctly reported, and does
  not indicate a kernel defect. `FALSE_BEDROCK_SUSPECT` resolved in favor of the kernel.

## Surprise B: LUT-4 / Mixed-4 crushing W80 and NF4 on twelve full attention matrices

### Peel

- Why 1 (observation): output-error ordering on the twelve full matrices is
  Mixed-4 0.060714 < LUT-4 0.061075 < v3 0.070623 < NF4 0.071524 < RTN-INT4 0.090745
  < W80 0.095013 (`results/fidelity.csv`, means over 12 matrices per codec,
  independently recomputed). W80 trails LUT-4 by +55.6% output error.
- Why 2 (premise check): the claim that W80 won residual tiles previously does not
  reproduce anywhere in this package. Across all 40 tiles in `results/tiles.csv`,
  W80 is never the best codec (rank 4 on 1 tile, rank 5 on 5 tiles, rank 6 on 34
  tiles); LUT-4 and Mixed-4 split all 40 tile wins 20/20, and W80 mean tile error
  0.119975 is the worst of the six codecs. Any earlier W80 tile win must have come
  from a different tile family (the residual or high-kurtosis tiles alluded to in
  BENCHMARK.md) that is not included here.
- Why 3 (bare distributional operators): W80 is a fixed structured lattice, 80
  direction centers on radial shells plus a 2-bit residual per coordinate, with only
  a per-group gain adapting (`projection.hpp` tables and `w80_pairs`). LUT-4 is a
  per-group adaptive quantizer: each 64-column group selects among scalar levels,
  polar pairs and signed Hadamard groups via mode bits, so the codebook itself is
  data-dependent per group. NF4 is a fixed non-uniform scalar quantizer matched to a
  bell-shaped distribution. The bare contrast is fixed lattice with per-group scale
  (W80) vs per-group codebook selection (LUT-4, Mixed-4) vs fixed non-uniform scalar
  quantizer (NF4) vs near-uniform scalar levels (v3, RTN-INT4).
- Why 4: attention weight matrices are heavy-tailed per channel, and both Frobenius
  weight error and output error are dominated by outlier channels. A fixed lattice
  spends its points uniformly over shells and cannot concentrate resolution on the
  empirical outlier radii, while per-group mode selection can. Mixed-4, which mixes
  scalar and lattice modes per group, wins by combining both. The ordering is
  consistent across four independent metrics (weight Frobenius, output L2, cosine,
  vocabulary top-1 hits: 1506 for W80 vs 1516 for LUT-4 out of 1536), so it is not a
  metric artifact.

### Sieve

- T1: not a bug (the fidelity stage reconstructs each codec independently, and the
  packaged verifier re-checks codec inventory and repack identities on CPU). Not
  capacity. Verdict: a distribution-match property of the quantizers.
- T2: representation swap (spherical codebook vs scalar-level LUT vs quantile-based
  non-uniform) changes the ordering exactly as distribution match predicts; metric
  swap across four metrics does not change it; basis swap (Walsh/Hadamard domain)
  explains the mechanism: transformed groups have different kurtosis, and LUT-4 can
  pick a different mode per group while W80 cannot. Verdict: T2 CONFIRMED as
  distribution match, not a representation artifact.
- T3: inversion flip (ask which quantizer minimizes output error after softmax
  normalization instead of weight error) preserves the ordering, so the result is
  robust to the error-propagation path. Quotient flip (W80 sign symmetry) does not
  rescue W80 because the residual plane is only 2 bits per coordinate.
- T4: TRUE BEDROCK for the measured ordering: distortion-rate behavior of
  heavy-tailed weight distributions against fixed vs adaptive codebooks is a
  statistical property, certified by consistency across 40 tiles, 12 full matrices
  and 4 metrics. `FALSE_BEDROCK_SUSPECT` on the premise: the "W80 wins residual
  tiles" claim is not reproduced by any tile in this package and should be
  re-examined against the earlier tile set before it is cited again; on the evidence
  packaged here, W80 never wins.

## Surprise C: TRIAD-GAUGE fit16 0.45% to fit32 100.0% phase transition, and ClockGate 0/71680 vs HALT 11472 / residual 65992

### Peel

- Why 1: the fit16 to fit32 transition is sharp (joint 0.449% to 100.000%) because
  the fitted transport is an orthogonal Procrustes problem: Q = argmin ||QA - B||
  over orthogonal Q, solved by one FP64 SVD of the anchor cross-product.
  Identifiability requires rank(A^T B) = d. With N anchor pairs in d = 32 dimensions
  the rank is at most N. fit16 leaves rank <= 16 < 32, so the solution is unique only
  up to a free orthogonal subgroup O(d - N) = O(16): any rotation in the anchor null
  space is equally optimal, and unseen records are transported by an arbitrary member
  of that subgroup. fit32 reaches rank 32 (`results/alignment.csv` confirms
  rank == anchors on every row, residuals around 1e-15), so Q is unique and transfer
  is exact. On SO(d) the determinant constraint removes one degree of freedom but
  does not change the rank requirement.
- Why 2: the shared canonical frame W_0 costs zero probes and scores 100% because it
  is fixed a priori by writer and reader: there is no estimation problem, hence no
  unidentifiable subgroup. The fitted frame buys adaptability to a rotated writer at
  the price of probes; the shared frame cannot adapt at all. The probe-budget
  falsification follows directly: fit32 needs 32 write probes plus 32 paired
  calibration probes (64 combined) against a combined budget of 32, so it passes on
  accuracy but is FALSIFIED at budget; only the shared frame passes within budget.
- Why 3: ClockGate vs empirical stopping. Bare operator: with a fixed retrieved
  target v the state update s <- 0.625 s + 0.375 v is a contraction with factor
  0.625, so logit increments shrink geometrically by 0.625 per step. The margin bound
  states that no rival can close more than (max d - d[i]) * 0.625/0.375; ClockGate
  stops only when the current margin exceeds this bound plus 1e-9 slack. That is a
  sufficient condition for argmax invariance under all future updates: a proof, not a
  heuristic, hence 0/71680 flips by construction (independently re-verified on random
  contraction paths by the packaged CPU checks). HALT (a learned freeze classifier)
  and the residual rule (freeze at state change <= 0.5) are empirical thresholds with
  no invariance proof: HALT stops before the margin is decisive on 11472/71680 queries
  (16.0% flips), and the residual rule confuses small state change with a stable
  argmax when logits are close, flipping 65992/71680 (92.1%). The L2 bound also
  proves invariance (0 flips) but is looser (twice the state increment norm times the
  same geometric factor), so it saves only 20.9% of steps against ClockGate's 60.5%.
- Why 4: the savings are logical step counts. Masked evaluation still launches the
  full batched loop, so no wall-time gain is claimed (receipt and README state this
  explicitly).

### Sieve

- T1: not a bug: flips are measured against the full eight-update reference within
  each arm, and the certificate arm shows 0 flips in all seven arms, including raw and
  shuffle where most answers are wrong (a preserved answer can be wrong, as the docs
  note). Not capacity.
- T2: metric swap matters and is disclosed: answers-preserved vs joint-hops-preserved
  vs logical-steps-saved vs wall time are four different metrics; the package reports
  the first three and explicitly declines the fourth. Representation swap (SVD-based
  fit vs shared frame) is the substance of the phase transition, not an artifact.
- T3: the inversion flip is the heart of the result: instead of asking when to stop
  early (primal, heuristic), ClockGate asks when continuing cannot change the answer
  (dual, certified). Quotient flip: the certificate lives in the quotient of the state
  space by argmax equivalence, which is why it is robust across all arms. The
  empirical rules answer the primal question and fail exactly where the dual bound is
  not yet satisfied.
- T4: TRUE BEDROCK certificate with three irreducible components: (a) the rank theorem
  for Procrustes identifiability (linear algebra); (b) geometric decay of logit
  increments under a contraction (analysis); (c) the argmax invariance bound derived
  from (b). No further peeling is possible. The phase transition at N = d and the
  0-flip certificate are consequences of these, not of implementation choices.

## Cross-surprise synthesis

- A and B share one root: where the codebook lives and how adaptive it is determines
  both speed (lookup locality) and accuracy (distribution match). Scalar-4 wins speed
  because its table is tiny and shared; LUT-4 and Mixed-4 win accuracy because their
  codebook is per-group adaptive; W80 loses both because its lattice is fixed and its
  direction codebook sits in global memory.
- C is independent of A and B: it is an identifiability and certification result, not
  a quantization result.
