# Ping-Pong Critique: META-04 Inference & Compute Grand Braid

Adversarial round-1 critique. Internal working file; not for the PR. Experiments run 2026-12-29 against the local inventory and the live `dronperminov/FastMatrixMultiplication` repo (status.json + results listings fetched same day).

## 1. Stress-test of the 38.35x claim and the 26 braid combinations

### Exact provenance of the factor

$743393/19386 \approx 38.35$ is **not** dense-serial over full scenario (that ratio is $982916/19386 = 50.702$). The numerator is the "strong control": the dense reference granted the *same* two-bank overlap for free, with zero handshake overhead (743,393 ticks). The denominator is the full ABCDE scenario (19,386 ticks). So the claim already concedes overlap to the baseline; what remains is exits + width halving + recurrent core + circuit.

### Assumptions that carry the factor (each with the report's own sensitivity row)

| Assumption | Status | Control row | Ratio if removed |
|---|---|---|---|
| Matched quality at halved core width (d=32 vs 64) | **Unmeasured** | keep width 64 | $743393/68122 \approx 10.91\times$ |
| 50% certified terminal exits (2 of 4 request classes) | Task-dependent, assumed | no exits | $743393/150648 \approx 4.93\times$ |
| Batch b=4 with full in-batch weight reuse | Assumed | per-lane exits leave $p^b = 15/16$ of shared stream | not row-tested |
| Synthetic cost weights $W=8M+A+12S+I$, energy $W+4B$, fetch $B/16$, compute $W/256$ ticks, $w=k=2$ bytes | Disclosed scenario constants | two-byte FF/output weights | $743393/21756 \approx 34.17\times$ |
| The 310-addition circuit itself | Verified exact, but tiny in the model | ordinary square products | $743393/19646 \approx 37.84\times$ (circuit contributes only $19646/19386 \approx 1.0134$; vanishes if extra work costs $\ge 260$ ticks) |
| Prefetched inputs, unit-duration two-bank overlap | Assumed | overlap cap $2N/(N+1)$ is exact in-model | — |

Sizing point: $L=2, n=256, d=64, f=2d, h=d/16, V=64, b=4$.

### Fundamental mathematical obstructions vs implementation friction

**Fundamental (will survive any implementation):**
1. The $nb$-bit exact-history state lower bound: exact random access to any of $n$ independent $b$-bit symbols forces $\ge nb$ accessible state bits. This kills any fixed-size recurrent substitute for exact full-history tasks; an external cartridge relocates the state, it cannot erase the requirement.
2. The invertible-$D$ noise kernel argument: no nonzero additive noise lies in the kernel of an invertible $D$, so only *exactly opposed* noise cancels; common-mode survives, and inversion amplifies risk as $q/h^2$ (loses above $q = h^2p(1-h)/(1+h)$).
3. Shared-stream exit survival $p^b$ (15/16 at $p=1/2, b=4$) unless requests are regrouped; regrouping has real queueing/packing costs.
4. The Kraft side-information rate $R_2 = \log_2(3+2\sqrt2)$ bits per burst for event logs; sharpness via the $3-2\sqrt2$ singularity of $T = 1+y(T+T^2)$.
5. Non-composition of independent error tolerances: the constructed higher-order witnesses (utilization $2/(2r-1)$, aligned bias $-1$) prove independent per-interface contracts cannot compose in general. Existence proof is fundamental; the specific drag/extra *signs* below are not.
6. The overlap cap $2N/(N+1)$ and the inertial/diffusion crossover $m/M < 3-2\sqrt2$ are exact within their stated models.

**Implementation friction (engineering, not math):** cache intensity ($\approx 2/w$ ops per byte cold at batch 1), packing and queueing costs, tile padding, scale tables, decompression, index reads, scratch spills, route-discovery barriers, proof latency, feedback delay.

### The 26 combinations

26 = all subsets of $\{A,B,C,D,E\}$ of size $\ge 2$ (10 pairs + 10 triples + 5 quadruples + 1 full). All 26 matched the functional oracle; all 26 joint overloads and all 26 joint sign failures were rejected. Interaction audit: only **AB, CD, ACE, CDE, ACDE** have $J<1$ (extra); the other **21 are drag** ($J>1$). The full ABCDE fifth-order interaction is adverse ($1.00354 < J < 1.00355$), and A alone is net-negative (983,080 > 982,916 ticks). The report itself states these signs are exact only at this sizing point and "can reverse after changing one overhead" — so the drag/extra classification is scenario-specific, while the non-composition witnesses are fundamental. **Verdict: 38.35x is a sizing scenario for an experiment, not a latency claim.** The two load-bearing unmeasured inputs are quality-match at half width and the 50% exit rate; the circuit record is a 1.3% contributor. Any reading of 38.35x as an end-to-end multiplier should be rejected; the report's own framing is correct.

## 2. Audit of the 4x4x4 addition-circuit record (317 -> 310)

### Prior-art baseline, confirmed live (fetched 2026-12-29)

- Live Q-field 4x4x4 entry in `schemes/status.json`: **rank 48, direct complexity 960**, source `schemes/known/tensor/4x4x4_tensor.mpl`. This matches local `prior_q_4x4x4` exactly (rank 48, nnz 1,072, direct 960, gate circuit 389 adds, 122 scales). The live repo tracks **no gate-addition (cr) count for Q-field schemes**.
- The supplied 317-addition, 188-scale circuit (rank 48, nnz 681, direct 569) is **not in the live repo** (`schemes/results/Q/` contains no 4x4x4 file). It is local prior work. So "317 -> 310" improves a *local* baseline; against the live public baseline the gate-count improvement is **389 -> 310 (-20.3%)** and the direct-count improvement is 960 -> 569.
- Live ZT 4x4x4 addition-reduced best: **cr155** (`smrt-fmm-schemes/4x4x4_m49_cr155_cn458_ZT_reduced.json`), matching local `cse_4x4x4` (155 adds, direct 458).

### Mechanism audit (new experiments run for this critique)

1. **Fixed-point test.** Applied the report's exact `fold_proportional` to all 7 inventory circuits with correct per-shape input dims: delta = **0 everywhere except `q_4x4x4`** (-7 adds, -5 scales). Every folded output re-verified against exact rational matrix products. The mechanism cannot shave `cse_3x3x5` (107), `sparse_3x3x5` (116), `prior_sparse_3x3x5` (111), `cse_4x4x4` (155), `sparse_4x4x4` (198), or `prior_q_4x4x4` (389).
2. **Idempotency.** Folding the folded circuit again yields 310 adds / 183 scales, unchanged.
3. **Order-invariance (proved + tested).** The post-fold gate count equals the number of distinct proportionality classes of gate rows not represented among the input rows; which representative survives can change consumer scales, but the gate count cannot. Confirmed empirically: **400 random topological reorderings, each fully tensor-verified, never beat 310**. (An earlier un remapped-index variant of this test printed 299; that number was an index-remapping bug, discarded after verification failed.)
4. **Conclusion.** The EXACT same mechanism **cannot** push 4x4x4 below 310 — 310 is the mechanism's exact optimum on the supplied circuit, not an artifact of gate order. Below 310 requires changing the row set itself: auxiliary-wire insertion, pairwise/affine CSE keys, or consumer rewriting (a straight-line-program search over the wire row space), not dedup.
5. **External records.** Live addition-reduced ZT bests as of 2026-12-29: 3x3x3 **cr55** (m23); 2x6x8 **cr260** (m77, cn539); 3x8x8 **cr487** (m146, cn1862); 4x4x4 **cr155** (m49). **Discrepancy flagged:** the task's "2x6x8 (305)" and "3x8x8 (486)" figures do not appear in the live listings (closest live: cr309/cr315 at m75 for 2x6x8; cr487/cr492 for 3x8x8). Re-check the source of those baselines before claiming records against them. These live cr-circuits are already addition-reduced, and since the mechanism is a fixed point on every addition-reduced-style circuit tested, expected yield on them is zero; the mechanism only bites on raw direct expansions like the supplied 317 circuit.

## 3. Round-2 ping-pong spec (12 lines)

1. Target: push the rational 4x4x4 gate circuit below 310 additions (current verified optimum: 310 adds / 183 scales, rank 48, nnz 681, direct 569).
2. Constraint: single-wire proportional folding is provably order-invariant and idempotent at 310; gate reordering cannot help, do not retry it.
3. Attack: search over auxiliary intermediate rows (each costs one addition) that merge two or more existing proportionality classes or shorten consumer chains.
4. Also try pairwise-affine keys: fold a new wire into a scaled sum of two existing wires when that pair-sum already exists as a wire.
5. Apply the same search to fresh direct expansions of the live ZT records (3x3x3 cr55, 2x6x8 cr260, 3x8x8 cr487, 4x4x4 cr155) to test whether expansion+search beats dedicated addition reduction.
6. Verify every candidate against the exact tensor contract: full 4,096-coordinate tensor identity, forward and transposed wire expansion, rational product tests on nonintegral inputs.
7. Run the full mutation suite (362,963 rejections) on any improved circuit; exact rationals only, no bare asserts, no true division.
8. Report additions and scales separately; price any scale increase at the report's own exchange rate $16\mu > 262\alpha + 183\sigma$.
9. Re-derive the block-size crossover threshold $t > (g-r+ac)/(abc-r)$ for any new gate count and re-run both sides of it.
10. Claim only verified improvement with the exact prior count stated; no optimality claims.
11. Re-check the 2x6x8 and 3x8x8 baselines against the live repo before comparing (live shows cr260 and cr487 as of 2026-12-29, not 305/486).
12. Deliverable: updated `circuits.json` entry + verifier delta + three-mode R4 replay receipt under the same discipline as round 1.
