# Exact CSS search results

Both score thresholds were exceeded. The pair-deleted period-127 code also passes the requested distance test. The two score winners each use 1,344,800 physical qubits. They improve the supplied and later local benchmarks without a length cap.

| Target | Code or interval | Check weights X, Z | Binary ranks X, Z | kd²/n | Certification |
| :-- | :-- | :-- | :-- | :-- | :-- |
| Break-150 | [[1344800,3362,300,300]] | 8, 8 | 670719, 670719 | 225 | d_exact |
| Break-65 | [[1344800,3200,280,280]] | 6, 6 | 670800, 670800 | 313600/1681 ≈ 186.55562 | d_exact |
| Period 127 | [[1270,254]], 25 ≤ dX = dZ ≤ 32 | 8, 8 | 508, 508 | 125 to 204.8 | Exact exclusion through 24, upper bound 32 |

## Period 127

**No logical of weight below 25 exists.** The input matches the [original study](https://github.com/Foundation-0/math0/pull/425) byte for byte. The Z exclusion exhausted 6,019,124,458 branch-and-bound visits in 30 partitions. Reflection transports the result to X. A direct X replay excluded weights through 24 in 6,117,625,409 visits using the same solver.

Adding four stabilisers to a weight-38 cofactor gives a weight-32 logical on nine blocks. Its syndrome vanishes and the augmented rank increases from 508 to 509. This improves the previous upper bound of 36. At rate 1/5, distance 25 scores 125. Reaching 150 requires distance 28. The interval leaves that separate question open.

## Product certificates

Both products use 20 cyclic layers of 41 bits with shifts 13ⁱ modulo 41. The multiplier makes each layer equivalent to the first. Exhaustive search over rotations of a lightest layer checked 1,597,882,383 seed orbits at weight eight and 222,436,611 at weight six. The independent verifier regenerated the kernel bases by binary elimination and exhausted circular gap sequences.

Every expanded row has the specified weight. The verifier checked all commutators and both sector ranks. Each product has explicit minimum X and Z witnesses with zero syndrome and one shared coordinate. The [proof and receipts](deliverable/RESULTS.md) explain why the classical exclusions cover all quantum logicals.

The [later local study](../../astra_blitz2_dec27/local51_fast_ultra_budnitz_and_qldpc_break150/deliverable/QLDPC_RECTANGULAR_BREAKTHROUGH.md) already reached approximately 171.90 and 82.87 on long products. The new scores surpass both. Neither winner fits a 1,600-qubit limit. For comparison the supplied [[1600,404,24]] scores 145.44, while [[1512,382,24]] scores about 145.52.

## Reproduction

The [package](deliverable/README.md) includes expanded JSON, full binary witnesses, sparse Lean data modules, source, solver receipts and tests. All three requested Python modes passed. The prose gate returned zero failures and zero warnings. The checks are computational. No Lean tools ran and no external changes were made.

Both product replays matched byte for byte. All 29 files passed [checksum verification](deliverable/SHA256SUMS). The deliverable has no Python cache or bare assertion. The search used at most four CPU workers.
