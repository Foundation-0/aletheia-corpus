# Exact matrix multiplication search, 28 December 2026

**No new world record.** The search found a sharp obstruction for the published 4×4 rank-48 rational formula. At most **32 of its 48 terms** can be integral simultaneously under rational basis changes and term rescaling. The published formula attains 32. This leaves open the existence of a different ternary rank-48 decomposition.

## Statement for formal verification

Start with [the 48 terms](deliverable/schemes/q444.json), using W in cyclic order. Let A be the 32 integral outer products and B the remaining 16. The primitive scalar on each B term has absolute value 1/4. The [second presentation](deliverable/results/equivalence.json) lies in the same orbit.

1. For i in A and j in B, the [certificate](deliverable/results/rigidity.jsonl) lists 256 pairs with a fractional trace of a six-matrix word. Each word uses every factor of i and j once. The trace survives every rational basis change and term rescaling. Integral pairs have integer trace.

2. Each A vertex has degree 8 and each B vertex degree 16. Making k terms of B integral forces at least 2k terms of A to become fractional. At most 32 − k terms can be integral.

3. At equality, 16 words in the cyclic products of A span the integer matrix algebra in each mode with determinant ±1. Stability under all matrix units forces each basis to be a scalar times a unimodular integer matrix. All 16 quarter denominators then survive.

This excludes retaining more than 32 terms in any integral replacement. To retain exactly 32 one must replace the sum over B and keep A. The [proof and finite checks](deliverable/RESULTS.md) give the exact indices and the other exclusions. These are computational findings with mathematical proofs. Priority has not been established.

## Records and searches

The [16-format comparison](deliverable/results/records.csv) combines Perminov, Lille, the binary coverage table and the flips repository. The best square bounds located were 49 ternary, 49 integer, 48 rational and 47 binary. These are upper bounds. The [pinned sources](deliverable/README.md) include the separate 58-formula oblique collection.

| Search | Result |
|---|---|
| Two rank-49 square seeds | 28,800,000 steps and 5,149,372 flips. Best rank 49. |
| Projection from 4×4×5 | Best ternary rank 52. Another 16,000,000 steps kept 52. |
| Fifteen other formats | 24,000,000 steps. No rank drop. |
| Modulo four | Five rank-47 squares, 320 rank-48 variants and two rank-60 rectangles failed. Three controls passed. |
| Rational to ternary | At least 20 fractional terms for 2×4×5, 40 for 3×3×6 and 30 for 3×4×7 in the tested orbits. |
| Integer to ternary | Rational basis changes cannot convert the tested 74-product 2×6×8 or 75-product 2×7×7 formula. |
| Oblique data | Every formula has a fractional single trace. No immediate proportional-pair merge among 181,623 terms. Longer reductions remain open. |

The binary test detects whether all lifting minima are zero. It does not compute positive minima. The earlier mod-four exclusions are prior work. The large upstream inputs were scanned for obstructions and direct merges only. No new scheme was inferred from an unchecked upstream identity.

## Verification

The [independent checker](deliverable/src/verify.py) has SHA-256 `32d38397b2f2157ad529ba18920496241a20cca35d3a0af25ac7ab174b4055e1`. It checked all Brent entries and 100 exact matrix pairs per emitted formula. The [replay](deliverable/results/replay.log) reproduced all 18 search and certificate files byte for byte. All nine tests passed in each requested Python mode.

CPU only, four search workers, no GPU or Lean invocation. The [Lean example](deliverable/results/Example.lean) is an uncompiled proposition for a known input. No new record certificate is claimed.
