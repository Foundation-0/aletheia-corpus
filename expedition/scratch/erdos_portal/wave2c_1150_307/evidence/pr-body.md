A single Hadamard row can be turned into any sign sequence. How much flatness is possible when all the rows share the same signed column permutation?

At order 16 the sharp worst-row autocorrelation energies in the five equivalence classes are **40, 40, 48, 56 and 52**. Of the 304 row sets attaining the global fourth-moment optimum, exactly four also minimise the peak on the full unit circle. The peak proof gives all four matrices. The comparison extends to explicit pairs at orders 20, 24, 28 and 32.

The September 2026 result on real Littlewood polynomials already answers [Erdős 1150](https://www.erdosproblems.com/1150) negatively. The asymptotic argument here transfers a shorter polynomial to a growing number of rows in any sufficiently large Hadamard matrix by matching column patterns up to sign.

For [Erdős 307](https://www.erdosproblems.com/307), changing the reference sum as omitted primes become known gives two unconditional restrictions on a possible solution.

| Primes on one side | Total in [Bonfioli v1.78.4](https://github.com/ElVec1o/erdos307/blob/v1.78.4/paper/erdos307.tex) | Total required here |
|---|---:|---:|
| Three | ≥211 | **≥213** |
| Four | ≥66 | **≥70** |

A separate counting argument treats the derivative cycles and the two associated square conditions. Existence remains open.

All files are in `erdos_1150_307/`. Run `python -I -B erdos_1150_307/check.py` for the finite certificates. Five pairs of independent implementations agree. The runner detects 16 deliberately altered computations, and its output is identical under optimisation and with warnings treated as errors. The analytic proofs are for review. This change includes no formal build.
