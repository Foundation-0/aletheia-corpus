# Strike 8 Round 2 | Decision summary

1. **A1 SHARPENED.** Finite two-sided union support is necessary and sufficient. With b shared edges use strict factors 2^(±b) when b>0 and equality when b=0. Sparse unit preferences can tie at base two. Separate row normalization can reverse a dense preference.
2. **A2 CONFIRMED.** Different local permutations coexist. Simultaneous balance on both basis cycles forces global balance. Diamond dimensions 5 × 32 and 6 × 4, with 20 maximal spaces. Domino dimensions 7 × 540 and 8 × 36, with 360 maximal spaces. Both permutations fixing the shared edge gives the extra dimension.
3. **A3 KILLED for free gauges.** Every positive rational matrix has exact shift-free rank at most two. For nonnegative summands symmetric support suffices and is necessary.
   **A3 NEW THEOREM for convex weights.** Positive stochastic examples on three and four vertices have rank exactly three. Every forward triangle difference is 5367/10000, above the two-term ceiling of 1/2 on some edge. The scalar certificate passed Lean 4.36.0 and 4.37.1.
4. **A4 SHARPENED.** The five-edge polynomial has positive roots 1/2, 1, 2. A corrected rational square has roots 1/2, 2. Two kernels attain k-2 flips for every k. Three kernels on a triangle attain exactly three affine flips or six quadratic flips.
5. **A5 SHARPENED.** For gap d>0 the exact uniform sign threshold is q^d ≥ 2^(k-1)-1. A triangle with d=1 gives 81/88 at base two and 196/183 at base three. The unrestricted factor 2^k is optimal. The report gives the fixed-gap infimum.
6. **A6 SCOPE.** N0 for standard mechanisms, N1 for the local advances and certificates. No N2 claim. Drop categorical language, unrestricted rational logarithms, arbitrary cost descent and claims about rankings including self.

## Round 3 manifest

- CycleData, TropicalMix and Tropicalization cover the inverse, potential, hinges, area, union masks, correction products and preference lift.
- SharpBound proves the four-corner inequality, threshold and finite failure family.
- Strata and ChiralityFlip cover multiset equivalence, shared-edge ranks, rational factors and degree bounds.
- Universality, ClassicalRank and Preferences separate free gauges, convex rank, two fibers and off-diagonal comparisons.
- Audit checks axioms, a planted bad proof and the fresh checker. Full Lean packaging remains Round 3 work.

## R4 receipt

All three isolated modes passed with identical bytes, empty stderr and 9/9 planted faults caught.
Stdout SHA-256 `55ef05de06d13e1739e219a34a7646c9bda05a1cc27d1fae02ceffd340c14eda`
See ASTRA_ADVERSARIAL_REPORT.md for proofs, sources, limitations and the exact Lean specification.
