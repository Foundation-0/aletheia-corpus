# Exact bedrock theorems · Lean 4.36.0 · 11 December 2026
Local repository `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3s-why-bedrock-lean4`
Clean commit `57a59055c5102cc2ed1baa1d7f257503cb48f479` on main. No remotes or pushes.
Replay `./scripts/check.sh` under the shared build lock, one target at a time.

- Pure Init library, 21 modules and 1,396 declarations. No Mathlib, added axioms, proof holes or native decisions.
- 607 explicit source theorems, 543 public. All 694 compiled theorems including generated and private proofs passed literal `#print axioms` with [].
- The expression audit found 575 proposition binders and 0 unused. Every package declaration had empty axiom closure.
- Cold build RC 0. `leanchecker --fresh BedrockTheorems` RC 0, peak RSS 591,420 KiB.
- Independent integer and Fraction oracle, R5 structural mutations killed 62/62 (100%), no bare assertions.
- Python 3.14.8, three `-I -B` runs plus `-I -O -B` and `-I -B -W error` had identical stdout.
- stdout SHA-256 `44f76ba93b1b01026b6372570ae4809f66fd39fb648ecac24b022d28a499e30d`
- SHA256SUMS digest `ffae5a3f78ea62b57ddf8660064b5e48635aed1a94a29fffb2e98edecf2cf0f1`. All 32 other tracked files passed.

A. Given Hadamard order h ≥ 2 and d ≥ 2, M(2h^d) = 2h^d, with both Gram conventions, determinant and internal packing upper bound.
Width n gives order n+1 and squared bound n^n(2n+1). For n = 2^t p^a, t ≥ 2, a ≥ 1, p odd prime, integrality iff a = 1 and p = 2^(t−1) ± 1, or (t,p,a) = (4,3,2). Width 144 passes with root 17. No design is inferred.
B. Three K₅−e pairs form K₆−K₃. Pair tests plus r₁₂r₁₃r₂₃ = q₁q₂q₃ characterize consistency for representable signed heights, including zeros. The wrong cycle gives −4.
C. Arbitrary-node interpolation, weighted secant projection, confluent binomials, strict mixed-power gaps and rational grid separation. The measured contrast 102 and power-shell contrast −22 have opposite signs.
D. Hankel and Loewner factorization, exact activity iff and rank drop. The four samples give 1/5400. The r-minor uses 2r Loewner samples. Observing the larger minor generally takes 2r+2 samples or 2r+1 Hankel moments.
E. Vanishing ordered coefficients from degree two characterizes chords. Equal endpoints are essential for Nᵢ^L = 0. Sharp chains and reversed-order controls are proved. Paired Cayley preserves products and Grams wherever defined, explicitly for all rational planar parameters.
