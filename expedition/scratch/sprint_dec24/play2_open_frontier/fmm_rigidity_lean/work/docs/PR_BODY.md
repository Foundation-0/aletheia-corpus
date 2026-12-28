# Lean proof: at most 32 of the 48 terms of a 4×4 formula can be integral

This adds a Lean 4.37.1 package that uses only the core library. It concerns the 48-product formula `4x4x4_m48_201.json` from gsidebottom/mat_mul, which multiplies two 4×4 matrices and has coefficients ±1/2 and ±2.

## What is proved

- The formula satisfies all 4096 Brent equations over ℚ (`q444_satisfies_brent`).

- Under any rational change of basis P, Q, R with term scalings α_t β_t γ_t = 1, a set I of integral terms satisfies |I| + |I ∩ B| ≤ 32. So |I| ≤ 32, and |I| = 32 holds only when I is the set A of 32 terms that are already integral (`q444_integrality_rigidity_32`).

- If all of A is integral after a change of basis, then each of P, Q, R is a rational multiple of an integer matrix with an integer inverse (`q444_equality_unimodular`).

- In the 40-product ⟨3,3,6⟩ formula of the same collection, no single term can be made integral (`q336_no_integral_term`).

The general lemmas hold for any commutative ring and any matrix shape:

- A six-factor trace stays the same under change of basis.

- That trace is integral for a pair of integral terms.

- There is a counting bound for conflict graphs.

- A normalizer lemma: X with every X(i,r) X⁻¹(s,j) integral is a scaled integer matrix with an integer inverse.

## How it is checked

- The finite facts are evaluated by the kernel with `decide +kernel`: 256 conflict traces equal to 1/2, the 4096 Brent equations, and three 16×16 integer bases with integer inverses. Nothing relies on `native_decide`.

- Core `Rat` and the core gcd lemmas use the axiom of choice in 4.37.1. So the package defines ℚ as a quotient of fractions and proves Bézout from scratch.

- `AxiomAudit.lean` fails if any declaration in the package uses an axiom other than `propext` and `Quot.sound`.

```sh
lake build --wfail
lake env lean AxiomAudit.lean
```

## Limits

- The result covers this formula and its change-of-basis orbit only.

- The step from "integer inverse" to "determinant ±1" is not stated in Lean.

- The bound and the certificates come from an earlier computational study, and this package checks them in Lean. It is not a new bound.

## Source

The formulas come from gsidebottom/mat_mul at commit a39a5b6c, under Apache-2.0. A copy of the license is in `LICENSE.mat_mul`.
