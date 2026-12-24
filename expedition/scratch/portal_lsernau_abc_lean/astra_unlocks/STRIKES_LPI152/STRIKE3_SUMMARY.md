# Strike 3 · LPI-152

`ManyTermsUnlocks.lean` compiled with Lean 4.36.0 in abc-lean at `6b1a33c`.

## Theorems
- `sparse_overlap n d` is unconditional via `Theorems.erdos_szemeredi_three_sets`.
  Over degree-d number fields take N ≥ T(n,d), |X ∩ Y|, |B|, |C| ≤ N, nonempty B,C and 0 ∉ Y ∪ C.
  For L > 0, |X+B| ≤ L|B| and |YC| ≤ L|C| imply |X ∩ Y| < L N^(1/(n+1)).
- `four_uniform` proves finiteness of positive primitive x ∈ ℕ⁴ with x₀ᵏ + x₁ᵏ + x₂ᵏ = x₃ᵏ for some k = 7 or k ≥ 9.
  `ManyTerms.four_high_of_abc` uses only `AbcManyTerms` for k ≥ 13, with ε = 1/5 and 5k > 64.
  `four_uniform_of_abc` additionally uses `Theorems.fermat_surface_effective` over ℚ for 7 and 9–12.
  The surface theorem omits 8. The integer abc estimate alone gives no gap for k ≤ 12.
- `factorial_three_high` proves finiteness of pairs 1 < a < b with 1 + a! + b! = yᵏ for some natural y and k ≥ 4.
  `ManyTerms.factorial_bound_of_abc` gives yᵏ ≤ K⁸ 4^(28b) with a uniform existential natural K.
  It takes ε = 1/2, rounds the abc constant up and uses rad(a! b!) ≤ 4ᵇ. No numerical K is claimed.
  `factorial_three_high_of_abc` applies factorial growth to that bound.
- Both finiteness theorems are unconditional here via `@Theorems.abc_many_terms`.
  The signed vectors have joint gcd one. Positivity excludes every nonempty proper zero subsum.

## Verification and math0
- The locked `lake env lean` check exited 0 with no warnings or proof placeholders.
- All 14 `#print axioms` reports, including private helpers, returned exactly `[propext, Classical.choice, Quot.sound]`.
- The checked Lean file has SHA-256 `46cfdf092a7448df9e7c8a578967c24718ca1d0e3e04712720b1545fdc3676a0`.
- Stage under `studies/abc-erdos-closures/lean/` with the pinned abc-lean dependency.
- Preserve the surface import and the exponent restriction in the PR statement.
