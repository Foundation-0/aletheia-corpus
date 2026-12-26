# LPI-162 · Silverman’s quantitative non-Wieferich bound
Lean 4.36.0 signatures with `open Real Silverman`
```lean
theorem silverman_non_wieferich_lower_bound {a : ℕ} (ha : 2 ≤ a) {X : ℝ} (hx : X₀ a ≤ X) :
    log X / (12 * log a) ≤ ((primes a X).card : ℝ)
theorem infinitely_many_non_wieferich {a : ℕ} (ha : 2 ≤ a) :
    {p : ℕ | p.Prime ∧ ¬ p ∣ a ∧ ¬ p ^ 2 ∣ a ^ (p - 1) - 1}.Infinite
theorem infinitely_many_non_wieferich_base2 :
    {p : ℕ | p.Prime ∧ ¬ p ∣ 2 ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1}.Infinite
```
`primes a X` filters the naturals through ⌊X⌋₊ by the displayed predicate, including 2 when eligible.
`D = 2^(2^101)` and `X₀ a = exp (12 * (2 * log a + 4 * D / 3))`.
`Silverman.finite_bound` counts distinct primes by bounding each prime’s total contribution by M log a using its multiplicative order.
Law-4 scope — imports `Theorems.Abc` and `Theorems.Bridge.Radical` from abc-lean@6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
The proof uses `Theorems.abc_explicit 1`. Infinitude already appears in PrimeFactors.lean and here follows from the count. No independent ABC proof or density claim.
Lean exit 0. Module replay `leanchecker -v WieferichCount` exit 0. Full `leanchecker --fresh -v WieferichCount` pending.
Each of the three `#print axioms` reports exactly `[propext, Classical.choice, Quot.sound]`. Zero sorry, admit, or custom axiom declarations.
A local constructor-name style linter override avoids recursion in `real_bound`. Kernel checks remain enabled.
Python 3× R4 passed with exact coefficients, 37 rows, 2409 columns and no bare asserts. The enormous threshold is checked symbolically.
WieferichCount.lean SHA-256 `25096c197cd59a98efbe403822ce0821e1c35b8e60ff4ed2d14d8710f49bc3fb`
verify_wieferich_threshold.py SHA-256 `f25ff89b1cca3f441be7abcca5cd483b8de23b60a57ac6313aa24e8b4808b3e1`
