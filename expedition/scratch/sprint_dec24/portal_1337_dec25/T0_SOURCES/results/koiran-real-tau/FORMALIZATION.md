# Lean formalization: unrestricted gaps (headline theorem of `LOWER.md`)

Status: the first theorem of the landing page ("Unrestricted gaps", `LOWER.md`) is
formalized in Lean 4 with Mathlib, with the `{0,1}` coefficients expressed as distinct
subset sums. There is no `sorry`, no custom axiom and no native computation. `#print axioms KoiranRealTau.koiran_real_tau` reports only `propext`,
`Classical.choice` and `Quot.sound`.

Source: [`lean/Conjectures/KoiranRealTau.lean`](../../lean/Conjectures/KoiranRealTau.lean) (main theorem) and the modules in
`lean/Conjectures/KoiranRealTau/`: `Analysis`, `Exponents`, `FiniteDiff`, `Encode`,
`ArctanLower`, `Points`, `Dominance`, `Counting`, `Signs`, `Assemble`.

## Statement formalized

The statement of `KoiranRealTau.koiran_real_tau`:

**Lean excerpt**

```lean
theorem koiran_real_tau (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ ε : ℝ, 0 < ε → ∃ a b : Fin k → ℕ,
      (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ Function.Injective a ∧ Function.Injective b ∧
      (∀ i j, a i ≠ b j) ∧
      (∀ x ∈ Set.range a ∪ Set.range b, ∀ y ∈ Set.range a ∪ Set.range b, (x : ℝ) < (1 + ε) * y) ∧
      ∑ i, a i = ∑ i, b i ∧
      (∀ S T : Finset (Fin k), ∑ i ∈ S, a i = ∑ i ∈ T, a i → S = T) ∧
      (∀ S T : Finset (Fin k), ∑ i ∈ S, b i = ∑ i ∈ T, b i → S = T) ∧
      ∃ R : Finset ℝ, (∀ x ∈ R, 0 < x ∧ ∏ i, (1 + x ^ a i) - ∏ i, (1 + x ^ b i) = 0) ∧
        (2 / Real.pi ^ 2 - δ) * k * Real.log k ≤ R.card
```

In words: for every `δ > 0` there is `K` such that for every `k ≥ K` and every `ε > 0` there
are positive integers `a_i`, `b_i` (`i < k`), all `2k` of them pairwise distinct (so the two
products are different polynomials), with all exponents within a factor `1 + ε` of each other,
with `sum a_i = sum b_i` (equal degree), with distinct subset sums for the `a_i` and for the
`b_i` (equivalently both products have coefficients in `{0,1}`), such that
`prod (1 + x^{a_i}) - prod (1 + x^{b_i})` has at least `(2/pi^2 - delta) k log k` distinct
positive real roots. This is the `(2/pi^2 - o(1)) k log k` lower bound of `LOWER.md`, with the
`o(1)` error made explicit as a quantifier over `delta` and uniform in `epsilon`.

## Proof outline (as formalized)

1. `Analysis`: asymptotics of the iterated derivative of `1/(1+exp(exp z))` on the real line
   from its poles at `log((2j+1) pi) +- i pi/2` (Cauchy estimates on circles).
2. `Exponents`: exponent encoding (`aE`, `bE`), injectivity, distinct subset sums, equal sums,
   and two-sided bounds.
3. `FiniteDiff`, `Encode`: the finite difference of order `n` converges to the iterated
   derivative; sign changes of the difference give roots of `F` in `(0,1)` (intermediate value
   theorem, finite set of disjoint intervals).
4. `ArctanLower`, `Points`, `Dominance`, `Counting`: test points where the leading terms
   alternate in sign and dominate the error, and the count of at least
   `(2/pi^2 - o(1)) k log k / 2` of them.
5. `Signs`, `Assemble`, `KoiranRealTau.lean`: choice of `M`, then `L`, reflection `x -> 1/x`
   of roots (equal degrees), and the final count.

## Not formalized

- `COMPARABLE.md` (upper bound for comparable exponents) and the divisibility-chain and
  dyadic theorems of `PROOF.md`.
- The equivalence of distinct subset sums with `{0,1}` coefficients is not stated as a Lean theorem.
- Koiran's real tau conjecture itself, which remains open. The theorem rules out a linear root
  bound in the expression size and is compatible with a polynomial bound.

## Checks

- `lake build Conjectures.KoiranRealTau` succeeds, and the module is imported by
  `lean/Conjectures.lean` and registered in `lean/ProofAudit.lean` and `scripts/verify_lean.sh`.
- `#print axioms KoiranRealTau.koiran_real_tau` gives `[propext, Classical.choice, Quot.sound]`.
- No occurrence of `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`; no `import Mathlib`.
- An agent reviewed the statement adversarially against `LOWER.md`. This is not independent
  human review.
