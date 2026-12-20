# math0 #291 · Analytic parity and rational modularity
- Lean 4.34.1 compiled both drafts unchanged with `-DautoImplicit=false -DwarningAsError=true`. Neither draft has warnings, `sorry` or custom axioms.
- `leanchecker -v HasseWeilParityDraft` exited 0. `leanchecker -v ModularityRatDraft` exited 0.
- `#print axioms` returned exactly `[propext, Classical.choice, Quot.sound]` for each of the 15 explicitly declared public theorems, including all four below.
- Both drafts transitively import the same 1,378 OAI modules, with zero outside the 1,405-module `HasseWeilRat` closure of math0 #291.
- [All 15 checked signatures](.hw-parity/Signatures.log) · [Parity log](.hw-parity/HasseWeilParityDraft.reimport.log) · [Modularity log](.hw-parity/ModularityRatDraft.reimport.log)

```lean
import HasseWeilParityDraft
import ModularityRatDraft
open Math0.HasseWeilFE Math0.ModularityRat CongruenceSubgroup WeierstrassCurve Polynomial
#check (@Math0.HasseWeilParity.analyticParity : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
  ∃ (N : ℕ) (w : ℂ) (L : ℂ → ℂ), 1 < N ∧ (w = 1 ∨ w = -1) ∧ (∀ z, AnalyticAt ℂ L z) ∧
  (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ s, Lambda N L (2 - s) = w * Lambda N L s) ∧
  analyticOrderAt L 1 ≠ ⊤ ∧ (-1 : ℂ) ^ analyticOrderNatAt L 1 = w ∧ (w = -1 → L 1 = 0))
#check (@Math0.HasseWeilParity.rootNumber_neg_one_vanishes : ∀ {N : ℕ} {L : ℂ → ℂ} {w : ℂ},
  0 < N → AnalyticAt ℂ L 1 → (∀ s, Lambda N L (2 - s) = w * Lambda N L s) →
  w = -1 → Lambda N L 1 = 0 ∧ L 1 = 0)
#check (@Math0.ModularityRat.modularity_rat : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
  ∃ (N : ℕ+) (f : CuspForm (Gamma0 N) 2), 1 < (N : ℕ) ∧ IsNormalisedWidth1Eigenform N f ∧
  ∀ p : ℕ, p.Prime → (N : ZMod p) ≠ 0 → width1Coeff f p = E.eulerAp p)
#check (@WeierstrassCurve.eulerAp_of_goodReduction : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (p : ℕ) [Fact p.Prime], ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p] →
  E.eulerAp p = (p : ℤ) + 1 - Nat.card ((((E.baseChange ℚ_[p]).minimal ℤ_[p]).reduction ℤ_[p]).map
  PadicInt.residueField.toRingHom).toProjective.Point)
```

Parity concerns the analytic order at 1 using the removable completion. The proof makes no claim about algebraic rank.
Modularity uses width one and the minimal local Euler polynomial. The good-reduction count includes infinity.
`modularity_rat_all` identifies the primes dividing the level with the bad primes. Equality with the arithmetic conductor remains unproved here.
