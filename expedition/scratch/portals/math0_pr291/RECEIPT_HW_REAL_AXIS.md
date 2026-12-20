# Hasse–Weil over ℚ · Real axis and zeros
- [Draft](HasseWeilRealAxisDraft.lean) compiled under Lean 4.34.1 with `-DautoImplicit=false -DwarningAsError=true`. No warnings, proof gaps or custom axioms.
- [`leanchecker -v HasseWeilRealAxisDraft`](.hw-realaxis/HasseWeilRealAxisDraft.leanchecker.log) replayed the module with RC=0.
- [`#print axioms`](.hw-realaxis/Axioms.log) returned exactly `[propext, Classical.choice, Quot.sound]` for all 16 theorems.
- [Import audit](.hw-realaxis/audit.log) found exactly the 1,378 OAI modules of FE and Zeros, all within the 1,405 of pinned `HasseWeilRat`. No WeakBSD.
- [Lean checked these signatures](.hw-realaxis/Signatures.log) with ellipticity as the only curve hypothesis.

```lean
import HasseWeilRealAxisDraft
open Math0.HasseWeilFE Math0.HasseWeilZeros Math0.HasseWeilRealAxis
variable (E : WeierstrassCurve ℚ) [e : E.IsElliptic]
local notation "F" => Lambda (level E) (L E)
#check (@L_conj E e : ∀ s : ℂ, L E (starRingEnd ℂ s) = starRingEnd ℂ (L E s))
#check (@lambda_conj E e : ∀ s : ℂ, F (starRingEnd ℂ s) = starRingEnd ℂ (F s))
#check (@L_real_im E e : ∀ t : ℝ, (L E t).im = 0)
#check (@lambda_real_im E e : ∀ t : ℝ, (F t).im = 0)
#check (@L_pos_of_three_halves_lt E e : ∀ {t : ℝ}, 3 / 2 < t → 0 < (L E t).re)
#check (@lambda_pos_of_three_halves_lt E e : ∀ {t : ℝ}, 3 / 2 < t → 0 < (F t).re)
#check (@lambda_real_sign_of_lt_half E e : ∀ {t : ℝ}, t < 1 / 2 → 0 < (sign E * F t).re)
#check (@deriv_L_zero_eq_LSeries_two E e : deriv (L E) 0 = sign E * ((level E : ℂ) / (4 * Real.pi ^ 2)) * E.LSeries 2)
#check (@deriv_L_zero_real_im E e : (deriv (L E) 0).im = 0)
#check (@sign_eq_one_iff_deriv_L_zero_pos E e : sign E = 1 ↔ 0 < (deriv (L E) 0).re)
#check (@sign_eq_neg_one_iff_deriv_L_zero_neg E e : sign E = -1 ↔ (deriv (L E) 0).re < 0)
#check (@trivial_zero_deriv_sign E e : ∀ k : ℕ, (deriv (L E) (-k)).im = 0 ∧ 0 < (sign E * (-1 : ℂ) ^ k * deriv (L E) (-k)).re)
#check (@analyticOrderAt_lambda_conj E e : ∀ s : ℂ, analyticOrderAt F (starRingEnd ℂ s) = analyticOrderAt F s)
#check (@analyticOrderAt_lambda_reflect_conj E e : ∀ s : ℂ, analyticOrderAt F (2 - starRingEnd ℂ s) = analyticOrderAt F s)
#check (@finite_zeros_of_abs_im_le E e : ∀ T : ℝ, Set.Finite {s : ℂ | F s = 0 ∧ |s.im| ≤ T})
#check (@finite_L_zeros_in_strip_of_abs_im_le E e : ∀ T : ℝ, Set.Finite {s : ℂ | L E s = 0 ∧ 1 / 2 ≤ s.re ∧ |s.im| ≤ T})
```
