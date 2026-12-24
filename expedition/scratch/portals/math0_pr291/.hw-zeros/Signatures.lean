import HasseWeilZerosDraft
open Math0.HasseWeilZeros Math0.HasseWeilFE
variable (E : WeierstrassCurve ℚ) [e : E.IsElliptic]
local notation "F" => Lambda (level E) (L E)
#check (@continuation E e : 1 < level E ∧ (sign E = 1 ∨ sign E = -1) ∧ Realized E (level E) (sign E) (L E) ∧
  (∀ z, AnalyticAt ℂ (L E) z) ∧ (∀ z, AnalyticAt ℂ F z) ∧ (∀ s : ℂ, 3 / 2 < s.re → L E s = E.LSeries s) ∧
  ∀ s, F (2 - s) = sign E * F s)
#check (@LSeries_ne_zero_of_three_halves_lt E e : ∀ {s : ℂ}, 3 / 2 < s.re → E.LSeries s ≠ 0 ∧ L E s ≠ 0 ∧ F s ≠ 0)
#check (@lambda_ne_zero_outside_critical_strip E e : ∀ {s : ℂ}, s.re < 1 / 2 ∨ 3 / 2 < s.re → F s ≠ 0)
#check (@lambda_zero_mem_critical_strip E e : ∀ {s : ℂ}, F s = 0 → 1 / 2 ≤ s.re ∧ s.re ≤ 3 / 2)
#check (@trivial_zeros_iff E e : ∀ {s : ℂ}, s.re < 1 / 2 → (L E s = 0 ↔ ∃ k : ℕ, s = -(k : ℂ)))
#check (@trivial_zero_simple E e : ∀ k : ℕ, L E (-k) = 0 ∧ analyticOrderAt (L E) (-k) = 1 ∧ deriv (L E) (-k) ≠ 0)
#check (@trivial_zero_deriv E e : ∀ k : ℕ, deriv (L E) (-k) = F (-k) * (arch (level E) (-k))⁻¹ * ((-1 : ℂ) ^ k * k.factorial))
#check (@lambda_reflect_eq_zero_iff E e : ∀ s : ℂ, F (2 - s) = 0 ↔ F s = 0)
#check (@analyticOrderAt_lambda_reflect E e : ∀ s : ℂ, analyticOrderAt F (2 - s) = analyticOrderAt F s)
#check (@analyticOrderAt_lambda_ne_top E e : ∀ s : ℂ, analyticOrderAt F s ≠ ⊤)
