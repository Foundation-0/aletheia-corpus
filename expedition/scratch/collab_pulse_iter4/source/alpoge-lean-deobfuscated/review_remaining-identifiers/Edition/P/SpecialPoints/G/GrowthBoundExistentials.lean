/- Reading edition
Provides lifting lemmas for existential Ackermann-level bounds and converts a polynomial
growth bound into an explicit exponent a with f(x) ≤ xᵃ for all x ≥ 2.
-/

import P.SpecialPoints.P.PolynomialGrowthOfRealFunctions

set_option autoImplicit false
namespace PureShimuraBounds2.Schedule
variable {R j k : ℕ} {f : ℝ → ℝ} {P : ℕ → Prop}
theorem ignoreExtra (h : ∃ c ≤ A j R, P c) (e : j ≤ k := by decide) : ∃ c ≤ A k R, P c := h.imp fun _ p => ⟨Setup6.up p.1 e, p.2⟩
theorem exists_le_ack_add (h : ∃ c ≤ A j (A k R), P c) : ∃ c ≤ A (j + k) R, P c := Setup6.A_comp_eq_add ▸ h
variable (B : ScaleAtLeast65536 R)
include B
theorem hStep16 : PolynomialGrowth2 (A j R) fun _ => 3 := growth_const2 B (a := 3) (Setup6.constantLift B (by decide))
theorem prob {a : ℝ} (h : |a| ≤ R) : PolynomialGrowth2 (A j R) fun _ => |a| := fun x p =>
  ((abs_abs a).trans_le h).trans ((le_abs_self _).trans (growth_const2 B (Setup6.standardProductBasis le_rfl) x p))
theorem hRBound7 (h : PolynomialGrowth2 (A j R) f) : ∃ a ≤ A (j + 1) R, ∀ x, 2 ≤ x → f x ≤ x ^ a := ⟨2 * A j R, Setup6.segmentProfile B (Setup6.constantLift B (by decide)) le_rfl,
  fun x p => (le_abs_self _).trans ((h x (by linarith)).trans (by rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) _))⟩
end PureShimuraBounds2.Schedule
