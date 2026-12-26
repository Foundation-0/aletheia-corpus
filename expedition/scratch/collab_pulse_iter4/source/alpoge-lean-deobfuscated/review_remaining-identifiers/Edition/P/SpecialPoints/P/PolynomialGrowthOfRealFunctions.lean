/- Reading edition
Defines when a real function satisfies |f(x)| ≤ (x+2)^c on x ≥ 0 and proves closure under
constants, sums, products and powers with Ackermann-level exponent bookkeeping.
-/

import P.SpecialPoints.A.AckermannIterationArithmetic

set_option autoImplicit false
namespace PureShimuraBounds2.Schedule
def rowSchedule {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def PolynomialGrowth2 (c : ℕ) (f : ℝ → ℝ) : Prop := ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c
variable {R j a c c' : ℕ} {f g : ℝ → ℝ}
theorem PolynomialGrowth2.mono (h : PolynomialGrowth2 c f) (l : c ≤ c') : PolynomialGrowth2 c' f := fun x p => (h x p).trans (pow_le_pow_right₀ (by linarith) l)
variable (B : ScaleAtLeast65536 R)
include B
theorem growth_id : PolynomialGrowth2 (A j R) fun x => x := PolynomialGrowth2.mono (c := 1) (fun x p => by rw [abs_of_nonneg p]; linarith) (Setup6.constantLift B (by decide))
theorem growth_const2 (h : a ≤ A j R) : PolynomialGrowth2 (A j R) fun _ => a := PolynomialGrowth2.mono (fun x p => (Nat.abs_cast a).trans_le
  (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (by linarith) _))) h
theorem weight_polynomial_matrix_bound : PolynomialGrowth2 (A j R) fun _ => 1 := by simpa using growth_const2 B (a := 1) (Setup6.constantLift B (by decide))
theorem two_pow_mono : PolynomialGrowth2 (A j R) fun _ => 2 := growth_const2 B (a := 2) (Setup6.constantLift B (by decide))
theorem growth_add2 (p : PolynomialGrowth2 (A j R) f) (q : PolynomialGrowth2 (A j R) g) : PolynomialGrowth2 (A (j + 1) R) fun x => f x + g x := PolynomialGrowth2.mono (c := A j R + 1) (fun x h =>
  (abs_add_le _ _).trans (by rw [pow_succ]; nlinarith [p x h, q x h, mul_nonneg h ((abs_nonneg _).trans (p x h))]))
  (Setup6.ad B le_rfl (Setup6.constantLift B (by decide)))
theorem pm (p : PolynomialGrowth2 (A j R) f) (q : PolynomialGrowth2 (A j R) g) : PolynomialGrowth2 (A (j + 1) R) fun x => f x * g x := PolynomialGrowth2.mono (fun x h => by
  rw [abs_mul, pow_add]; exact mul_le_mul (p x h) (q x h) (abs_nonneg _) ((abs_nonneg _).trans (p x h))) (Setup6.ad B le_rfl le_rfl)
theorem scale2 (p : PolynomialGrowth2 (A j R) f) (h : a ≤ A j R) : PolynomialGrowth2 (A (j + 1) R) fun x => f x ^ a := PolynomialGrowth2.mono (fun x q => by
  rw [abs_pow, pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (p x q) a) (Setup6.segmentProfile B le_rfl h)
end PureShimuraBounds2.Schedule
