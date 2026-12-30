import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.ThetaModel
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex

private theorem ex_add_intCast (z : ℂ) (m : ℤ) : ex (z + m) = ex z := by
  simp only [ex, mul_add, Complex.exp_add]
  have h : Complex.exp (2 * Real.pi * I * m) = 1 := by
    rw [show (2 * Real.pi * I * m : ℂ) = m * (2 * Real.pi * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [h, mul_one]

private theorem shifted_sub_eq {g L : ℕ} (y k : NN g → ℤ) (n : Fin g → ℤ) :
    (fun j => (((n + fun j => 2 * (L : ℤ) * k (.inr j)) j : ℤ) : ℂ) -
        ((y (.inr j) : ℂ) / L + 2 * L * k (.inr j))) =
      fun j => (n j : ℂ) - (y (.inr j) : ℂ) / L := by
  funext j
  simp only [Pi.add_apply]
  push_cast
  ring

private theorem thT_add_shift {g L : ℕ} (τ : Pt g) (y k : NN g → ℤ) (hL : 0 < L) (n : Fin g → ℤ) :
    thT τ (fun i => (y i : ℂ) / L + 2 * L * k i) (n + fun j => 2 * (L : ℤ) * k (.inr j)) =
      thT τ (fun i => (y i : ℂ) / L) n := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have key : ∀ (E E' : ℂ) (m : ℤ), E' = E + m → ex E' = ex E := by
    rintro E E' m rfl
    exact ex_add_intCast E m
  simp only [thT, shifted_sub_eq]
  refine key _ _ (∑ j, (2 * L * n j * k (.inl j) - y (.inr j) * k (.inl j) + k (.inr j) * y (.inl j) +
    2 * L ^ 2 * k (.inr j) * k (.inl j))) ?_
  rw [add_assoc, add_assoc, add_assoc]
  congr 1
  simp only [dotProduct]
  push_cast
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

theorem theta_moment_invariant_characteristic_shift : M1a := by
  intro g L τ y k hL
  set c : Fin g → ℤ := fun j => 2 * (L : ℤ) * k (.inr j)
  constructor
  · rw [thC, thC, ← (Equiv.addRight c).tsum_eq]
    simp only [Equiv.coe_addRight]
    exact tsum_congr fun n => thT_add_shift τ y k hL n
  · funext j
    rw [thetaFirstMoment, thetaFirstMoment, ← (Equiv.addRight c).tsum_eq]
    simp only [Equiv.coe_addRight]
    refine tsum_congr fun n => ?_
    rw [thT_add_shift τ y k hL n]
    congr 1
    exact congrFun (shifted_sub_eq (L := L) y k n) j

end SiegelZilberPink.AxSchanuelOnArc
