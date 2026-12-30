module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace AbcFoundations

private theorem integrable_pow_mul_exp (n : ℕ) : Integrable fun x : ℝ => x ^ n * Real.exp (-(1 / 2) * x ^ 2) := by
  simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (s := n) (by norm_num)
    (neg_one_lt_zero.trans_le (Nat.cast_nonneg n))

private theorem integral_pow_add_two (n : ℕ) : ∫ x : ℝ, x ^ (n + 2) * Real.exp (-(1 / 2) * x ^ 2) =
    (n + 1) * ∫ x : ℝ, x ^ n * Real.exp (-(1 / 2) * x ^ 2) := by
  have hu : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ (n + 1)) ((n + 1) * x ^ n) x := fun x => by
    simpa using hasDerivAt_pow (n + 1) x
  have hv : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -Real.exp (-(1 / 2) * x ^ 2)) (x * Real.exp (-(1 / 2) * x ^ 2)) x :=
    fun x => by
      convert (((hasDerivAt_pow 2 x).const_mul (-(1 / 2))).exp).neg using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
  have parts := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hu x) (fun x _ => hv x)
    ((integrable_pow_mul_exp (n + 2)).congr (.of_forall fun x => by simp only [Pi.mul_apply]; ring))
    (((integrable_pow_mul_exp n).const_mul (-(n + 1))).congr (.of_forall fun x => by simp only [Pi.mul_apply]; ring))
    ((integrable_pow_mul_exp (n + 1)).neg.congr (.of_forall fun x => by simp only [Pi.mul_apply, Pi.neg_apply]; ring))
  rw [← integral_neg] at parts
  rw [← integral_const_mul]
  convert parts using 3 <;> ring

theorem integrable_pow_normal (n : ℕ) : Integrable (fun z : ℝ => z ^ n) (gaussianReal 0 1) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := fun z => z) (by simp) n

theorem integral_pow_add_two_normal (n : ℕ) :
    ∫ z, z ^ (n + 2) ∂gaussianReal 0 1 = (n + 1) * ∫ z, z ^ n ∂gaussianReal 0 1 := by
  have dens : ∀ m : ℕ, ∫ z, z ^ m ∂gaussianReal 0 1 =
      (√(2 * Real.pi))⁻¹ * ∫ x : ℝ, x ^ m * Real.exp (-(1 / 2) * x ^ 2) := fun m => by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [show -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by ring]
    ring
  rw [dens, dens, integral_pow_add_two]
  ring

theorem integral_even_pow_normal (k : ℕ) :
    ∫ z, z ^ (2 * k) ∂gaussianReal 0 1 = Nat.doubleFactorial (2 * k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add_one, integral_pow_add_two_normal, ih, show 2 * k + 2 - 1 = 2 * k + 1 from rfl,
      Nat.doubleFactorial_add_one, show 2 * k - 1 = 2 * k - 1 from rfl]
    push_cast
    ring

theorem doubleFactorial_le_pow (k : ℕ) : Nat.doubleFactorial (2 * k - 1) ≤ (2 * k) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 from rfl, Nat.doubleFactorial_add_one, pow_succ']
    exact Nat.mul_le_mul (by omega) (ih.trans (Nat.pow_le_pow_left (by omega) k))

end AbcFoundations
