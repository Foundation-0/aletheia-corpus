import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Matrix Module
namespace LatticeMetamaterials
noncomputable section

variable {ι : Type} [Fintype ι]

/-- At a joint the two outward directions on each line are opposites. -/
theorem affine_node_balance (t : ι → ℝ) (n : ι → Fin 2 → ℝ)
    (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    (∑ i, (t i * (n i ⬝ᵥ (ε *ᵥ n i))) • n i) +
    (∑ i, (t i * ((-n i) ⬝ᵥ (ε *ᵥ (-n i)))) • (-n i)) = 0 := by
  simp [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, Finset.sum_neg_distrib]

/-- Twice the axial energy. Equilibrium makes the virtual work of
every periodic fluctuation vanish. Its remaining quadratic cost is nonnegative. -/
theorem affine_minimum (v a d : ι → ℝ) (hv : ∀ i, 0 ≤ v i)
    (balance : ∑ i, v i * a i * d i = 0) :
    (∑ i, v i * a i ^ 2) ≤ ∑ i, v i * (a i + d i) ^ 2 := by
  have h : 0 ≤ ∑ i, v i * d i ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hv i) (sq_nonneg _))
  have e : (∑ i, v i * (a i + d i) ^ 2) =
      (∑ i, v i * a i ^ 2) + 2 * (∑ i, v i * a i * d i) + ∑ i, v i * d i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  linarith

/-- A split along each fixed direction preserves every tensor component.
Here p is the product of four direction cosines. -/
theorem bracing_invariance (v w p : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, (v i / (1 + w i) * p i + v i * w i / (1 + w i) * p i)) =
    ∑ i, v i * p i := by
  apply Finset.sum_congr rfl
  intro i _
  have hn : 0 < 1 + w i := by linarith [hw i]
  field_simp

/-- Equal shares on axes at 0, 60 and 120 degrees. The odd terms cancel. -/
theorem equal_share_moduli (r : ℝ) (hr : 0 < r) :
    let c11 := r / 3 * (1 + 1 / 16 + 1 / 16)
    let c22 := r / 3 * (0 + 9 / 16 + 9 / 16)
    let c12 := r / 3 * (0 + 3 / 16 + 3 / 16)
    c11 = 3*r/8 ∧ c22 = 3*r/8 ∧ c12 = r/8 ∧
    c11 - c12^2/c22 = r/3 ∧ c12/c22 = 1/3 := by
  dsimp
  refine ⟨by ring, by ring, by ring, ?_, ?_⟩ <;> field_simp <;> ring

/-- The test strain has longitudinal component 1 and transverse component -1/3.
The projected strain along n is (4 (e dot n)^2 - 1)/3 for unit n. -/
def trial (x : ℝ) := ((4*x^2 - 1)/3)^2

theorem rotation_sum (x y : ℝ) (h : x^2 + y^2 = 1) :
    trial x + trial ((x + Real.sqrt 3*y)/2) + trial ((x - Real.sqrt 3*y)/2) = 1 := by
  have e : (Real.sqrt 3*y)^2 = 3*(1-x^2) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith
  unfold trial
  generalize Real.sqrt 3 * y = z at *
  have a : z^4 = (3*(1-x^2))^2 := by rw [show z^4 = (z^2)^2 by ring, e]
  linear_combination a / 9 * 2 + (12*x^2 - 4) / 9 * e

/-- Isotropy gives the same relaxed modulus in every loading direction.
The variational hypothesis bounds it by each admissible affine trial energy. -/
theorem rotational_upper_bound (v x y : ι → ℝ) (E : ℝ)
    (unit : ∀ i, x i ^ 2 + y i ^ 2 = 1)
    (variational : ∀ a b : ℝ, a^2 + b^2 = 1 →
      E ≤ ∑ i, v i * trial (a*x i + b*y i)) :
    E ≤ (∑ i, v i) / 3 := by
  have ht : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have ha := variational 1 0 (by norm_num)
  have hb := variational (1/2) (Real.sqrt 3/2) (by nlinarith)
  have hc := variational (1/2) (-Real.sqrt 3/2) (by nlinarith)
  have h := add_le_add (add_le_add ha hb) hc
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at h
  have e (i : ι) : v i * trial (1*x i + 0*y i) +
      v i * trial (1/2*x i + Real.sqrt 3/2*y i) +
      v i * trial (1/2*x i + -Real.sqrt 3/2*y i) = v i := by
    rw [← mul_add, ← mul_add, one_mul, zero_mul, add_zero,
      show 1/2*x i + Real.sqrt 3/2*y i = (x i + Real.sqrt 3*y i)/2 by ring,
      show 1/2*x i + -Real.sqrt 3/2*y i = (x i - Real.sqrt 3*y i)/2 by ring,
      rotation_sum _ _ (unit i), mul_one]
  simp_rw [e] at h
  linarith

/-- Compatibility entries convert periodic displacement coordinates into bar strains.
Equilibrium at every free coordinate implies the global minimum at zero fluctuation. -/
theorem equilibrium_minimizes {J : Type} [Fintype J] (B : ι → J → ℝ)
    (v a : ι → ℝ) (u : J → ℝ) (hv : ∀ i, 0 ≤ v i)
    (equilibrium : ∀ j, ∑ i, v i * a i * B i j = 0) :
    (∑ i, v i * (a i)^2) ≤ ∑ i, v i * (a i + ∑ j, B i j * u j)^2 := by
  apply affine_minimum _ _ _ hv
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_mul, equilibrium, zero_mul]

/-- A relaxed uniaxial experiment allows transverse strain t and a periodic
displacement u. Isotropy means each unit loading direction has minimum E.
It suffices that these unsheared trials be admissible, even if shear is free. -/
theorem relaxed_pin_bound {J : Type} [Fintype J] (B : ι → J → ℝ)
    (v x y : ι → ℝ) (E : ℝ) (unit : ∀ i, x i ^ 2 + y i ^ 2 = 1)
    (minimum : ∀ a b : ℝ, a^2 + b^2 = 1 → ∀ (t : ℝ) (u : J → ℝ),
      E ≤ ∑ i, v i * ((a*x i + b*y i)^2 + t*(b*x i - a*y i)^2 + ∑ j, B i j * u j)^2) :
    E ≤ (∑ i, v i) / 3 := by
  apply rotational_upper_bound v x y E unit
  intro a b hab
  refine (minimum a b hab (-1/3) 0).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, trial]
  congr 2
  have h : (a*x i+b*y i)^2 + (b*x i-a*y i)^2 = 1 := by
    calc
      _ = (a^2+b^2)*(x i^2 + y i^2) := by ring
      _ = 1 := by rw [hab, unit i, mul_one]
  linarith

theorem truss_below_hs (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) :
    r/3 < r/(3-2*r) := by
  apply (div_lt_div_iff₀ (by norm_num : (0:ℝ) < 3) (by linarith : 0 < 3-2*r)).mpr
  nlinarith [sq_pos_of_pos h0]

theorem rank_independent_of_weight {b d : ℕ} (B : Matrix (Fin b) (Fin d) ℚ)
    (w : Fin b → ℚ) (hw : ∀ e, 0 < w e) : (diagonal w * B).rank = B.rank := by
  apply rank_mul_eq_right_of_det_ne_zero
  rw [det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hw i).ne')

theorem nullity {b d : ℕ} (B : Matrix (Fin b) (Fin d) ℚ) :
    B.rank + finrank ℚ (LinearMap.ker B.mulVecLin) = d := by
  simpa [Matrix.rank] using B.mulVecLin.finrank_range_add_finrank_ker

/-- Self stresses and zero modes are actual kernels, including translations. -/
theorem maxwell_calladine {b j : ℕ} (B : Matrix (Fin b) (Fin (2*j)) ℚ) :
    (b : ℤ) - 2*j = (finrank ℚ (LinearMap.ker Bᵀ.mulVecLin) : ℤ) -
      finrank ℚ (LinearMap.ker B.mulVecLin) := by
  have s := nullity Bᵀ
  rw [rank_transpose] at s
  have m := nullity B
  omega

theorem stiffness_after_brace_loss (r w : ℝ) (hw : 0 ≤ w) :
    (1 - w/(1+w)) * (r/3) = r/(3*(1+w)) := by
  have hp : 0 < 1+w := by linarith
  field_simp
  ring

/-- Twice the relaxed unit-extension energy with any surviving passive braces
is bounded below by the intact backbone minimum. -/
theorem residual_lower_bound {U : Type} (r w : ℝ) (hw : 0 ≤ w)
    (backbone extra : U → ℝ) (u : U)
    (minimum : ∀ z, (1 - w/(1+w)) * (r/3) ≤ backbone z)
    (passive : ∀ z, 0 ≤ extra z) :
    r/(3*(1+w)) ≤ backbone u + extra u := by
  rw [← stiffness_after_brace_loss r w hw]
  exact (minimum u).trans (le_add_of_nonneg_right (passive u))

end
end LatticeMetamaterials
#print axioms LatticeMetamaterials.affine_node_balance
#print axioms LatticeMetamaterials.affine_minimum
#print axioms LatticeMetamaterials.bracing_invariance
#print axioms LatticeMetamaterials.equal_share_moduli
#print axioms LatticeMetamaterials.rotation_sum
#print axioms LatticeMetamaterials.rotational_upper_bound
#print axioms LatticeMetamaterials.truss_below_hs
#print axioms LatticeMetamaterials.rank_independent_of_weight
#print axioms LatticeMetamaterials.nullity
#print axioms LatticeMetamaterials.maxwell_calladine
#print axioms LatticeMetamaterials.stiffness_after_brace_loss
#print axioms LatticeMetamaterials.residual_lower_bound
#print axioms LatticeMetamaterials.equilibrium_minimizes
#print axioms LatticeMetamaterials.relaxed_pin_bound
