/- Reading edition
Defines stacked shift matrices and integral product polynomials, expresses jet filtration
steps through multiplication matrices, and bounds their entries by explicit powers of
heights and coordinates.
-/

module

public import P.Auxiliary.I.IntegralLatticeJetMatrices
import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace PrimeDefects2
open LocalModels SubmoduleModel.Sub
variable {k : ℕ}

def stackedShiftMatrix (e e' : ℕ) : Matrix (Fin e') (Fin e × Fin (e' - e + 1)) ℤ :=
  fun r p => multMatrix (X ^ (p.2 : ℕ)) e e' r p.1

def integralProductPolynomial (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) : ℤ[X] :=
  ∏ v, linearForm (mappedLift v) 0 ^ (2 * R v)

section Field
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem map_stack_eq_iSup_map {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] (t : J → Matrix κ ι K)
    (S : J → M.Sub ι) :
    ((SubmoduleModel.Sub.stack S).map (Matrix.of fun r p => t p.2 r p.1) : M.Sub κ) =
      ⨆ j, ((S j).map (t j) : M.Sub κ) := by
  classical
  have h : ∀ j, (Matrix.of fun r p => t p.2 r p.1 : Matrix κ (ι × J) K) *
      (coordinateMatrix K fun i : ι => (i, j)).transpose = t j :=
    fun j => Matrix.ext fun r i => by simp [Matrix.mul_apply, coordinateMatrix]
  refine le_antisymm (SubmoduleModel.Sub.map_le_iff_le_comap2.2 ?_) (iSup_le fun j => ?_)
  · rw [stack_eq_inf_comap]
    refine inf_comap_le_of_sum_eq_one _ _ (sum_block_projection_eq_one K ι J) fun j => SubmoduleModel.Sub.map_le_iff_le_comap2.1 ?_
    rw [SubmoduleModel.Sub.map_map2, h]
    exact le_iSup_of_le j le_rfl
  · rw [← h, ← SubmoduleModel.Sub.map_map2]
    exact SubmoduleModel.Sub.map_mono2 _ (map_coordinate_le_stack S j)
variable (D : Data2 M k) {mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem shiftSpan_eq_map_stack (e e' : ℕ) :
    D.shiftSpan e e' = (SubmoduleModel.Sub.stack fun _ : Fin (e' - e + 1) => D.sectionSubmodule e).map (intMatrixCast K (stackedShiftMatrix e e')) := by
  rw [Data2.shiftSpan, ← map_stack_eq_iSup_map]
  congr 1
  ext
  simp [stackedShiftMatrix, multMatrix, ← pow_add, coeff_X_pow, apply_ite]
theorem intMatrixCast_product_multMatrix (hg : ∀ v, D.g v = intMatrixCast K (mappedLift v)) (e e' : ℕ) :
    intMatrixCast K (multMatrix (integralProductPolynomial mappedLift D.R) e e') = multMatrix D.productPolynomial_mul e e' := by
  have h : (integralProductPolynomial mappedLift D.R).map (Int.castRingHom K) = D.productPolynomial_mul := by
    simp [integralProductPolynomial, Data2.productPolynomial_mul, linearForm, Polynomial.map_prod, hg]
  ext r i
  simp only [intMatrixCast, Matrix.map_apply, multMatrix, ← h, coeff_mul_X_pow', Polynomial.coeff_map]
  split_ifs <;> simp
theorem supportFiltration_step_eq_matrix_image [Infinite K] (hg : ∀ v, D.g v = intMatrixCast K (mappedLift v)) {p : ℤ × ℤ}
    (hp : ((p.1 : K), (p.2 : K)) ≠ 0)
    {j : ℕ} (hj : j < 2 * D.degree2) :
    (D.supportFiltration.eval2 (p.1, p.2)).step (D.degree2 - j) =
      (((SubmoduleModel.Sub.stack fun _ => D.sectionSubmodule (j + 1)).map (intMatrixCast K (stackedShiftMatrix (j + 1) (j + 1 + 2 * D.degree2)))).comap2
        (intMatrixCast K (multMatrix (integralProductPolynomial mappedLift D.R) (j + 1) (j + 1 + 2 * D.degree2)))).map
          (intMatrixCast K (evalRow p (j + 1))) := by
  have he : evalRow ((p.1 : K), (p.2 : K)) (j + 1) = intMatrixCast K (evalRow p (j + 1)) := by
    ext; simp [evalRow]
  have hi : D.stepIndex (D.degree2 - j) = j + 1 := by
    rw [Data2.stepIndex, Int.ceil_sub_natCast, Int.ceil_natCast]; omega
  rw [D.supportFiltration_eval_step, hi, D.eval_generatedFamily_eq_diagonal _ hp, Data2.shiftPreimageFamily,
    min_eq_left (by omega), shiftSpan_eq_map_stack, intMatrixCast_product_multMatrix D hg, he]
end Field

theorem stackedShiftMatrix_entries_le_one (e e' : ℕ) : entriesBoundedBy (intMatrixCast ℚ (stackedShiftMatrix e e')) 1 := by
  intro r c
  simp only [intMatrixCast, Matrix.map_apply, stackedShiftMatrix, multMatrix, ← pow_add, coeff_X_pow]
  split_ifs <;> simp
theorem evalRow_entries_bound (p : ℤ × ℤ) (j : ℕ) :
    entriesBoundedBy (intMatrixCast ℚ (evalRow p (j + 1))) ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) := by
  intro r i
  have hi := i.2
  have h : p.1.natAbs ^ (i : ℕ) * p.2.natAbs ^ (j + 1 - 1 - i) ≤ max p.1.natAbs p.2.natAbs ^ j :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
      (Nat.pow_le_pow_left (le_max_right _ _) _)).trans_eq (by rw [← pow_add]; congr 1; omega)
  simp only [intMatrixCast, Matrix.map_apply, evalRow]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, ← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs,
    ← Nat.cast_natAbs]
  exact_mod_cast h
variable {A : ArithmeticModel} (E : ArithmeticModel.IntegralSupportData A k)

theorem integralProductPolynomial_coeff_bound (i : ℕ) :
    |(integralProductPolynomial E.mappedLift E.R).coeff i| ≤ (2 * E.H) ^ (2 * E.degree2) := by
  have hH : ∀ v a b, |E.mappedLift v a b| ≤ E.H := fun v a b => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.mappedLift v q.1 q.2).natAbs)
      (Finset.mem_univ (a, b))).trans (E.bound v)
  have key : ∀ s : Finset (Fin k), ∀ i, |(∏ v ∈ s, linearForm (E.mappedLift v) 0 ^ (2 * E.R v)).coeff i| ≤
      (2 * E.H) ^ (2 * ∑ v ∈ s, E.R v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro i; simp [coeff_one]; split_ifs <;> simp
    | insert a s ha ih =>
      intro i
      rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_comm, mul_add, pow_add,
        mul_comm ((2 * _) ^ _)]
      exact SupportReduction.abs_coeff_mul_linear_pow_le ih (hH a 0 0) (hH a 0 1) _ i
  exact key _ i
theorem product_multMatrix_entries_bound (e e' : ℕ) :
    entriesBoundedBy (intMatrixCast ℚ (multMatrix (integralProductPolynomial E.mappedLift E.R) e e')) ((2 * E.H) ^ (2 * E.degree2)) := by
  intro r c
  simp only [intMatrixCast, Matrix.map_apply, multMatrix, coeff_mul_X_pow']
  split_ifs
  · exact_mod_cast integralProductPolynomial_coeff_bound E _
  · simp
end PrimeDefects2
end AuxiliaryTheory
