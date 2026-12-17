/- Reading edition
Bounds adjusted degrees and evaluation volumes using coprime integer coordinates, matrix
entry estimates and a factorization through Laurent evaluation.
-/

module
public import P.Auxiliary.S.SymmetricPowerGenericFiber
public import P.Auxiliary.R.RationalVolumeComparisonEstimates
import P.Analytic.P.PairedImportBundleE

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace IntegralEvaluation
open ArithmeticModel LocalModels SubmoduleModel.Sub
variable {A : ArithmeticModel} (d : DegreeTheory A) {p : ℤ × ℤ}

theorem one_le_max_abs_of_coprime (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra
  exact not_isCoprime_zero_zero (by rwa [show p.1 = 0 by omega, show p.2 = 0 by omega] at h)

theorem height_eq_log_abs_snd (h : p.1.natAbs < p.2.natAbs) : ht p = Real.log |(p.2 : ℝ)| := by
  rw [ht, max_eq_right h.le, Nat.cast_natAbs, Int.cast_abs]

theorem bound_pow_natAbs_max (p : ℤ × ℤ) (j : ℕ) :
    entriesBoundedBy (evalRow (intPairToRat p) (j + 1)) (((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j) := by
  intro _ i
  have le : ∀ x : ℤ, x.natAbs ≤ max p.1.natAbs p.2.natAbs → |(x : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) :=
    fun x hx => by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hx
  simp only [evalRow, intPairToRat, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow, Nat.add_sub_cancel]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le _ (le_max_left _ _)) _)
    (pow_le_pow_left₀ (abs_nonneg _) (le _ (le_max_right _ _)) _) (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 i.2)]

theorem adjusted_degree_shift_matrix_le (ν : LocalPointData A) (h : IsCoprime p.1 p.2) {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.Generated S) :
    d.adjustedDegree2 ν (mapIntMatrix (shiftMatrix p.2 (-p.1) e) S) ≤ d.adjustedDegree2 ν S - FiniteRankModel.size2 S * ht p + 2 * sizeLogCost (2 * e + 1) := by
  obtain ⟨s, hs⟩ := exists_left_inverse_shiftMatrix h.symm.neg_right e
  have split := d.volume_eq_add_of_split ν hs hS
  have low := d.eventually_div_le_add hS h
  rw [← Int.cast_neg, ← cast_shiftMatrix_rat, d.rationalVolume_intMatrixCast hS] at low
  linarith

theorem volume_eval_row_le_height (h : IsCoprime p.1 p.2) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.Generated S) :
    d.volume3 S (evalRow p (j + 1)) ≤ j * ht p * FiniteRankModel.size2 (mapIntMatrix (evalRow p (j + 1)) S) + 2 * sizeLogCost (j + 2) := by
  have pos : (0 : ℝ) < ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j := pow_pos (by exact_mod_cast one_le_max_abs_of_coprime h) _
  have up := d.rationalVolume_le_of_entriesBoundedBy hS pos (bound_pow_natAbs_max p j)
  rw [← cast_evalRow_rat, d.rationalVolume_intMatrixCast hS, Real.log_pow, Fintype.card_fin, Fintype.card_unit] at up
  rw [ht]
  linarith

def toLaurentMatrix (s : ℚ) (R e : ℕ) : Matrix (Fin (2 * R + 1)) (Fin e) ℚ :=
  fun i j => if (i : ℕ) = 2 * R - j then s ^ (j - 2 * R) else 0

theorem entries_bounded_to_laurent {s : ℚ} (hs : |s| ≤ 1) (R e : ℕ) : entriesBoundedBy (toLaurentMatrix s R e) 1 := by
  have hs' : |(s : ℝ)| ≤ 1 := by rw [← Rat.cast_abs]; exact_mod_cast hs
  intro i j
  simp only [toLaurentMatrix]
  split_ifs
  · rw [Rat.cast_pow, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hs'
  · simp

theorem map_to_laurent_le_step_tensor {z : A.M.F} {R : ℕ} (hz : IsIntegerStep z R) (s : ℚ) (e : ℕ) :
    (productSub fun j : Fin e => z.step (R - j)).map (toLaurentMatrix s R e) ≤ stepTensor z R := by
  refine SubmoduleModel.Sub.le_iff_mem.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  rw [LocalModels.mem_sigmaTensor_iff] at hx
  refine (LocalModels.mem_sigmaTensor_iff _ _).2 fun i => arithmeticAction_mem_of_terms fun j => ?_
  simp only [toLaurentMatrix]
  split_ifs with hij
  · refine Submodule.smul_mem _ _ ?_
    by_cases hj : (j : ℕ) ≤ 2 * R
    · have : ((i : ℕ) : ℝ) - R = R - (j : ℕ) := by
        rw [hij, Nat.cast_sub hj]
        push_cast
        ring
      rw [this]
      exact hx j
    · have : (i : ℕ) = 0 := by omega
      rw [this, Nat.cast_zero, zero_sub, hz.2.1]
      exact SubmoduleModel.Sub.mem_top2 _
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem eval_row_eq_smul_laurent_product {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (R j : ℕ) : evalRow (a, b) (j + 1) =
    (b ^ j * (a / b) ^ R) • (laurentEvaluation (b / a) R * toLaurentMatrix (a / b) R (j + 1)) := by
  have hx : a / b ≠ 0 := div_ne_zero ha hb
  ext _ k
  have hk : (k : ℕ) ≤ j := Nat.lt_succ_iff.1 k.2
  simp only [evalRow, Matrix.smul_apply, Matrix.mul_apply, laurentEvaluation, toLaurentMatrix, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single ⟨2 * R - k, by omega⟩ (fun i _ hi => by simp only [ne_eq, Fin.ext_iff] at hi; simp [hi])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte]
  have lhs : a ^ (k : ℕ) * b ^ (j - k) = b ^ j * (a / b) ^ (k : ℕ) := by
    rw [div_pow, show b ^ j = b ^ (k : ℕ) * b ^ (j - k) by rw [← pow_add, Nat.add_sub_cancel' hk]]
    field_simp
  rw [Nat.add_sub_cancel, lhs, ← inv_div a b, inv_zpow', ← zpow_natCast (a / b) R, ← zpow_natCast (a / b) (k - 2 * R),
    ← zpow_natCast (a / b) k, mul_assoc, ← zpow_add₀ hx, ← zpow_add₀ hx]
  congr 2
  omega

theorem volume_eval_row_le_laurent_bound (h₀ : p.1 ≠ 0) (h : p.1.natAbs < p.2.natAbs) {z : A.M.F} {R : ℕ} (fin : A.isFiniteBasic z)
    (hz : IsIntegerStep z R) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.Generated S)
    (le : S ≤ productSub fun i : Fin (j + 1) => z.step (R - i)) :
    d.volume3 S (evalRow p (j + 1)) ≤
      (j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) * FiniteRankModel.size2 (mapIntMatrix (evalRow p (j + 1)) S) +
      d.restrictedVolume (stepTensor z R) (laurentEvaluation (p.2 / p.1) R) (mapIntMatrix (evalRow p (j + 1)) S) + 3 * sizeLogCost (2 * R + 1 + (j + 1)) := by
  have h₂ : p.2 ≠ 0 := fun e => by rw [e] at h; simp at h
  have a0 : (p.1 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₀
  have hDenRatNeZero : (p.2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₂
  have small : |(p.1 : ℚ) / p.2| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 hDenRatNeZero), ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, Int.abs_eq_natAbs,
      Int.abs_eq_natAbs]
    exact_mod_cast h.le
  have q0 : (p.2 : ℚ) ^ j * ((p.1 : ℚ) / p.2) ^ R ≠ 0 := mul_ne_zero (pow_ne_zero _ hDenRatNeZero) (pow_ne_zero _ (div_ne_zero a0 hDenRatNeZero))
  have up := d.height_le_restrictedHeight_of_factor (t := laurentEvaluation ((p.2 : ℚ) / p.1) R) (t' := evalRow (intPairToRat p) (j + 1)) (generated_of_integral_steps fin R)
    hS q0 (entries_bounded_to_laurent small R (j + 1)) ((SubmoduleModel.Sub.map_mono2 _ le).trans (map_to_laurent_le_step_tensor hz _ _))
    (by rw [show intPairToRat p = ((p.1 : ℚ), (p.2 : ℚ)) from rfl, eval_row_eq_smul_laurent_product a0 hDenRatNeZero, sub_self, SubmoduleModel.Sub.comap_zero2]; exact le_top)
  rw [← cast_evalRow_rat, d.rationalVolume_intMatrixCast hS, Fintype.card_fin, Fintype.card_fin] at up
  have hLogAbsPowProductEq : Real.log |(((p.2 : ℚ) ^ j * ((p.1 : ℚ) / p.2) ^ R : ℚ) : ℝ)| =
      j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
    have a1 : |(p.1 : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 h₀)
    have hAbsDenNeZero : |(p.2 : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 h₂)
    rw [height_eq_log_abs_snd h]
    push_cast
    rw [abs_mul, abs_pow, abs_pow, abs_div, abs_div, Real.log_mul (pow_ne_zero _ hAbsDenNeZero) (pow_ne_zero _ (div_ne_zero a1 hAbsDenNeZero)),
      Real.log_pow, Real.log_pow, Real.log_div a1 hAbsDenNeZero, Real.log_div hAbsDenNeZero a1]
    ring
  rw [hLogAbsPowProductEq] at up
  linarith

theorem sections_le_step_sum_of_identity {k : ℕ} (E : IntegralSupportData A k) {v : Fin k} (h : E.mappedLift v = 1) (e : ℕ) :
    E.sectionSubmodule e ≤ productSub fun j : Fin e => (E.z v).step (E.R v - j) := by
  have hg : E.g v = 1 := by rw [E.cast v, h, intMatrixCast, Matrix.map_one Int.cast Int.cast_zero Int.cast_one]
  refine (iInf_le _ v).trans ?_
  rw [hg, symPowMatrix_one, SubmoduleModel.Sub.map_one2]

theorem tower_error_le (R : ℕ) : (2 * R : ℕ) * (5 * sizeLogCost (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [sizeLogCost]
  have hOneLeR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hLogTwoRNonneg : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have hLogTwiceFourRAddOneNonneg : 0 ≤ Real.log (2 * ((4 * R + 1 : ℕ) : ℝ)) := Real.log_nonneg (by push_cast; linarith)
  have hLogTwiceFourRAddOneBound : Real.log (2 * ((4 * R + 1 : ℕ) : ℝ)) ≤ 4 * Real.log (2 * R) := by
    rw [show (4 : ℝ) * Real.log (2 * R) = Real.log ((2 * R) ^ 4) by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by positivity) ?_
    push_cast
    nlinarith [mul_le_mul hOneLeR hOneLeR zero_le_one (by linarith : (0 : ℝ) ≤ R)]
  simp only [sizeLogCost]
  push_cast at hLogTwiceFourRAddOneNonneg hLogTwiceFourRAddOneBound ⊢
  nlinarith [mul_le_mul_of_nonneg_left hLogTwiceFourRAddOneBound (by positivity : (0 : ℝ) ≤ 10 * R * (4 * R + 1)),
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ R - 1) (by linarith : (0 : ℝ) ≤ R)) hLogTwoRNonneg]

end IntegralEvaluation
end AuxiliaryTheory
