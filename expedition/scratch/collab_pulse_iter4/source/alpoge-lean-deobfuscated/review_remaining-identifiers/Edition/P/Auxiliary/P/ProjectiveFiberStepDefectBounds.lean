/- Reading edition
Combines section defect bounds with explicit transfer cost estimates to bound defects of
generic fiber filtration steps at coprime integer pairs.
-/

module

public import P.Auxiliary.S.SectionDegreeAndReductionEstimates
public import P.Auxiliary.D.DefectWitnessesUnderMatrixOperations
import P.Auxiliary.S.StackedShiftMatricesForJets
import P.Auxiliary.R.RelativeSizeCalculusDimension

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace PrimeDefects2
open ArithmeticModel LocalModels

theorem eventually_error_le_mul_scale {n H m : ℕ} (hn : n ≤ 4 * m ^ 2) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    sizeLogCost n ≤ 12 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : Real.log (2 * (4 * m ^ 2 : ℕ)) ≤ Real.log ((2 * m) ^ 3) :=
    Real.log_le_log (by positivity) (by push_cast; nlinarith)
  have h2 : Real.log (2 * m) ≤ Real.log (2 * H * m) :=
    Real.log_le_log (by positivity) (by nlinarith [(by exact_mod_cast hH : (1 : ℝ) ≤ H)])
  rw [Real.log_pow] at h1
  refine (sizeLogCost_mono hn).trans ?_
  unfold sizeLogCost
  push_cast at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (m : ℝ)),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (m : ℝ))]
theorem ht_nonneg (p : ℤ × ℤ) : 0 ≤ ht p := by
  exact Real.log_natCast_nonneg _
theorem transfer_quadratic_upper_bound {j R H : ℕ} (hj : j < 2 * R) (hH : 1 ≤ H) (p : ℤ × ℤ) :
    transferCost ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1)) (j + 1 + 2 * R) 1 +
        transferCost (j + 1 + (j + 1 + 2 * R)) (j + 1 + 2 * R) ((2 * H) ^ (2 * R)) +
        transferCost (j + 1 + (j + 1 + 2 * R)) (j + 1) 1 +
        transferCost (j + 1) 1 ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) ≤
      104 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) + 2 * (R + 1) * ht p := by
  have key := fun n (hn : n ≤ 4 * (R + 1) ^ 2) => eventually_error_le_mul_scale hn (by omega) hH
  have e1 := key ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1) + (j + 1 + 2 * R))
    (by rw [Nat.add_sub_cancel_left]; nlinarith)
  have e2 := key (j + 1 + (j + 1 + 2 * R) + (j + 1 + 2 * R)) (by nlinarith)
  have hKeyLargeIndex := key (j + 1 + (j + 1 + 2 * R) + (j + 1)) (by nlinarith)
  have hKeyJSuccSucc := key (j + 1 + 1) (by nlinarith)
  have hTNonneg := ht_nonneg p
  have hOneLeH : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hLogTwoHNonneg : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hLogTwoHLe : Real.log (2 * H) ≤ Real.log (2 * H * ((R : ℝ) + 1)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hc : ((j + 1 + 2 * R : ℕ) : ℝ) * (2 * R) ≤ 8 * ((R : ℝ) + 1) ^ 2 := by
    exact_mod_cast (by nlinarith : (j + 1 + 2 * R) * (2 * R) ≤ 8 * (R + 1) ^ 2)
  have t2 := mul_le_mul hc hLogTwoHLe hLogTwoHNonneg (by positivity)
  have hJMulLe := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ 2 * (R + 1)) :
    (j : ℝ) ≤ 2 * ((R : ℝ) + 1)) hTNonneg
  simp only [transferCost, Real.log_one, mul_zero, zero_add, Nat.cast_pow, Real.log_pow, Nat.cast_one,
    one_mul]
  unfold ht at hTNonneg hJMulLe ⊢
  push_cast at e1 e2 hKeyLargeIndex hKeyJSuccSucc hc t2 hJMulLe hTNonneg ⊢
  nlinarith
variable {A : ArithmeticModel} (d : DegreeTheory A) {k : ℕ} (E : IntegralSupportData A k)

abbrev IntegralChangeOfBasis (P : Nat.Primes) : Type := {E' : Data2 (A.res P).M k // E.IsReduction P E'}

def base_proof (C : ℝ) : ℝ := ∑ v, d.D (E.z v) + C * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2)

theorem exists_level_reduction_bound {C : ℝ} (hC : d.SectionDegreeAndDefectBound C) {e : ℕ} (he : e ≤ 2 * E.degree2 + 1) (hR : 1 ≤ E.degree2) :
    ∃ ε, DefectWitness d (E.sectionSubmodule e) (fun P (E' : IntegralChangeOfBasis E P) => E'.1.sectionSubmodule e) ε (2 * base_proof d E C) := by
  obtain ⟨weight, δ, hDeltaNonneg, hDeltaS, hδ⟩ := hC E e he hR
  refine ⟨δ, generated_sections_of_finite_basic E.toData2 E.fin e, hDeltaNonneg, fun s => ?_, fun P E' => ?_⟩
  · have := hDeltaS s
    rw [Finset.sum_neg_distrib] at weight
    unfold base_proof
    linarith
  · have le := red_sections_le E P E'.1 E'.2 e
    simp only [ValuedLattice.dist2, FiniteRankModel.val_eq_dim, sup_eq_right.2 le, inf_eq_left.2 le, A.dim_red]
    linarith [hδ P E'.1 E'.2, hDeltaNonneg P]
theorem cast_coprime_pair_ne_zero (K : Type) [Field K] {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    ((p.1 : K), (p.2 : K)) ≠ 0 := by
  intro h
  simp only [Prod.mk_eq_zero] at h
  obtain ⟨a, b, hab⟩ := hp
  simpa [h] using congrArg (Int.cast : ℤ → K) hab
theorem reduction_radius_eq {P : Nat.Primes} (E' : IntegralChangeOfBasis E P) : E'.1.degree2 = E.degree2 := by
  simp only [LocalModels.Data2.degree2, E'.2.2.2]
def importedProjectiveLevelBound (C : ℝ) (p : ℤ × ℤ) : ℝ := (2 * E.degree2 + 1) * (2 * base_proof d E C) +
  (104 * (E.degree2 + 1) ^ 2 * Real.log (2 * E.H * (E.degree2 + 1)) + 2 * (E.degree2 + 1) * ht p)

theorem exists_eval_step_reduction_bound {C : ℝ} (hC : d.SectionDegreeAndDefectBound C) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) {j : ℕ}
    (hj : j < 2 * E.degree2) :
    ∃ ε, DefectWitness d ((E.supportFiltration.eval2 (intPairToRat p)).step (E.degree2 - j))
      (fun P (E' : IntegralChangeOfBasis E P) => (E'.1.supportFiltration.eval2 (p.1, p.2)).step (E.degree2 - j)) ε (importedProjectiveLevelBound d E C p) := by
  have hR : 1 ≤ E.degree2 := by omega
  have hH := SupportReduction.one_le_height_of_totalRadius_pos E hR
  have hM : (1 : ℝ) ≤ ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j :=
    one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => by
      simp_all [not_isCoprime_zero_zero]))
  obtain ⟨ε, h0⟩ := exists_level_reduction_bound d E hC (e := j + 1) (by omega) hR
  obtain ⟨ε', h2⟩ := ((h0.replicate2 _).commutant_bound_of_pow_sub (stackedShiftMatrix (j + 1) (j + 1 + 2 * E.degree2)) le_rfl
    (stackedShiftMatrix_entries_le_one _ _)).comap2 (multMatrix (integralProductPolynomial E.mappedLift E.R) (j + 1) (j + 1 + 2 * E.degree2))
    (one_le_pow₀ (by norm_cast; omega)) (product_multMatrix_entries_bound E _ _)
  have L := transfer_quadratic_upper_bound hj hH p
  rw [show intPairToRat p = ((p.1 : ℚ), (p.2 : ℚ)) from rfl,
    supportFiltration_step_eq_matrix_image E.toData2 E.cast (PrimeDefects2.cast_coprime_pair_ne_zero ℚ hp) hj]
  refine ⟨_, ((h2.commutant_bound_of_pow_sub (evalRow p (j + 1)) hM (evalRow_entries_bound p j)).mono ?_).congr fun P E' => ?_⟩
  · simp only [importedProjectiveLevelBound, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
      Nat.add_sub_cancel_left] at L ⊢
    push_cast at L ⊢
    linarith
  · have hIndexEq := reduction_radius_eq E E'
    have := supportFiltration_step_eq_matrix_image E'.1 E'.2.1 (PrimeDefects2.cast_coprime_pair_ne_zero _ hp) (hIndexEq ▸ hj)
    rw [E'.2.2.2, hIndexEq] at this
    exact this
end PrimeDefects2
end AuxiliaryTheory
