/- Reading edition
Fixes three unimodular integer 2×2 matrices with norm at most one, packages them as branch
data, and combines prime-local and entropy estimates to bound the adjusted degree of an
intersected branch space.
-/

module

public import P.Auxiliary.F.FourPointHeightHypotheses
public import P.Auxiliary.G.GraphEliminationDegreeBound
public import P.Auxiliary.P.PadicLocalShiftHeightBounds
public import P.Auxiliary.B.BinomialRowFactorVolumeBounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace FourPointHeights
open MetricCone ArithmeticModel Matrix SubmoduleModel.Sub
variable {A : ArithmeticModel}

def threeBranchMatrices : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![1, !![-1, 1; -1, 0], !![0, 1; -1, 0]]

theorem threeBranchMatrices_det (v : Fin 3) : (threeBranchMatrices v).det = 1 := by
  fin_cases v <;> simp [threeBranchMatrices, Matrix.det_fin_two]
theorem cast_threeBranchMatrices_det_ne_zero (v : Fin 3) : (intMatrixCast ℚ (threeBranchMatrices v)).det ≠ 0 := by
  rw [intMatrixCast, ← Int.cast_det, threeBranchMatrices_det]
  simp
theorem threeBranchMatrices_norm_le_one (v : Fin 3) : matrixHeight (threeBranchMatrices v) ≤ 1 := by
  fin_cases v <;> decide
namespace FourPointHypotheses
variable {a b c : ℕ} {E : LocalModels.Data2 A.M 4} {R₀ R₁ : ℕ} {ν : LocalPointData A} (h : FourPointHypotheses a b c E R₀ R₁ ν)
include h

theorem threeBranchMatrices_first_row (v : Fin 3) : intMatrixCast ℚ (threeBranchMatrices v) 0 = E.g v.castSucc 0 := by
  rw [show E.g v.castSucc 0 = _ from congrFun h.g_zero_eq v.castSucc]
  fin_cases v <;> ext i <;> fin_cases i <;> simp [threeBranchMatrices]
theorem pairwise_first_rows_independent : Pairwise fun v w : Fin 3 => intMatrixCast ℚ (threeBranchMatrices v) 0 0 * intMatrixCast ℚ (threeBranchMatrices w) 0 1 ≠
    intMatrixCast ℚ (threeBranchMatrices v) 0 1 * intMatrixCast ℚ (threeBranchMatrices w) 0 0 := by
  intro v w hvw
  fin_cases v <;> fin_cases w <;> simp [threeBranchMatrices] at hvw ⊢
def threeBranchSupportData : IntegralSupportData A 3 :=
  ⟨⟨fun v => intMatrixCast ℚ (threeBranchMatrices v), cast_threeBranchMatrices_det_ne_zero, h.pairwise_first_rows_independent, fun v => E.z v.castSucc, fun _ => R₀, h.int⟩,
    threeBranchMatrices, fun _ => rfl, threeBranchMatrices_det, fun _ => h.fin _, 1, threeBranchMatrices_norm_le_one⟩

theorem threeBranch_totalRadius : h.threeBranchSupportData.degree2 = 3 * R₀ := by
  simp [threeBranchSupportData, LocalModels.Data2.degree2]
theorem threeBranch_sections_le_branch (e : ℕ) (v : Fin 3) :
    h.threeBranchSupportData.sectionSubmodule e ≤ branchSpace (intMatrixCast ℚ (threeBranchMatrices v)) (E.z v.castSucc) R₀ e :=
  iInf_le _ v
theorem sections_eq_threeBranch_inf_jet {e : ℕ} (he : 2 * R₁ ≤ e) :
    E.sectionSubmodule e =
      h.threeBranchSupportData.sectionSubmodule e ⊓ (LocalModels.jetStepSpace (E.z 3) R₁).comap2 (intMatrixCast ℚ (truncSymPowTriangular (a : ℤ) c (2 * R₁) e)) := by
  have hR : E.R (Fin.last 3) = R₁ := by rw [h.range]; rfl
  rw [sections_eq_inf_last_branchSpace E h.threeBranchSupportData.toData2 h.threeBranchMatrices_first_row (fun _ => rfl)
      (fun v => by fin_cases v <;> simp [threeBranchSupportData, h.range]) e, cast_truncSymPow he, hR,
    branchSpace_eq_comap_jet (Nat.cast_ne_zero.2 h.c_ne_zero) (E.det _) (congrFun h.g_zero_eq (Fin.last 3))
      (hR ▸ h.fourth_boundedBy) he]
  rfl
theorem twice_last_radius_le_twice_total : 2 * R₁ ≤ 2 * E.degree2 := by
  rw [h.degree2]
  omega
theorem jet_block_map_eq_top :
    mapIntMatrix (fromCols (truncSymPowTriangular (a : ℤ) c (2 * R₁) (2 * E.degree2))
      (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
    (blockSum2 (h.threeBranchSupportData.sectionSubmodule (2 * E.degree2)) (LocalModels.jetStepSpace (E.z 3) R₁)) = ⊤ := by
  refine map_fromCols_eq_top_of_dim _ ?_
  rw [← h.sections_eq_threeBranch_inf_jet h.twice_last_radius_le_twice_total, mass_sections_of_twice_radius_le _ le_rfl, mass_sections_of_twice_radius_le _ (by rw [h.threeBranch_totalRadius, h.degree2]; omega),
    mass_jetStepSpace h.fourth_boundedBy, h.threeBranch_totalRadius]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, threeBranchSupportData, h.range, h.degree2, A.mass]
  ring
variable (d : DegreeTheory A)

include d in
theorem branch_terms_le_sum_localDefect :
    A.valuationPairingSum a (E.z 3) (E.z 0) + A.valuationPairingSum b (E.z 3) (E.z 1) + A.valuationPairingSum c (E.z 3) (E.z 2) +
      (Real.log a * ((R₀ - (E.z 0).mean2) * (R₁ - (E.z 3).mean2) - profileMoment (E.z 3) R₁) +
        Real.log b * ((R₀ - (E.z 1).mean2) * (R₁ - (E.z 3).mean2) - profileMoment (E.z 3) R₁) +
        Real.log c * ((R₀ - (E.z 2).mean2) * (R₁ - (E.z 3).mean2) - profileMoment (E.z 3) R₁)) ≤
    ∑ ℓ ∈ primeDivisors a ∪ primeDivisors b ∪ primeDivisors c, Real.log ℓ * A.localDefect ℓ
      (fromCols (truncSymPowTriangular (a : ℤ) c (2 * R₁) (2 * E.degree2)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (blockSum2 (h.threeBranchSupportData.sectionSubmodule (2 * E.degree2)) (LocalModels.jetStepSpace (E.z 3) R₁)) := by
  have key (v : Fin 3) (u : ℕ) (hu : u ≠ 0) (hWitness : threeBranchMatrices v 0 0 * a + threeBranchMatrices v 0 1 * c = (u : ℤ)) := by
    have := global_defect_lower_bound d (generated_sections_of_finite_basic _ h.threeBranchSupportData.fin _) (h.fin _) (h.fin 3) h.fourth_boundedBy (threeBranchMatrices_det v)
      (h.threeBranch_sections_le_branch _ v) h.jet_block_map_eq_top hu fun j i => by rw [← hWitness]; exact pow_dvd_truncSymPow_mul_symPow h.twice_last_radius_le_twice_total _ _ j i
    rwa [sum_codimProfile_mul_affine h.fourth_boundedBy (R₀ - (E.z v.castSucc).mean2) 1
      (f := fun j => (R₀ : ℝ) - j - (E.z v.castSucc).mean2) fun j => by ring, one_mul] at this
  have ha := key 0 a h.a_ne_zero2 (by simp [threeBranchMatrices])
  have hb := key 1 b h.b_ne_zero (by simp [threeBranchMatrices]; have := h.add; omega)
  have hc := key 2 c h.c_ne_zero (by simp [threeBranchMatrices])
  simp only [Fin.reduceCastSucc] at ha hb hc
  rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨disjoint_primeDivisors h.a_ne_zero2 h.c_ne_zero h.coprime_a_c,
    disjoint_primeDivisors h.b_ne_zero h.c_ne_zero h.coprime_b_c⟩),
    Finset.sum_union (disjoint_primeDivisors h.a_ne_zero2 h.b_ne_zero h.wittAdditionPullback)]
  linarith
theorem le_ack_five_factorial_add {m : ℝ} (hTower : d.rationalVolume (stepTensor (E.z 0) R₀) (laurentEvaluation (c / a) R₀) ≤
      (E.z 0).mean2 * Real.log (c / a) + m) :
    d.adjustedDegree2 ν (h.threeBranchSupportData.sectionSubmodule (2 * E.degree2)) - d.adjustedD ν (E.z 3) + A.valuationPairingSum a (E.z 3) (E.z 0) +
        A.valuationPairingSum b (E.z 3) (E.z 1) + A.valuationPairingSum c (E.z 3) (E.z 2) + d.laurentVolumeCorrection (E.z 3) (E.z 0) R₁ R₀ (c / a) -
        Real.log c * ((E.degree2 + ∑ v, (E.z v).mean2) * (R₁ - (E.z 3).mean2) + 8 * R₁ ^ 2) -
        (Real.log 2 * (4 * R₁ * (E.degree2 + R₀)) + sizeLogCost (2 * E.degree2 + 2 * R₁) +
          2 * R₁ * (m + 3 * sizeLogCost (4 * R₀ + 3)) +
          3 * sizeLogCost ((2 * R₀ + 2) * (2 * R₁) + (2 * E.degree2 + 2 * R₁))) ≤
      d.adjustedDegree2 ν (E.sectionSubmodule (2 * E.degree2)) := by
  have hΓ := generated_sections_of_finite_basic _ h.threeBranchSupportData.fin (2 * E.degree2)
  have hS : A.Generated (LocalModels.jetStepSpace (E.z 3) R₁) := generated_sigma_tensor2 fun j => (h.fin 3).2 _
  have hs := Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨h.primeFactors_disjoint_support (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right a b) c) _) h.a_ne_zero2,
      h.primeFactors_disjoint_support (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left b a) c) _) h.b_ne_zero⟩,
      h.primeFactors_disjoint_support (dvd_mul_of_dvd_left (dvd_mul_left c _) _) h.c_ne_zero⟩
  have hZeroBranchBound := h.threeBranch_sections_le_branch (2 * E.degree2) 0
  rw [show intMatrixCast ℚ (threeBranchMatrices 0) = 1 by simp [threeBranchMatrices], branchSpace_one] at hZeroBranchBound
  have top := h.jet_block_map_eq_top
  rw [mapIntMatrix, cast_fromCols_right_one, map_blockSum_fromCols, SubmoduleModel.Sub.map_one2, cast_truncSymPow h.twice_last_radius_le_twice_total] at top
  obtain ⟨q, hq, hWitness⟩ := exists_augmented_height_bound d h.a_pos (by have := h.add; omega) h.twice_last_radius_le_twice_total hΓ (h.fin 0) (h.int 0)
    (h.fin 3) hZeroBranchBound top hTower
  have hRadiusEstimate := adjustedDegree_inf_comap_ge d _ ν hΓ hS h.jet_block_map_eq_top _ hs hq
  rw [← h.sections_eq_threeBranch_inf_jet h.twice_last_radius_le_twice_total, cast_truncSymPow h.twice_last_radius_le_twice_total] at hRadiusEstimate
  have hGradedNeg : d.adjustedDegree2 ν (LocalModels.jetStepSpace (E.z 3) R₁) = -d.adjustedD ν (E.z 3) := by
    rw [LocalModels.jetStepSpace, d.adjustedDegree_sigmaTensor ν fun j => (h.fin 3).2 _, d.adjustedD_eq_neg_sum ν (h.fin 3) h.fourth_boundedBy, neg_neg,
      sum_Ioc_eq_sum_fin R₁ fun x => d.adjustedDegree2 ν ((E.z 3).step x)]
  have loc := h.branch_terms_le_sum_localDefect d
  have hBPos : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero h.b_ne_zero
  have hc0 : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.c_ne_zero
  rw [Real.log_div hc0.ne' (Nat.cast_ne_zero.2 h.a_ne_zero2)] at hWitness
  have hsum : ∑ j, codimProfile (E.z 3) R₁ j * ((2 * E.degree2 : ℕ) * Real.log 2 +
      ((2 * E.degree2 : ℕ) - 1 - j) * Real.log c -
        (R₀ - j - (E.z 0).mean2) * (Real.log c - Real.log a)) = _ :=
    sum_codimProfile_mul_affine h.fourth_boundedBy ((2 * E.degree2 : ℕ) * Real.log 2 + ((2 * E.degree2 : ℕ) - 1) * Real.log c -
      (R₀ - (E.z 0).mean2) * (Real.log c - Real.log a)) (Real.log a) fun j => by ring
  rw [hsum] at hWitness
  have hLogBLeLogC : Real.log b ≤ Real.log c :=
    Real.log_le_log hBPos (Nat.cast_le.2 (by have := h.add; omega))
  have hLogCUpper : Real.log c ≤ Real.log 2 + Real.log b := by
    rw [← Real.log_mul two_ne_zero hBPos.ne']
    exact Real.log_le_log hc0
      (by exact_mod_cast (by have := h.le; have := h.add; omega : c ≤ 2 * b))
  have L2 := Real.log_nonneg one_le_two
  have hInitialRadiusNonneg : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  have hLastRadiusNonneg : (0 : ℝ) ≤ R₁ := Nat.cast_nonneg _
  have hLogCNonneg := Real.log_natCast_nonneg c
  have μ1 := abs_le.1 (abs_degree_le (h.int 1) : |(E.z 1).mean2| ≤ R₀)
  have hLastMomentBounds := abs_le.1 (abs_degree_le h.fourth_boundedBy)
  have M0 := profileMoment_nonneg (z := E.z 3) (R := R₁)
  have hLastMomentEstimate := profileMoment_le (z := E.z 3) (R := R₁)
  have hLastGapNonneg := sub_nonneg.2 hLastMomentBounds.2
  have D1 : (R₁ : ℝ) - (E.z 3).mean2 ≤ 2 * R₁ := by linarith
  have hFirstGapNonneg := sub_nonneg.2 μ1.2
  have hLogDiffMulLe := mul_le_mul_of_nonneg_right (by linarith : Real.log c - Real.log 2 ≤ Real.log b)
    (mul_nonneg hFirstGapNonneg hLastGapNonneg)
  have hMulMLe := mul_le_mul_of_nonneg_right hLogBLeLogC M0
  have hLogCMulLe := mul_le_mul_of_nonneg_left hLastMomentEstimate hLogCNonneg
  have hLogCMulGapSqLe :=
    mul_le_mul_of_nonneg_left (by nlinarith : ((R₁ : ℝ) - (E.z 3).mean2) ^ 2 ≤ 4 * R₁ ^ 2) hLogCNonneg
  have hLogCMulGapNonneg := mul_nonneg hLogCNonneg hLastGapNonneg
  have hLogCMulProductLe := mul_le_mul_of_nonneg_left (mul_le_mul D1
    (by linarith : 7 * (R₀ : ℝ) + 2 * R₁ - (E.z 1).mean2 ≤ 8 * R₀ + 2 * R₁) (by linarith)
    (by positivity)) L2
  push_cast [h.degree2, Fintype.card_fin, Fin.sum_univ_four] at hWitness hRadiusEstimate ⊢
  linarith
end FourPointHypotheses
end FourPointHeights
end AuxiliaryTheory
