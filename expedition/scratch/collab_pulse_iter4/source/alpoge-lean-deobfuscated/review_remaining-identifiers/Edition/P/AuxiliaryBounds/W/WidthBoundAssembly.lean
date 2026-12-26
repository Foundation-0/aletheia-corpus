/- Reading edition
Combines a fiber step height lower bound with an expansion score lower bound to show the
width bound holds for all sufficiently large constants.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.S.SaturatedGrowthAndLocalDefect
public import P.AuxiliaryBounds.F.FiberStepHeightLowerBound
public import P.AuxiliaryBounds.T.TranslationExpansionHeight
public import P.AuxiliaryBounds.F.FiltrationDegreeEstimates
public import P.AuxiliaryBounds.E.ExpansionScoreBound

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates

namespace LocalExpansionData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

end LocalExpansionData

namespace LocalExpansionData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem exists_widthBound : ∃ c : ℝ, ∀ supportedSet ≥ c, h.widthBound3 supportedSet := by
  classical
  obtain ⟨c1, hc1, hBottom⟩ := FiberStepHeights.exists_step_height_lower_bound h
  obtain ⟨c2, hcTwo, htop⟩ := ExpansionScoreBound.score_expansion_lower_bound h
  refine ⟨c2 + 8 * c1, fun supportedSet hBound => ?_⟩
  intro k E R Q hk hR1 hQ hR hH hg
  set d : ℝ := (Fintype.card h.D : ℝ) with hd
  have hOneLeD : (1 : ℝ) ≤ d := by
    have : 0 < Fintype.card h.D := by rw [← Module.finrank_eq_card_basis h.b]; exact Module.finrank_pos
    rw [hd]; exact_mod_cast this
  have hTotalRadius : E.degree2 = k * R := by
    simp [LocalModels.Data2.degree2, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  set m : ℝ := c1 * ((E.degree2 : ℝ) + 1) * Real.log (4 * d * ((E.degree2 : ℝ) + 1)) with hm
  have hD := UnipotentExpansion2.height_eq_sum_steps h E hQ hg
  have hsum : ∑ j ∈ Finset.range (2 * E.degree2), -h.normalizedDegreeScore ((E.eval2 ((Q : L), 1)).step ((E.degree2 : ℝ) - j)) ≤
      ∑ j ∈ Finset.range (2 * E.degree2), (-(h.normalizedDegreeScore (E.sectionSubmodule (j + 1)) - h.normalizedDegreeScore (E.sectionSubmodule j)) +
        Real.log Q * (E.toData2.generatedFamily (j + 1)).degree4 + m) :=
    Finset.sum_le_sum fun j hj => by
      have := hBottom E hQ hg (Finset.mem_range.1 hj)
      rw [hm]; linarith
  have hTelescope : ∑ j ∈ Finset.range (2 * E.degree2), (h.normalizedDegreeScore (E.sectionSubmodule (j + 1)) - h.normalizedDegreeScore (E.sectionSubmodule j)) =
      h.normalizedDegreeScore (E.sectionSubmodule (2 * E.degree2)) - h.normalizedDegreeScore (E.sectionSubmodule 0) := Finset.sum_range_sub (fun j => h.normalizedDegreeScore (E.sectionSubmodule j)) _
  have hrhs : ∑ j ∈ Finset.range (2 * E.degree2), (-(h.normalizedDegreeScore (E.sectionSubmodule (j + 1)) - h.normalizedDegreeScore (E.sectionSubmodule j)) +
        Real.log Q * (E.toData2.generatedFamily (j + 1)).degree4 + m) =
      -(h.normalizedDegreeScore (E.sectionSubmodule (2 * E.degree2)) - h.normalizedDegreeScore (E.sectionSubmodule 0)) +
        Real.log Q * ∑ j ∈ Finset.range (2 * E.degree2), (E.toData2.generatedFamily (j + 1)).degree4 +
        ((2 * E.degree2 : ℕ) : ℝ) * m := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, hTelescope, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hrhs, ← hD, FiltrationDegree.frobeniusScore_empty_product h E] at hsum
  have hΓ := htop E
  have hBase := FiltrationDegree.sum_generated_degree_le h E
  have hoff := FiltrationDegree.isAdapted_unipotent_pair h E hg hQ
  have hOffsetBound := FiltrationDegree.degree_le_sum_gram_sub_sq h E (p := ((Q : L), 1)) hoff.1
  rw [E.toData2.supportFiltration_eval_of_adapted hoff] at hOffsetBound
  have hGCoords : ∀ v, (-(E.g v 0 1), E.g v 0 0) = (-((v : ℕ) : L), (1 : L)) := fun v => by
    simp [FiltrationDegree.matrixBlock_eq_unipotent h E hg]
  simp only [hGCoords] at hOffsetBound
  have hMulBound := mul_le_mul_of_nonneg_left (hBase.trans hOffsetBound) hL
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hOneLeR : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hTotalRadiusReal : (E.degree2 : ℝ) = k * R := by exact_mod_cast hTotalRadius
  have hHEq : (E.H : ℝ) = k := by exact_mod_cast hH
  obtain ⟨hOneLeArg, hNonneg, hB0, hKCube, hSqBound, hCast⟩ := FiltrationDegree.radius_inequalities hOneLeD hOneLeK hOneLeR
  set Λ : ℝ := Real.log (4 * d * (k : ℝ) ^ 2 * R) with hΛ
  have hLambdaNonneg : 0 ≤ Λ := Real.log_nonneg hOneLeArg
  have hLogLe : Real.log (2 * E.H * ((E.degree2 : ℝ) + 1)) ≤ Λ := by
    rw [hHEq, hTotalRadiusReal]; exact Real.log_le_log (by positivity) hNonneg
  have hLogFourLe : Real.log (4 * d * ((E.degree2 : ℝ) + 1)) ≤ 2 * Λ := by
    rw [hTotalRadiusReal, hΛ, ← Real.log_rpow (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hB0
  have hcast : ((2 * E.degree2 : ℕ) : ℝ) = 2 * (E.degree2 : ℝ) := by push_cast; ring
  rw [hcast] at hsum
  have hsq : (E.degree2 : ℝ) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by rw [hTotalRadiusReal]; ring
  have hKRSqNonneg : 0 ≤ (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by positivity
  have hX : (k : ℝ) ^ 2 * (R : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 * (R : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hKCube (by positivity)
  have hA : c2 * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * ((E.degree2 : ℝ) + 1)) ≤ c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by
    rw [hsq]
    calc c2 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (2 * E.H * ((E.degree2 : ℝ) + 1))
        ≤ c2 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Λ := mul_le_mul_of_nonneg_left hLogLe (mul_nonneg hcTwo hKRSqNonneg)
      _ ≤ c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hcTwo) hLambdaNonneg
  have hLogNonneg : 0 ≤ Real.log (4 * d * ((E.degree2 : ℝ) + 1)) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ E.degree2 := Nat.cast_nonneg _
    nlinarith)
  have hB1 := FiltrationDegree.two_mul_radius_mul_le hc1 (by positivity) hTotalRadiusReal (by rw [hTotalRadiusReal]; exact hSqBound) hLogNonneg hLogFourLe
  have hSqMul : ((k : ℝ) * R) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by ring
  rw [hSqMul] at hB1
  have hB : 2 * (E.degree2 : ℝ) * m ≤ 8 * c1 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by
    rw [hm]
    refine hB1.trans ?_
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ 8 * c1)) hLambdaNonneg
    linarith [this]
  have hC : (c2 + 8 * c1) * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ ≤ supportedSet * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBound (by positivity)) hLambdaNonneg
  have hC' : supportedSet * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ = supportedSet * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Λ := by ring
  have hAB : c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ + 8 * c1 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ =
      (c2 + 8 * c1) * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by ring
  show h.negativeDegreeIntegral (E.eval2 ((Q : L), 1)) ≤ ∑ v, h.negativeDegreeIntegral (E.z v) +
      Real.log Q * (∑ v, pairing2 (E.z v) (E.supportFiltration.eval2 (-((v : ℕ) : L), 1)) - norm2 (E.eval2 ((Q : L), 1)) ^ 2) +
      supportedSet * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Λ
  linarith

end LocalExpansionData

end ZeroEstimates.Field
