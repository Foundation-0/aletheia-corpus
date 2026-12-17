/- Reading edition
Shows there is a constant c such that, for adapted expansion data, the height of the
generic fibre is at most the sum of node heights plus c·r²·log(2H(r+1)).
-/

module
public import P.AuxiliaryBounds.G.GenericFiberHeightAsStepSum
public import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension
public import P.AuxiliaryBounds.S.SectionScoreRecursionViaRowSplitting
public import P.AuxiliaryBounds.E.ExpansionScoreBound
public import P.Auxiliary.S.SupportReductionDefectBounds
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates
namespace AdaptedSectionFiniteness
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem height_generic_fiber_le_sum2 : ∃ c : ℝ, ∀ {k : ℕ} (E : h.ExpansionData k), E.IsAdapted (0, 1) →
    h.negativeDegreeIntegral (E.eval2 (0, 1)) ≤ ∑ v, h.negativeDegreeIntegral (E.z v) + c * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * (E.degree2 + 1)) := by
  obtain ⟨c₁, hc₁, hcSpec⟩ := SectionScoreRecursion.score_succ_le_add_evalRow h
  obtain ⟨c₂, hc₂, htop⟩ := ExpansionScoreBound.score_expansion_lower_bound h
  refine ⟨c₂ + 8 * c₁, fun {k} E h₀ => ?_⟩
  set X : ℝ := Real.log (2 * E.H * (E.degree2 + 1)) with hX
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hTotalRadiusNonneg : (0 : ℝ) ≤ E.degree2 := Nat.cast_nonneg _
  have hA : 2 * ((E.degree2 : ℝ) + 1) ≤ 2 * E.H * (E.degree2 + 1) := by nlinarith
  have hB : (0 : ℝ) ≤ 2 * ((E.degree2 : ℝ) + 1) := by positivity
  have hsq := pow_le_pow_left₀ hB hA 2
  have hsum : h.negativeDegreeIntegral (E.eval2 (0, 1)) =
      ∑ j ∈ Finset.range (2 * E.degree2), -h.normalizedDegreeScore ((E.sectionSubmodule (j + 1)).map (LocalModels.evalRow ((0 : L), (1 : L)) (j + 1))) := by
    have h1 := ReductionErrorBounds.height_generic_fiber_eq_step_sum h E h₀.1
    rw [LocalModels.Data2.supportFiltration_eval_of_adapted E.toData2 h₀] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [SupportReduction.eval_step_eq_map_evalRow E.toData2 h₀ j]
  have h0 : h.normalizedDegreeScore (E.sectionSubmodule 0) = 0 := by
    have : E.sectionSubmodule 0 = ⊤ := Subtype.ext (Subsingleton.elim _ _)
    rw [this]
    exact Ext.score_top h.toExt
  have hNegMappedScoreLe : ∀ j ∈ Finset.range (2 * E.degree2),
      -h.normalizedDegreeScore ((E.sectionSubmodule (j + 1)).map (LocalModels.evalRow ((0 : L), (1 : L)) (j + 1))) ≤
        (h.normalizedDegreeScore (E.sectionSubmodule j) - h.normalizedDegreeScore (E.sectionSubmodule (j + 1))) + c₁ * (2 * (E.degree2 : ℝ)) * (2 * X) := by
    intro j hj
    have hj' : j + 1 ≤ 2 * E.degree2 := Finset.mem_range.1 hj
    have hjSuccLeTwiceRadius : (j : ℝ) + 1 ≤ 2 * (E.degree2 : ℝ) := by exact_mod_cast hj'
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hpos : 0 < 2 * ((j : ℝ) + 1) := by positivity
    have hLogTwoSuccLeTwoX : Real.log (2 * ((j : ℝ) + 1)) ≤ 2 * X := by
      calc Real.log (2 * ((j : ℝ) + 1)) ≤ Real.log ((2 * E.H * (E.degree2 + 1)) ^ 2) :=
            Real.log_le_log hpos (by nlinarith)
        _ = 2 * X := by rw [Real.log_pow, hX]; push_cast; ring
    have hLogTwoSuccNonneg : 0 ≤ Real.log (2 * ((j : ℝ) + 1)) := Real.log_nonneg (by linarith)
    have hm : c₁ * ((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1)) ≤ c₁ * (2 * (E.degree2 : ℝ)) * (2 * X) := by
      have hmm := mul_le_mul hjSuccLeTwiceRadius hLogTwoSuccLeTwoX hLogTwoSuccNonneg (by positivity)
      calc c₁ * ((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1))
          = c₁ * (((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1))) := by ring
        _ ≤ c₁ * ((2 * (E.degree2 : ℝ)) * (2 * X)) := mul_le_mul_of_nonneg_left hmm hc₁
        _ = c₁ * (2 * (E.degree2 : ℝ)) * (2 * X) := by ring
    have hs := hcSpec E h₀ j
    linarith
  have hScoreTelescoping : ∑ j ∈ Finset.range (2 * E.degree2), (h.normalizedDegreeScore (E.sectionSubmodule j) - h.normalizedDegreeScore (E.sectionSubmodule (j + 1))) =
      h.normalizedDegreeScore (E.sectionSubmodule 0) - h.normalizedDegreeScore (E.sectionSubmodule (2 * E.degree2)) :=
    Finset.sum_range_sub' (fun j => h.normalizedDegreeScore (E.sectionSubmodule j)) _
  have hle := Finset.sum_le_sum hNegMappedScoreLe
  rw [Finset.sum_add_distrib, hScoreTelescoping, Finset.sum_const, Finset.card_range, nsmul_eq_mul, h0] at hle
  have hcast : ((2 * E.degree2 : ℕ) : ℝ) = 2 * (E.degree2 : ℝ) := by push_cast; ring
  rw [hcast] at hle
  have ht := htop E
  have e1 : 2 * (E.degree2 : ℝ) * (c₁ * (2 * (E.degree2 : ℝ)) * (2 * X)) = 8 * c₁ * ((E.degree2 : ℝ) ^ 2 * X) := by ring
  have e2 : (c₂ + 8 * c₁) * (E.degree2 : ℝ) ^ 2 * X = c₂ * ((E.degree2 : ℝ) ^ 2 * X) + 8 * c₁ * ((E.degree2 : ℝ) ^ 2 * X) := by
    ring
  have hRadiusSqMulAssoc : c₂ * (E.degree2 : ℝ) ^ 2 * X = c₂ * ((E.degree2 : ℝ) ^ 2 * X) := by ring
  rw [hsum, e2]
  rw [e1] at hle
  rw [hRadiusSqMulAssoc] at ht
  linarith

end AdaptedSectionFiniteness
end ZeroEstimates.Field
