/- Reading edition
Establishes symmetry, a triangle inequality and stability under postcomposition for
disagreement bounds, together with a tail estimate and monotonicity of modular
approximation.
-/

import P.Arithmetic.I.IntegerCoordinateApproximationLawsPart2
import P.Auxiliary.P.ProductMeasuresAndUniformIntegerBoxesPart2

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.CoordIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels ArithmeticCore.E

theorem disagreement_map : disagreementUnderFunctions := by
  intro σ τ _ Z Z' π h f
  unfold IsAdapted at h ⊢
  refine le_trans (ModularEquidistribution.prob_mono fun ω hω => ?_) h
  obtain ⟨β, hβ⟩ := hω
  by_contra hc
  push_neg at hc
  exact hβ (congrArg (f β) (funext hc))

theorem tail_prob_le_box_approx_error : sizedTailBound := by
  intro X x π h
  obtain ⟨hl, ht⟩ := h
  have key := abs_sub_le_total_variation (pairConsistencyIndicator.map X) (uniformExpIntervalMeasure x) {y : ℤ | Real.exp x < |(y : ℝ)|}
  rw [map_measureReal_apply (measurable_of_local hl) MeasurableSet.of_discrete, measureReal_def (uniformExpIntervalMeasure _),
    PiMeasureBox.box_measure_outside_zero, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht

theorem disagreement_symm : disagreementSymmetry := by
  intro σ _ Z Z' π h
  unfold IsAdapted at h ⊢
  refine le_trans (ModularEquidistribution.prob_mono fun ω hω => ?_) h
  obtain ⟨α, hα⟩ := hω
  exact ⟨α, Ne.symm hα⟩

theorem disagreement_triangle : disagreementTriangle := by
  intro σ _ Z Z' Z'' π π' h h'
  unfold IsAdapted at h h' ⊢
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (ModularEquidistribution.prob_mono (B := fun ω => (∃ α, Z α ω ≠ Z' α ω) ∨ ∃ α, Z' α ω ≠ Z'' α ω)
    fun ω hω => ?_) ?_
  · obtain ⟨α, hα⟩ := hω
    by_cases h1 : Z α ω = Z' α ω
    · exact Or.inr ⟨α, h1 ▸ hα⟩
    · exact Or.inl ⟨α, h1⟩
  · exact measureReal_union_le (μ := pairConsistencyIndicator) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω}

theorem mod_approx_mono2 : ModularApproximationMonotonicity := by
  intro σ _ _ q _ Z E p p' h hp
  exact ⟨h.1, h.2.trans hp⟩

end ArithmeticCore.E.CoordIndex
