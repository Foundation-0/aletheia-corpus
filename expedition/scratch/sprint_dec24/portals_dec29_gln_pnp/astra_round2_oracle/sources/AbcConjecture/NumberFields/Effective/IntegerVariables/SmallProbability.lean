import AbcConjecture.NumberFields.Effective.IntegerVariables.Statement
import AbcConjecture.Foundations.Heights.ProductLaws.BoxLaw

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Var
open AbcFoundations AbcFoundations.Heights AbcNumberFields.E

theorem offMap : OffMap := by
  intro σ τ _ Z Z' π h f
  unfold Off at h ⊢
  refine le_trans (ShearDivision.residue_prob_mono fun ω hω => ?_) h
  obtain ⟨β, hβ⟩ := hω
  by_contra hc
  push_neg at hc
  exact hβ (congrArg (f β) (funext hc))

theorem sizedPrLt : SizedTailProbability := by
  intro X x π h
  obtain ⟨hl, ht⟩ := h
  have key := abs_sub_le_totalVariation (UniformNameMeasure.map X) (boxLaw x) {y : ℤ | Real.exp x < |(y : ℝ)|}
  rw [map_measureReal_apply (loc_measurable hl) MeasurableSet.of_discrete, measureReal_def (boxLaw _),
    ProductLaws.boxLaw_outside, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht

theorem offSymm : OffSymm := by
  intro σ _ Z Z' π h
  unfold Off at h ⊢
  refine le_trans (ShearDivision.residue_prob_mono fun ω hω => ?_) h
  obtain ⟨α, hα⟩ := hω
  exact ⟨α, Ne.symm hα⟩

theorem offTrans : OffTrans := by
  intro σ _ Z Z' Z'' π π' h h'
  unfold Off at h h' ⊢
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (ShearDivision.residue_prob_mono (B := fun ω => (∃ α, Z α ω ≠ Z' α ω) ∨ ∃ α, Z' α ω ≠ Z'' α ω)
    fun ω hω => ?_) ?_
  · obtain ⟨α, hα⟩ := hω
    by_cases h1 : Z α ω = Z' α ω
    · exact Or.inr ⟨α, h1 ▸ hα⟩
    · exact Or.inl ⟨α, h1⟩
  · exact measureReal_union_le (μ := UniformNameMeasure) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω}

theorem hatMono : HatMono := by
  intro σ _ _ q _ Z E p p' h hp
  exact ⟨h.1, h.2.trans hp⟩

end AbcNumberFields.E.Var
