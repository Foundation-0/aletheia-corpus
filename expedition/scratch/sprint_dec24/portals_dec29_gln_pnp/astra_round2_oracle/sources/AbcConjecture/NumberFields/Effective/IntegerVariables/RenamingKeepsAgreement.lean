import AbcConjecture.NumberFields.Effective.IntegerVariables.Statement

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Var
open AbcFoundations AbcFoundations.Heights AbcNumberFields.E

def renameMeasurableEquiv (g : GG) : NameSampleSpace ≃ᵐ NameSampleSpace where
  toEquiv := g.1.symm
  measurable_toFun := measurable_g g⁻¹
  measurable_invFun := measurable_g g

theorem offMv : OffMv := by
  intro σ _ Z Z' π g _ _ h
  have hP : UniformNameMeasure.map (renameMeasurableEquiv g) = UniformNameMeasure := prob_map_group_eq g⁻¹
  have hs : {ω | ∃ α, mvF g Z α ω ≠ mvF g Z' α ω} =
      (renameMeasurableEquiv g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω} := rfl
  have he : UniformNameMeasure.real ((renameMeasurableEquiv g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) = UniformNameMeasure.real {ω | ∃ α, Z α ω ≠ Z' α ω} := by
    simp only [Measure.real]
    rw [← (renameMeasurableEquiv g).map_apply, hP]
  unfold Off pr at h ⊢
  rw [hs, he]
  exact h

end AbcNumberFields.E.Var
