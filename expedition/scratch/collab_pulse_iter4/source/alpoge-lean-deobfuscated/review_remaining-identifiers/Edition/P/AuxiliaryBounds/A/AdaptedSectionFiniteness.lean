/- Reading edition
Shows the generic fibre of an adapted section family has finitely many step values and is
finitely basic, using the finite range of section indices.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer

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

theorem finite_basic_data_fiber {k : ℕ} (E : h.ExpansionData k) {p : L × L} (hp : E.IsAdapted p) : h.isFiniteBasic (E.eval2 p) := by
  refine ⟨?_, fun a => ?_⟩
  · refine Set.Finite.subset (((Set.finite_Iic (2 * E.degree2)).image
      (fun e => (E.sectionSubmodule e).map (LocalModels.evalRow p e))).union (Set.finite_singleton ⊤)) ?_
    rintro _ ⟨a, rfl⟩
    rw [LocalModels.Data2.eval_step_eq_map E.toData2 hp]
    by_cases he : E.stepIndex a ≤ 2 * E.degree2
    · exact Or.inl ⟨E.stepIndex a, he, rfl⟩
    · exact Or.inr (LocalModels.Data2.eval_sections_eq_top E.toData2 hp (by omega))
  · rw [LocalModels.Data2.eval_step_eq_map E.toData2 hp]
    exact SubmoduleModel.Generated.map _ (LocalModels.Data2.word_saturatedFamily_and_sections E.toData2 (fun v b => (E.fin v).2 b) 0 (E.stepIndex a)).2

end AdaptedSectionFiniteness
end ZeroEstimates.Field
