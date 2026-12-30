import PCurvature.Hull.Unit.Line.Thin

namespace PCurvatureTheory.Hull.Thin
open GaussianFoundations Maass

theorem exists_responses [AnyUnit] {L : Lin} [World L] (W : AllFields AnyUnit.scale L) :
    ∃ (𝓜 : Responses ℚ L) (C : ℝ), 𝓜.div = W.rat.div ∧ Lines 𝓜 ∧ Bubbles 𝓜 C :=
  ⟨AnyWorld.responses W.rat W.unit_rat (Classical.arbitrary _), _, rfl, AnyWorld.lines .., AnyWorld.bubbles ..⟩

end PCurvatureTheory.Hull.Thin
