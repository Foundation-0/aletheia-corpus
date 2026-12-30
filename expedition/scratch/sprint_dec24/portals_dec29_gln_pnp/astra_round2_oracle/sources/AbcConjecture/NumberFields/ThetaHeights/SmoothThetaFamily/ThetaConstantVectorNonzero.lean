module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaImageFieldOfDefinition

@[expose] public section

namespace AbcNumberFields.ThetaHeights

theorem nullVectorNonzeroLevelsOf_holds : NullVectorNonzeroLevelsOf := by
  intro hClassStatement₃ g
  refine ⟨2, two_pos, fun M hM hTwo τ hτ hZero => ?_⟩
  obtain ⟨c', -, hc'⟩ :=
    hClassStatement₃ g 2 M τ (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) le_rfl hM hTwo hτ
  exact hc' (congrFun hZero c')

end AbcNumberFields.ThetaHeights
