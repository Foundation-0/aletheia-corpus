module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Statements

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

theorem twistedRelationsRefl_holds : TwistedRelationsRefl := by
  intro g M L _ i τ
  simp only [twistedThetaRelations, thetaRelations, Equiv.refl_apply, one_mul]

end AbcNumberFields.ThetaHeights
