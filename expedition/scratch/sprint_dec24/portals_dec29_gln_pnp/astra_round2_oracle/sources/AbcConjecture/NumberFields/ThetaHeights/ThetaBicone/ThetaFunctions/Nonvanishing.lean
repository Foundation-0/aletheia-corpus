module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NormalizedForm
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.ThetaFunctionNonzero

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

theorem thetaFunctionNotZero_holds : ThetaFunctionNotZero :=
  fun g M τ _ hτ c => thetaFunctionNonzero_holds g M τ hτ c

end AbcNumberFields.ThetaHeights
