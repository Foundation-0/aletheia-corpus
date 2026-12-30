module

public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Statement
public import AbelianVarieties.ThetaHeight.JacobiReduction
public import AbelianVarieties.ThetaHeight.MinkowskiReduction

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

theorem minkowskiReduction_holds : MinkowskiReduction :=
  ThetaHeightTheory.Fresh.minkowski_of_jacobi ThetaHeightTheory.Fresh.jacobi_holds

end AbcNumberFields.ThetaHeights
