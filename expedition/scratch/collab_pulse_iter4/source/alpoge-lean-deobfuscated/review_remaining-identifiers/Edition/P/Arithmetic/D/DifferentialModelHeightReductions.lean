/- Reading edition
Defines implications from bounded primitive differential models to bounded plane models
and to a reduction controlling model and point heights.
-/

module
public import P.Arithmetic.C.CurveBasesDifferentialsAndIndependentCopies
public import P.Arithmetic.P.PlaneModelHeightAndPointReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves.PlaneModels
open ArithmeticCore.HankelDeterminantsAndCurves

def PrimitiveDifferentialModelReduction : Prop := RegularDualBasisExistence → DifferentialBasisProperties → ∀ n, Constructions3 n → HasPlaneModelOfBoundedDegree n

def HeightReductionOfDifferentialModel : Prop := ∀ n, Constructions3 n → HeightReductionOfMonotoneErrorInput n

end ArithmeticCore.HankelDeterminantsAndCurves.PlaneModels
