/- Reading edition
Combines an étale chart reduction input with bounded fiber witnesses to prove the étale
lifting statement, taking the uniform constant equal to one.
-/

import P.PureShimura.P.PointCountSetupAndIntegralLifts
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.A.ArithmeticReductionStepStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.hasTranslationInvariantSize
open Matrix Finset Datum2 PureShimura2.L Complex
open normProduct (Frame GaussianRayAgreement Over IsBoundedIsogeny translateWitt ratMatrixToComplex)
open LatticeModel (Environment IsLiftedFrobeniusMatrix IsPrimrecBoundedIndex IsLiftCompatible HasIndexFactorization AsympMonotone isWeightTriangular isLatticeAutomorphism isGaugeCompatible)
variable {D : Datum2} {y : Vec2 D.n ℝ}
section
variable {s : normProduct.GradedPairingData} {E : Matrix (Fin s.N) (Fin D.n) ℂ}
variable (F : Frame s y E)
include F
variable (hy : y ∈ D.X)
include hy
end
variable {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] (e : Environment D C p) {R : Type} [CommRing R]
theorem etale_unit_minor_lifting_of_inputs (levelSubgroupEtaleReduction_holds : LatticeModel.LevelSubgroupEtaleReduction) (hBoundedFibers3 : LatticeModel.boundedFiberWitnesses) : etaleUnitMinorLifting := fun _ _ _ _ => ⟨1, one_pos, fun _ _ e _ _ _ a _ => exists_integral_lift_of_unit_jacobian e levelSubgroupEtaleReduction_holds hBoundedFibers3 a⟩
end PureShimura2.hasTranslationInvariantSize
