/- Reading edition
Records that uniform basis degree bounds persist when vector entries are replaced by
powers of entries or by nonzero scalar rescalings, with appropriately enlarged bounds.
-/

import P.PureShimura.F.FurtherPropertiesHypothesisCatalogue
import P.PureShimura.G.GlobalFormFamilyConstruction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.Ab.H
export PureShimura2.FurtherProperties (IsBoundedAlgebraic HasBoundedRepresentative siegelKernelSpanBound IntegralBoundedRelation Condition BoundedSeminormKernelGenerators boundedCoordinateWitness thetaHeightFromCommutingMatrices LinearDescentOfTrivialTorsionFiber ComplexStructureAlgebraicBound JointCoefficientBound TransformationBound IntegralBasisChange BoxColumnHeightBound denominatorBound ThetaSpanInductionStep uniformDegreeBoundStatement StructuralData boundedProjectiveInversePolynomials thetaRatioHeightBound existsGradedFamily boundedHeightBasis)
open Matrix Complex PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.EntrywiseAnalyticAt.P PureShimura2.ModularFunctionBounds.GaloisTransferData
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator ExponentVector IsReduced2 SubFamily IsTrivialOn FrameworkConditions HasBoundedRepresentative IsBoundedAlgebraic)
open EntrywiseAnalyticAt (domainActionMatrix)
open Siegel2 (CoordinateFamily MatrixFamily EventuallyOnPositiveMultiples)
open NormedSpace (exp)
section
variable {κ κ' : Type} {β β' : ℝ} {x : κ → ℂ} {x' : κ' → ℂ}
theorem uniform_basis_bound_of_pow (h : HasBoundedRepresentative β x) (k : ℕ) (l : k * β ≤ β') (n : x' ≠ 0) (e : ∀ i, ∃ j, x' i = x j ^ k) : HasBoundedRepresentative β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨n, s ^ k, pow_ne_zero _ s0, fun i => (e i).elim fun j q => by rw [q, ← mul_pow]; exact FurtherProperties.P.mono (FurtherProperties.P.pow (a j) k) l⟩
theorem uniform_basis_bound_of_scaled (h : HasBoundedRepresentative β x) (l : β ≤ β') {x' : κ → ℂ} {c c' : ℂ} (c0 : c ≠ 0) (c1 : c' ≠ 0) (e : ∀ i, c * x i = c' * x' i) : HasBoundedRepresentative β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨fun z => h.1 (funext fun i => (mul_eq_zero.1 ((e i).trans (by simp [z]))).resolve_left c0), s / c * c',
    mul_ne_zero (div_ne_zero s0 c0) c1, fun i => by rw [mul_assoc, ← e, ← mul_assoc, div_mul_cancel₀ _ c0]; exact FurtherProperties.P.mono (a i) l⟩
end
variable {D H : Datum2} {l l' : SquareMatrix D.n ℚ} {y z : Vec2 D.n ℝ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {γ : IntGL D.n}
  {t : SquareMatrix D.n ℚ} {B B' : ℕ}

end PureShimura2.ModularFunctionBounds.Ab.H
