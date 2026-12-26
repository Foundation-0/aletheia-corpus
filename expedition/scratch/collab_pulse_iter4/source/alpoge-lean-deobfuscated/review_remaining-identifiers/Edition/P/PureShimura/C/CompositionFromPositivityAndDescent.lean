/- Reading edition
Derives the composite transport statement from a global positivity hypothesis and a
further descent hypothesis by assembling earlier construction lemmas.
-/

import P.PureShimura.B.BoundedCommonMultipleAssembly
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.SpecialPoints.R.RationalMatrixHeightEstimates
import P.PureShimura.E.ExplicitModularApproximationStatements
import P.PureShimura.C.CompositeFiltrationTransportStatement
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.CommutantLifting
open Matrix Finset PureShimura2.L
open W (reindexRat realSquareMatrix boundedIntegralGeneratorData isIrreducibleDatum FrameworkConditions Pair hasBoundedDenominator AdmissibleExtension ExponentVector)
open SubdataAndModularForms (queryKey neatCompatibleMonoid GaussianFiltrationData FixedLocusEmbedding hMem8 complexRho Intertwining2 DualityCondition)
open SubdataAndModularForms.A ModularFunctionBounds ModularFunctionBounds.GaloisTransferData
open ModularFunctionBounds.SubmoduleModel hiding M
set_option maxHeartbeats 1000000 in
theorem compositeTransport_of_positivity (pos : GlobalPositivityFromOnePoint) (ld : subdatumConstructionExplicit) : CompositeTransportStatement := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d σ₀ cut σ₁ hSigma hc U n => .up (.ofA (j := 23) (main_of_positivity_and_subdatum pos (subdatumConstructionExplicit.to_combined_input ld) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d σ₀ cut σ₁ hSigma hc U n)
  fun R b ⟨⟨⟨⟨s1, _⟩, _⟩, hFrame, hScale, _, hFrameAux, _⟩, _, p1, _, p2, ⟨u1, _, l, Ψ, hLeMul, hTripleDiffZero⟩, hCount⟩ => effective_bound_of_assumptions PureShimuraBounds2.B.HeightLinearAlgebra.Q.ratio_scalar_descends pos (subdatumConstructionExplicit.to_combined_input ld) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n R b hCount hFrame
    (PureShimuraBounds2.WeightedTensor.Decomposition3.certificateBoxes s1).1 (fun k => PureShimuraBounds2.WeightedTensor.matrix_bound_iff_entries_height.1 (hScale k)) (PureShimuraBounds2.WeightedTensor.matrix_bound_iff_entries_height.1 hFrameAux) (PureShimuraBounds2.WeightedTensor.matrix_bound_iff_entries_height.1 p1) (PureShimuraBounds2.WeightedTensor.matrix_bound_iff_entries_height.1 p2) d σ₀ cut σ₁ hSigma hc
    ⟨U, PureShimuraBounds2.WeightedTensor.matrix_bound_iff_entries_height.1 u1, Ψ, fun i j => PureShimuraBounds2.WeightedTensor.Decomposition3.polynomial_bound_mono3 (hLeMul i j) l, hTripleDiffZero⟩)
end PureShimura2.CommutantLifting
