/- Reading edition
Combines height, modular polynomial, theta symmetry and paired flag transfer inputs to
derive exponential trace bounds, then feeds these into the final assembled statement.
-/

import P.MixedShimura.D.DenominatorsAndAlternatingFormIdentities
import P.MixedShimura.L.LocalDataProductSplitting
import P.MixedShimura.N.NilpotentBlockProductReduction
import P.MixedShimura.T.TorsionExclusionViaSymmetricTranslates
import P.MixedShimura.H.HeightInequalityAndInductionDrop
import P.MixedShimura.H.HeightBoundedRationalSymplecticMatrices
import P.MixedShimura.E.ExtensionCompatibilityAssembly
import P.MixedShimura.S.SymplecticReductionEntryBounds
import P.MixedShimura.B.BlockDiagonalProjectorRealization
import P.MixedShimura.S.SkewIntegralAdjugatesAndProjectors
import P.MixedShimura.G.GramDeterminantTraceIdentities
import P.MixedShimura.B.BlockDiagonalProductsAndProjectorTransport
import P.MixedShimura.P.ProjectorTraceIdentities
import P.MixedShimura.M.MixedArithmeticRescaling
import P.MixedShimura.H.HeightFieldExtensionsAndShifts
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2 NumberField
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio depth4 smallAdmissibleCorrespondence hasSmallSubSpecial isSpecialUpTo SmallSubSpecialStatement DimensionReductionStatement GlobalSections2 symmetricSpan ht LaurentPoly isInertConjugate IsInertiaOnAlgebraic specializationData4 placeCountOrCorrespondence WeightedTensor maximalThetaAtPlace DiagonalTorsion weights5 pairIndicatorQuadraticValue)
open MixedShimura2.MixedArithmeticBounds (firstRadius rowSchedule Ext HeightAxioms ThetaSymmetry NormalizedEvaluationBound EvaluationFieldDegreeBound TraceExponentialBounds)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem trace_exponential_bounds_holds (E : Ext) (h0 : GlobalSections2) (h1 : HeightAxioms) (equivC : ThetaSymmetry) (tr : Special2.HasPairedFlagTransfer) (hyPolar : MixedArithmeticBounds.thetaCoordAt) (nz : MixedArithmeticBounds.ThetaNonvanishing4) : TraceExponentialBounds :=
  ValuationGaloisDescent.beta nz E h0 h1 equivC (consequence_of_common_and_shared E.fr.hOneLeL4) (Special2.K.mixed_bounds_first_holds E tr hyPolar) (Special2.K.optimal_statement_holds E) (Special2.K.mixed_bounds_second_holds E)
theorem final_of_trace_bounds (E : Ext) (extInput : WeaklySpecialLatticeStatement) (hRegular18 : ProductCompatibilityStatement) (g2 : GaloisTransportUnique) (h0 : GlobalSections2) (h1 : HeightAxioms) (equivC : ThetaSymmetry) (tr : Special2.HasPairedFlagTransfer) (hyPolar : MixedArithmeticBounds.thetaCoordAt)
    (b : TraceExponentialBounds) : DimensionReductionStatement :=
  have hMain := atypical_framework_holds E hRegular18 block_diagonal_factorization_proof coordinate_embedding_properties
  effective_product_reduction_proof E g2 h0 (block_reduction_of_ext E hRegular18 (reduction_of_ext E)) (split_data_transport_reduction_proof E (gram_bound_holds2 E) (consequence_of_common_and_shared E.fr.hOneLeL4) (projector_realization_holds E) (ValuationGaloisDescent.projectorTransport_of_ext E)) hMain
    (product_decomposition_reduction_holds extInput hRegular18 E diagonalize_symplectic_idempotent coordinate_embedding_properties hMain (Special2.G.split_orbit_inclusion ⟨E.fr.hOneLeL4, E.fr.hL2, E.zero_add_shift_eq_mixed_add_zero.1, E.zero_add_shift_eq_mixed_add_zero.2.1, E.zero_add_shift_eq_mixed_add_zero.2.2.1, E.zero_add_shift_eq_mixed_add_zero.2.2.2.1,
      E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.1, E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.2.1, extInput, hRegular18⟩ E.fr.existsSubspace))
    (ValuationGaloisDescent.quadraticForm3 E h0 h1 equivC (Special2.K.mixed_bounds_first_holds E tr hyPolar) (Special2.K.optimal_statement_holds E) (Special2.K.mixed_bounds_second_holds E)) (Assembly7.main_bound_holds E h0 h1 (gram_bound_holds2 E) hMain b)
    (product_pair_bound_reduction_holds E extInput hRegular18 coordinate_embedding_properties hMain)
end MixedShimura2.PointedDifferentialAlgebra
