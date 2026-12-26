/- Reading edition
Combines the same family of analytic, Lie-theoretic and estimate hypotheses, with a
variant index bound, to derive a further effective statement whose content is defined
elsewhere.
-/

import P.Siegel.T.TwoAdicPowerVanishing
import P.Siegel.S.ShortWordsAvoidingSubspaces
import P.Siegel.N.NestedPowerArithmeticBound
import P.Siegel.H.HarnackInequalityUpperHalfPlane
import P.Siegel.U.UpperHalfPlaneComparisonProof
import P.Siegel.E.ElementaryExponentDominationLemmas
import P.Siegel.I.IntegralGramDeterminantBounds
import P.Siegel.U.UnipotenceFromLinearGrowth
import P.Siegel.I.IntegerPolynomialCoefficientBounds
import P.Siegel.S.SiegelQuadraticFormPolarization
import P.Siegel.P.ParameterSelectionInequalities
import P.Siegel.T.TorsionReductionRigidityProof
import P.Siegel.B.BlockRestrictionAndSymplecticConjugation
import P.Siegel.C.ConjugatedRepresentationsAndSmallQuotients
import P.Siegel.R.RealSpanTransportOfLieConditions
import P.Siegel.E.ExponentialDominanceBounds
import P.Siegel.S.SpectralProjectionVanishing
import P.Siegel.C.CubicFactorIdentityProof
import P.Siegel.N.NonvanishingNearIntegerPoints
import P.Siegel.A.AlgebraicallyIndependentPointsDense
import P.Siegel.P.PositiveTraceNonnegativity
import P.Siegel.M.MonotonicityAndModulusCombination
import P.Siegel.C.ConjugationInvarianceOfData
import P.Siegel.P.PigeonholeMatrixRepetition
import P.Siegel.M.MatrixEntryBoundsAndChains
import P.Siegel.T.ThreeCirclesZeroDecay
import P.Siegel.C.CoveringLiftProofs
import P.Siegel.S.SeparatedFiniteSetsAndRetraction
import P.Siegel.P.PowerSumHankelRootCount
import P.Siegel.L.LocalSectionExtension
import P.Siegel.D.DiscChainEncodingProofs
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)

theorem main_statement_of_analytic_inputs (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (exists_singleton_norm_lower_bound : hCoordBounds) (locUnif : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) (energyBounds : SubvarietyBasicProperties) (minLie : MinimalLieDomainProperties) (hBlock5 : BlockLieProducts) (map_arithmeticAction2 : LieDomainTransportByIsomorphism)
    (defectIdeal : LatticeIndexBound) (u1 : AnalyticUniformization.hNeg) (hFirstCond : AnalyticUniformization.hOneLeJ) (hSum8 : AnalyticUniformization.hLambdaBounds) (hStep53 : AnalyticUniformization.hJCube) (hUniform12 : AnalyticUniformization.AdjointRepresentationExists) (hUniformization : AnalyticUniformization.PolynomialComplementConnected) (hRecursiveBound : AnalyticUniformization.recursive_bound_spec)
    (coveringMap_holds : AnalyticUniformization.CoverIsCoveringMap) (analyticContinuation_holds : AnalyticUniformization.AnalyticLiftingUpperHalfPlane) (hPowEq19 : AnalyticUniformization.LatticeSpanProperty) (mon : AnalyticUniformization.CanonicalHeightBoundForInducedHom) (hRigidity : AnalyticUniformization.RationalLieSubalgebraExists) : FinitenessStatement2 :=
  have h2 := haAux6 hFirstCond hSum8 hStep53 hA7
  have e1 := gram_bound_holds l1 routing_lower_bound
  have c := selectCoordinateBlock hSum8 hStep53 chain_field_results h2 e1
  have d2 := IsKeyConsistent.doubling_compatibility_assembly l1 hSum8 hStep53 IsKeyConsistent.blockDiag_package
  have f := IsKeyConsistent.diagonal_doubling_assembly hSum8 IsKeyConsistent.blockDiag_package d2 (IsKeyConsistent.bounded_rows_of_large_det_assembly hUniform12 (IsKeyConsistent.tensor_polynomial_family_compat u1 hStep53) hPowEq19)
    (IsKeyConsistent.rigidity_bucket_assembly hStep53 mon hRigidity overflow_le_bucket_capacity)
  main_reduction_assembly l1 routing_lower_bound exists_singleton_norm_lower_bound locUnif overflow_le_bucket_capacity energyBounds minLie hBlock5 map_arithmeticAction2 defectIdeal hSum8 hStep53 d2
    (assemble_reduction_inputs hFirstCond hSum8 hStep53 hUniformization hRecursiveBound coveringMap_holds analyticContinuation_holds d2 f chain_field_results h2 e1 c continuous_lift_unique analytic_disc_lift path_and_homotopy_lifting avoiding_retraction_exists joined_in_thickening
      generic_root_count_bound local_separation_of_slices generic_join_transfer complement_connected_dense local_section_joins_base local_section_extension straight_path_chain_bound principal_model_reduction assemble_height_transfer disc_chain_encoding monodromy_bounded_chain
      haLower2 wittVariables remaining_condition periodStatement monoElt controlled_approx_of_same_point IntegerRelationBound.sector_and_auxiliary_inputs FrobeniusInputs.polynomial_coeff_estimate nonvanishing_near_int_point exists_algIndep_near expansion_bound zilber_pink2)
    chain_field_results h2 e1 c nonvanishing_short_word common_nonvanishing_element scaled_adjoint_product_nonneg blockMinGram fourPermutations G.stabilizer_centralizer_inputs_hold height_bound_of_growth_and_placement hLiftCongr G.complex_structure_bound_step G.lie_reduction_assembly G.polyBounded_stabilizer_main G.pairing_mem_span_conj G.trace_duality_and_real_span G.conditional_main G.lieEnvelopeReduction_holds hScaledBound exists_const_smul_of_torsion_lifts IntegerRelationBound.uniformizerBounds_holds
    IntegerRelationBound.gram_factor_of_inputs assemble_repeated_bound IntegerRelationBound.projection_vanishing_assembly IntegerRelationBound.effective_bound_assembly conjugation_invariance G.oneUnitWitt G.main_theorem4 interp
end Siegel2.uniformHeightOrSubspace
