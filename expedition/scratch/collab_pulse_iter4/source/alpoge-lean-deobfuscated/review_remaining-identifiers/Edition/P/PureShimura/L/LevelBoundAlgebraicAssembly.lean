/- Reading edition
Combines torus decomposition facts, stabilizer bounds, fixed-point orbit bounds, Siegel
lifting, minimal Lie domain properties and automorphism inputs to derive an algebraic
level bound for any scheme.
-/

import P.PureShimura.P.PadicCongruenceCoverCount
import P.PureShimura.B.BoundedQuotientFamilyAssembly
import P.PureShimura.F.FinitenessBranchAssembly
import P.PureShimura.C.CommutingSemisimpleSetCardinality
import P.PureShimura.C.ConjugationIntoLevelThreeSubgroup
import P.PureShimura.W.WeightOneOrbitCountAssembly
import P.PureShimura.C.CoreBoundFinalAssembly
import P.PureShimura.A.AlgebraProjectionBoundsAssembly
import P.PureShimura.B.BoundedProjectorRealizationProof
import P.PureShimura.Q.QuotientBoundsFromExponentials
import P.PureShimura.S.SchemeClassZeroBoundProof
import P.PureShimura.M.MainReductionProof
import P.PureShimura.C.CentralIdempotentDataAssembly
import P.PureShimura.U.UnitModulusCountAssembly
import P.PureShimura.F.FieldDegreeStatementProof
import P.PureShimura.L.LargeEntryWitnessAssembly
import P.PureShimura.B.BoundedCentralizerBasis
import P.PureShimura.F.FixedPointOrbitBoundProof
import P.PureShimura.C.CellOrbitBoundAssembly
import P.PureShimura.A.AdelicClosureOfArithmeticPoints
import P.PureShimura.H.HermitianProjectorTraceInequalities
import P.PureShimura.R.ReductionExistenceFinal
import P.PureShimura.G.GoodReductionBoundProof
import P.PureShimura.E.ExponentialLiftingProof
import P.PureShimura.U.UnipotentProductsAssembly
import P.PureShimura.M.ModularRealizationsAssembly
import P.PureShimura.B.BoundedSymplecticDiagonalizationProof
import P.PureShimura.E.EmbeddingDomainCorrespondenceProof
import P.PureShimura.P.PolynomialClosureAssembly
import P.PureShimura.D.DivisorCountBoundsProof
import P.PureShimura.P.ProjectionWitnessProof
import P.PureShimura.R.ReductionExistenceInterface
import P.PureShimura.L.LiftedCellExistenceFinal
import P.PureShimura.M.ModularImageIndexFinal
import P.PureShimura.D.DefinableLevelBoundFromInputs
import P.PureShimura.G.GaloisDescentForReductionData
import P.PureShimura.B.BoundedIndexPreimageProof
import P.PureShimura.D.DeepCongruenceFromLifting
import P.PureShimura.P.PadicLimitsOfIntegerSequences
import P.PureShimura.T.ThetaAnalyticContinuationProof
import P.PureShimura.I.IntegralEntryBoundAssembly
import P.PureShimura.T.TraceProjectionBoundAssembly
import P.PureShimura.B.BoundedSubdatumReductionInterface
import P.PureShimura.F.FrobeniusFiltrationInterface
import P.PureShimura.C.CongruenceSetCountingAssembly
import P.PureShimura.M.ModelTransitionBoundsFinal
import P.PureShimura.A.AbelianFrameLiftFinal
import P.PureShimura.H.HeightsFromUniformFinal
import P.PureShimura.C.ComponentBoundsFromLifting
import P.PureShimura.C.ConductorBoundAssembly

set_option autoImplicit false
namespace PureShimura2.PadicLevelBounds
open HasBoundedProjectiveCoords AdelicCongruence

theorem level_bound_algebraic_of_inputs [PureShimuraBounds2.T.Sc] [PureShimuraBounds2.T.HasSizeBound Datum2] [PureShimuraBounds2.X.hzPrimeBound] (ty : GeometricPointStabilizers.TorusDecompositionFacts) (el : GeometricPointStabilizers.T.uniformPointStabilizerBound) (exists_fourth_roots : T.fixedPointOrbitBound) (approximate_nilpotent_ad_exp : E.ArithmeticElementsLiftToSiegel) (minLie : F.MinimalLieDomainProperties) (aut : Siegel2.F.domainAutomorphismProperties)
    (S : Scheme2) : LevelBoundAlgebraic.definableLevelBoundStatement S :=
  have hAux := good_reduction_bound_holds3
  have ex := exponential_lifts_holds
  have un := unipotent_products_of_inputs hAux ex
  have fa := modular_realizations_of_inputs hAux ex un
  have fb := finiteness_branch_of_inputs hAux ex un fa
  have de := bounded_quotient_family_of_inputs fb un ex hAux
  have ap := auxiliary_bound_of_function_estimate approximate_nilpotent_ad_exp unipotent_exponential_bounds
  have sp := symplectic_diagonalization_of_bounds hAux
  LevelBoundAlgebraic.definable_level_bound_of_inputs S (AbelianFrameLift.boundedAbelianFrameLift_holds projection_witness_holds (ComplexRootDecomposition.central_idempotent_data_of_inputs ty el main_statement_of_inputs4) (exponentialTransportMatrix.retractionForLocalCharts_of_minimal structure_properties minLie) field_degree_statement_core degree_bound_statement_holds main_statement_of_inputs4)
    (conductor_bound_of_inputs (IntegralBoundedRelation.polynomial_closure_of_inputs (IntegralBoundedRelation.large_entry_witness_of_inputs structure_properties main_reduction_holds3 fa un ex) (IntegralBoundedRelation.embedding_domain_correspondence_holds structure_properties) un commuting_set_card_bound main_reduction_holds3 ex structure_properties) main_statement_of_inputs4 commuting_set_card_bound)
    (LiftedCellExistence.liftedCellExists_holds (CellAssignment.reduction_exists_of_inputs aut CellAssignment.localShift_holds) (CellAssignment.component_bounds_of_lifting reduction_extension_holds) (HeightsFromUniform.heightsFromUniform_holds scheme_class_zero_bound_core reduction_extension_holds arithmetic_group_properties_hold main_statement_of_inputs4) (NilpotentWeightDecomposition.weight_one_orbit_count_core de ex hAux)
      (core_bound_of_inputs de (projection_bounds_of_exp ex) (algebra_projection_bounds_of_inputs hAux fb un ex) (NilpotentWeightDecomposition.bounded_projector_realization_core ex hAux congruence_cover_count) relIndex_conj_inversion congruence_cover_count ex hAux) conjugation_bound_holds (projection_bounds_of_exp ex) ap arithmetic_group_properties_hold)
    (local_spec_transfer ap) (cell_orbit_bound_core exists_fourth_roots ap) AdelicCongruence.set EquivariantBasisChanges.bounded_index_preimage_holds (ModularImageIndex.modularImageFiniteIndex_holds HasTaggedMatrixLimit.ultralimitFiltration (CellAssignment.deep_congruence_of_lifting hAux reduction_extension_holds) congruence_cover_count reduction_extension_holds arithmetic_group_properties_hold divisor_count_bounds_core)
    (ModelTransition.modelTransitionBounds_holds (Instances3.integral_entry_bound_holds main_statement_of_inputs4 (Instances3.traceProjectionValuationBound_holds main_statement_of_inputs4 sp hAux) transcendental_ratio_disc_variation rational_norm_bound_holds structure_properties) (ShiftedBaseIndex.bounded_subdatum_reduction_of_count unit_modulus_count_bound_core structure_properties) (ShiftedBaseIndex.frobeniusProjectiveFiltration_of_core sp rational_norm_bound_holds main_statement_of_inputs4 structure_properties) Bounds22.theta_analytic_continuation arithmetic_group_properties_hold
      reduction_extension_holds (local_spec_transfer ap)) divisor_count_bounds_core
end PureShimura2.PadicLevelBounds
