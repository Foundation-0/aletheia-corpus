/- Reading edition
Derives a theta dual lattice bound by chaining the fields of a bundle of preliminary
hypotheses through their stated implications.
-/

import P.Siegel.P.PreliminaryHeightFrameAssembly
import P.AdditionalResults.L.LieTraceDivisibilityAssembly
import P.Siegel.H.HodgeTraceMinimizationAndRigidity
import P.Siegel.L.LieLatticeReductionCounting
import P.Siegel.C.CommutantTransportAndCongruences
import P.Siegel.K.KroneckerAdjointEntryBounds
import P.Siegel.L.LieCentralizerBoundsAndConjugation
import P.Siegel.S.SubfoliationAssembly
import P.AdditionalResults.T.TraceOrthogonalPolynomialBounds
import P.AdditionalResults.T.TranslationOperatorRules
import P.AdditionalResults.E.EntireFunctionIntegerZerosBound
import P.AdditionalResults.L.LineVanishingDecayBound
import P.AdditionalResults.N.NonDiscreteLatticeClosureLines
import P.AdditionalResults.T.ThetaVanishingDescentViaDensity
import P.AdditionalResults.O.OrbitCountingFiltration
import P.AdditionalResults.G.GreedyStagedColumnBasis
import P.AdditionalResults.H.HadamardStyleDeterminantBound
import P.AdditionalResults.G.GaloisNormLowerBoundDecay
import P.AdditionalResults.A.AnnihilatorDescentAssembly
import P.AdditionalResults.G.GaloisCompatibilityLevelDescent
import P.AdditionalResults.G.GaloisEnclosuresWithComplexExtensions
import P.AdditionalResults.T.ThetaPeriodicityAndLevelReduction
import P.AdditionalResults.T.ThetaGaloisLevelGroup
import P.AdditionalResults.C.CosetCoveringAndTwoTorsion
import P.AdditionalResults.T.ThetaAuxiliaryRelationsAssembly
import P.AdditionalResults.A.AuxiliaryParameterChoice
import P.AdditionalResults.D.DyadicRelationsExtendToSubspace
import P.AdditionalResults.H.HeisenbergTranslationDenominators
import P.AdditionalResults.T.ThetaPairingIntegralityAssembly
import P.Siegel.T.ThetaCoordinateIdentities
import P.AdditionalResults.T.ThetaTorsionValueReduction
import P.AdditionalResults.T.TensorPowerThetaFunctions
import P.AdditionalResults.B.BoundedRationalSymplecticProjections
import P.AdditionalResults.B.BoundedProjectionsOntoMatrixAlgebras
import P.AdditionalResults.C.ComplexEmbeddingsAndFiniteOrbitBounds
import P.Siegel.T.ThetaLevelCongruences

set_option autoImplicit false
namespace Siegel2.ThetaAndLieBounds

theorem preliminary_hypotheses : PreliminaryHeightHypotheses where
  hA1 := ThetaMatrixArithmetic.translation_rules_hold
  hA2 := ThetaMatrixArithmetic.theta_level_group_properties
  hGradient := ThetaMatrixArithmetic.line_bound_of_complex_bound
  transcDerivations := ThetaMatrixArithmetic.transcendence_derivations
  derivationDescent2 := ThetaMatrixArithmetic.vanishing_descent_of_density
  hB1 := ThetaMatrixArithmetic.orbit_filtration_exists
  hBLower2 := ThetaMatrixArithmetic.exists_staged_basis
  wittPairRing := ThetaMatrixArithmetic.det_norm_le_prod_residual_bounds
  substSystem := ThetaMatrixArithmetic.substitutionDerivativeSystem_holds
  annihilatorDescent := ThetaMatrixArithmetic.annihilator_descent_of_inputs
  auxIndex2 := ThetaMatrixArithmetic.analytic_implicit_root_proof
  hOneLe2 := ThetaMatrixArithmetic.exists_galois_enclosure_with_lifts
  hMulVec4 := ThetaMatrixArithmetic.ComponentCoverFromAction
  recursiveBound2 := ThetaMatrixArithmetic.CoverSurjectiveFromConnected
  hDPos3 := ThetaMatrixArithmetic.covering_and_torsion_bounds
  auxChain := ThetaMatrixArithmetic.algebraic_integer_galois_of_inputs
  auxStep2 := ThetaMatrixArithmetic.fieldEmbeddingTransfer_holds
  diagonalEstimates := ThetaMatrixArithmetic.reduction13
  valuativeCert := ThetaMatrixArithmetic.implies2
  hDZeroInput := ThetaMatrixArithmetic.pairing_integrality_of_inputs
  hD0 _ := ThetaMatrixArithmetic.cast_finrank_pos
  coreData := ThetaMatrixArithmetic.D.last_stage_size_bound
  tensorPower := ThetaMatrixArithmetic.thetaTensorPowerProperties_holds
  hR1 := ThetaMatrixArithmetic.trace_duality_and_real_span
  traceBounds := ThetaMatrixArithmetic.Z.hOneLeZ2
  hZ2 := ThetaMatrixArithmetic.Z.dvd_of_hat_eq_zero
  hK0 _ := ThetaMatrixArithmetic.hK6
  hEBoundAux := ThetaMatrixArithmetic.lieTrace_divisibility_bound
  termModel2 := ThetaMatrixArithmetic.taggedIndexImage
  euclideanPlane _ _ := ThetaMatrixArithmetic.e2
  stabilizers := ThetaMatrixArithmetic.e3
  projectionBounds := ThetaMatrixArithmetic.hEstimate12
  hEpsBound2 := ThetaMatrixArithmetic.hRelBound
  hF0 := ThetaMatrixArithmetic.hAtZero3
  hInput28 := ThetaMatrixArithmetic.paired_row_product_of_base_input
  binaryField := ThetaMatrixArithmetic.norm_lower_bound_of_conjugate_bounds
  hD1 := dist2
  hTwoPowLe6 := theta_standard_rational
  rootData5 := two_pow_d_le_D
  rhoBlocks := complex_rho_grade_one_blocks
  galoisInverse := complex_rho_grade_two_blocks
  galoisTransport2 := hComp10
  shiftBound2 := hComp11
  hLeGFifth := hSizeBound9
  factorBound := hGLe4
  auxFact := dyadic_theta_dependence2
  blockBound := T.hDoubleG
  hGEight := T.hDoubleBound
  heightCompare := T.zilber_pink_main
  hK1 := T.k1_2
  galoisStep := T.special_closure_of_analytic_curve
  reductionStep := T.conj_entry_bound_assembly
  energyStep2 := T.unique_point_of_shared_frame
  mainStep3 := T.hEstimate13
  gramStep := T.zilber_pink_of_orthogonal_to_both
  lieDomainStep := T.all_statements_of_orthogonal_to_both
  blockStep := T.both_finiteness_of_orthogonality
  hCXAux := kernelLevel_proof
  hCXBound := uniform_descent_from_aux_bounds
  hCX := framework_assembly

theorem uniform_bounds_of_frame (f : Frame) : uniformKernelLevelBound ∧ uniformDimensionDescent ∧ (uniformHeightOrSubspace → torsionLevelFromThreeBounds) := uniform_bounds_of_preliminary_hypotheses preliminary_hypotheses f

theorem theta_dual_lattice_bound : ThetaMatrixArithmetic.DualPairingDenominatorBound := preliminary_hypotheses.hDZeroInput preliminary_hypotheses.hA1 (preliminary_hypotheses.auxChain preliminary_hypotheses.hA1 (preliminary_hypotheses.hGradient preliminary_hypotheses.hA2)
  (preliminary_hypotheses.annihilatorDescent preliminary_hypotheses.hB1 preliminary_hypotheses.hBLower2 preliminary_hypotheses.wittPairRing preliminary_hypotheses.substSystem) preliminary_hypotheses.hOneLe2 (preliminary_hypotheses.hMulVec4 preliminary_hypotheses.hA1)
  (preliminary_hypotheses.recursiveBound2 preliminary_hypotheses.auxIndex2 (preliminary_hypotheses.hMulVec4 preliminary_hypotheses.hA1)) preliminary_hypotheses.hDPos3) preliminary_hypotheses.auxStep2
  (preliminary_hypotheses.diagonalEstimates preliminary_hypotheses.hA1 (preliminary_hypotheses.derivationDescent2 preliminary_hypotheses.transcDerivations)) (preliminary_hypotheses.valuativeCert preliminary_hypotheses.hA1)

end Siegel2.ThetaAndLieBounds
