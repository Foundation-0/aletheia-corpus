/- Reading edition
Combines arithmetic, geometric, and height estimates to obtain explicit subspace theorem
bounds and establishes computability of the resulting constants.
-/

import P.Roth.C.ComputableSubspaceBoundAssemblyPart2
import P.Roth.A.ArithmeticAnnihilatorBoundAssembly
import P.Roth.C.ComputableSubspaceBoundAssembly
import P.Roth.E.ExceptionalSubspaceBoundAssembly
import P.Roth.E.ExplicitKappa40Constant
import P.Roth.T.TruncatedCountingBoundAssembly
import P.Arithmetic.E.EffectiveAbcFromExplicitVanishingBounds
import P.Arithmetic.E.EffectiveAbcReductionAssembly
import P.Arithmetic.C.ComputableIterationAndPowerTowers
import P.Arithmetic.C.ComputableDegreeAndHeightBounds
import P.Arithmetic.E.ExplicitComparisonBoundArithmetic
import P.Arithmetic.N.NumberFieldVanishingReductionAssembly
import P.Roth.I.ImportedConstantComputable
import P.Roth.N.NormalHeightFromBoundedWeights
import P.Roth.F.FinitePlaceLogNormBounds
import P.Roth.R.RigidSubspaceVanishingSubsum
import P.Roth.R.RelationSystemAndDiscriminantBounds
import P.Roth.C.ComputabilityOfArithmeticBoundConstants
import P.Roth.W.WeightedRescalingLossBound
import P.Roth.A.ArithmeticAuxiliaryPointAssembly
import P.Roth.I.InfinitePlaceAuxiliaryConstruction
import P.Roth.F.FinitePlaceAuxiliaryExistenceProof
import P.Roth.S.SignedMinorHouseBounds
import P.Roth.I.InitialLevelNormEstimate
import P.Roth.P.PositiveLevelStageNormEstimates
import P.Roth.P.PrimeSelectionBlockSizeReduction
import P.Roth.P.PrimeSelectionFiveSquareBound
import P.Roth.L.LiftedRelationMembershipAssembly
import P.Roth.B.BinaryFormInterpolationInNullSpaces
import P.Roth.H.HalfKappa22BudgetBounds
import P.Roth.W.WittFrobeniusLiftSubstitution
import P.Roth.N.NormAndInfinitePlaceHouseEstimates
import P.Roth.L.LocalIdealMembershipAndBezoutBounds
import P.Roth.K.KappaComparisonIntegerRounding
import P.Roth.C.CofactorNormalProportionality
import P.Roth.A.AffineHeightTwoCoordinateControl
import P.Roth.I.InfinitePlaceHouseEstimates
import P.Roth.S.SuccessiveMinimaKappaBound
import P.Roth.M.MatrixImageCoordinateNormOrdering
import P.Roth.I.IntegralApproximationAtInfinitePlaces
import P.Roth.R.ReducedBasesNearSuccessiveMinima
import P.Roth.K.Kappa35EstimateFromC3Bound
import P.Roth.H.HeightControlledDenominatorClearing
import P.Roth.M.MinkowskiIntegralVectorScaling
import P.Roth.G.GaloisExtensionDiscriminantBound
import P.Roth.S.SuccessiveArchimedeanHeightMinima
import P.Roth.C.CauchyBinetAndCompoundMatrices
import P.Roth.W.WeightedAndUltrametricDeterminantBounds
import P.Roth.C.ComplementaryWedgeDeterminants
import P.Roth.R.RigidSubspaceHeightViaDeterminants
import P.Roth.R.RigidSubspaceHeightViaCramer
import P.Roth.B.BoundedHeightSubspaceNormal
import P.Roth.H.HeightAndFrameNormFoundations
import P.Roth.G.GaloisDescentForIntegerRelations
import P.Roth.H.HeightUnderExtensionsAndAutomorphisms
import P.Roth.I.IntegerRelationDescentWithHeightBound
import P.Roth.S.ScaledLinearFormBoundAssembly
import P.Roth.H.HeightsAfterPrependingOne
import P.Roth.Z.ZeroSumLocalFormSelection
import P.Roth.C.CoordinateSumFormHeightFormula
import P.Roth.Z.ZeroSumTailHeightComparison
import P.Roth.E.ExplicitGeneralPositionFrameBound
import P.Roth.F.FinitePlaceProximityNonnegativity
import P.Roth.S.SelectedFormsNonzero
import P.Roth.I.ImportedKappaComputationStatement
import P.Roth.F.FiveParameterBoundComputability
import P.Roth.L.LinearFormSubspaceDichotomy
import P.Roth.Z.ZeroSumNoSubsumHeightBound
import P.Roth.W.WedgeHeightBoundAssemblyProof
import P.Roth.F.FrobeniusLiftedWittRelationBounds
import P.Roth.A.AuxiliaryPolynomialWeightedHomogeneity
import P.Roth.W.WittScalingAndTwistedDerivativeBounds
import P.Roth.S.SingleSlotTeichmullerWeightScaling
import P.Roth.B.BinaryMinorCertificateAssembly
import P.Roth.W.WeightedFiltrationReductionLemmas
import P.Roth.W.WeightedEvaluationReductionProof
import P.Roth.W.WedgeHeightEstimateAssembly

namespace ArithmeticCore.Roth2.Subspace2
open ArithmeticCore.E

def importedKappa41 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa30_2 (importedKappa29 (blockPrimeSelectionBound
    importedConstantZero importedBlockSize) compositeKappa)

def finitePlaceAnnihilatorConstant : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := normalHeightTransferConstant importedKappa41

def combinedRigidConstant (n R d t : ℕ) : ℕ :=
  max (assembledSubspaceThreshold importedKappa41 secondMinkowskiConstant (reducedBasisConstant
      integralApproximationDegreeFactor) (wedgeRigidityConstant secondMinkowskiConstant) (fun _ _ d =>
      d) integralPointScalingConstant n R d t) (splitSubspaceCountBound n)

theorem binary_form_certificate_exists : WeightedRelationSpaceMembership :=
  witt_relation_reduction_of_lifts auxiliary_polynomial_existence2 derivative_vanishing_order_loss
      derivative_preserves_lower_weight signed_minor_elimination
  lifted_relations_membership weighted_evaluation_reduction2 exact_weight_evaluation_reduction

theorem arithmetic_solution_existence : BoundedPresentationExistence compositeKappa :=
  arithmetic_solution_assembly _ _ _ infinite_place_auxiliary_exists
    (finite_place_auxiliary_existence (bezout_with_height_bounds integer_rounding_bound norm_and_place_logHouse_bounds)
      weighted_exponent_rescaling_bound)
    (signed_minor_auxiliary_exists signed_minor_proportionality exists_pair_affine_height_bound
        two_variable_approximation_bound) initial_level_norm_estimate positive_level_norm_estimate
        norm_and_place_logHouse_bounds

theorem reduced_basis_bound2 : TriangularMinimaBasisBound (reducedBasisConstant integralApproximationDegreeFactor) :=
  triangular_minima_basis_bound permuted_coordinate_bound2 archimedean_integer_approximation

theorem successive_minima_product_bound : SuccessiveMinimaProductBound secondMinkowskiConstant :=
    successive_minima_product_bound3 permuted_coordinate_bound2

theorem large_gap_span_bound : MinimaGapImpliesWedgeRigidity (wedgeRigidityConstant secondMinkowskiConstant) :=
    minima_gap_wedge_rigidity_of_product_bound successive_minima_product_bound

section

theorem final_null_membership : MultiIndexFinalNullMembership :=
  final_null_membership_assembly binary_form_certificate_exists product_null_space_closure certificate_weight_budget
      lifted_relations_membership

theorem initial_annihilator_height_bound : IntegralNormalHeightBound importedKappa41 :=
  annihilator_bound_of_integer_vanishing uniform_integer_vanishing number_field_vanishing_reduction
      prime_selection_of_integer_vanishing prime_selection_transfer relation_system_size_bounds2
    discriminant_height_bounds arithmetic_solution_existence (final_null_membership) normal_height_from_bounded_weights

theorem finite_place_annihilator_bound : OrthogonalHeightBoundWith finitePlaceAnnihilatorConstant :=
    integral_normal_height_transfer _ (initial_annihilator_height_bound)

theorem explicit_subspace_bound : SubspaceGapWith (assembledSubspaceThreshold finitePlaceAnnihilatorConstant
    secondMinkowskiConstant (reducedBasisConstant integralApproximationDegreeFactor)
    (wedgeRigidityConstant secondMinkowskiConstant) (fun _ _ d => d) integralPointScalingConstant) :=
  subspace_bound_of_auxiliary_estimates (finite_place_annihilator_bound) wedge_height_bound_reduction
      subspace_bound_from_minima linear_forms_estimate successive_minima_product_bound reduced_basis_bound2
      compound_matrix_identities determinant_min_product_bound ultrametric_determinant_bound complementary_wedge_normal
      large_gap_span_bound rigid_subspace_height_bound_of_integral small_normal_to_proper_subspace
      integral_form_scaling_bound_finrank
    integral_vector_scaling_bound

theorem exists_subspace_bound : SubspaceGapExists := fun n R d t hn => ⟨_, explicit_subspace_bound n R d t hn⟩

theorem explicit_galois_subspace_bound : IntegerSubspaceGapWith (assembledRationalSubspaceConstant
    finitePlaceAnnihilatorConstant secondMinkowskiConstant (reducedBasisConstant integralApproximationDegreeFactor)
    (wedgeRigidityConstant secondMinkowskiConstant) (fun _ _ d =>
    d) integralPointScalingConstant galoisDiscriminantConstant) :=
  rational_subspace_bound_of_estimates (finite_place_annihilator_bound) wedge_height_bound_reduction
      subspace_bound_from_minima linear_forms_estimate successive_minima_product_bound reduced_basis_bound2
      compound_matrix_identities determinant_min_product_bound ultrametric_determinant_bound complementary_wedge_normal
      large_gap_span_bound rigid_subspace_height_bound_of_integral small_normal_to_proper_subspace
      integral_form_scaling_bound_finrank
    integral_vector_scaling_bound rational_subspace_bound_reduction galois_extension_discriminant_bound
    affine_height_embedding_invariant2 affine_height_automorphism_invariant integer_relation_descent_bound2

theorem exists_galois_subspace_bound : IntegerSubspaceGapExists := fun n R d t hn => ⟨_, explicit_galois_subspace_bound n R d t hn⟩

theorem explicit_exceptional_count_bound : UniformSubspaceTwoConstantBound (assembledSubspaceThreshold
    finitePlaceAnnihilatorConstant secondMinkowskiConstant (reducedBasisConstant integralApproximationDegreeFactor)
    (wedgeRigidityConstant secondMinkowskiConstant) (fun _ _ d => d) integralPointScalingConstant) subspaceCountBound :=
  subspace_gap_split_of_components (finite_place_annihilator_bound) wedge_height_bound_reduction
      exceptional_subspace_from_minima linear_forms_estimate successive_minima_product_bound reduced_basis_bound2
      compound_matrix_identities determinant_min_product_bound ultrametric_determinant_bound complementary_wedge_normal
      large_gap_span_bound rigid_subspace_height_statement small_normal_to_proper_subspace
    integral_form_scaling_bound_finrank integral_vector_scaling_bound height_basic_facts

theorem exists_exceptional_count_bound : SubspaceGapSplitExists :=
  ⟨subspaceCountBound, fun n R d t hn => ⟨_, explicit_exceptional_count_bound n R d t hn⟩⟩

theorem explicit_rigid_exponent_bound : UniformSplitSubspaceBound (assembledSubspaceThreshold importedKappa41
    secondMinkowskiConstant (reducedBasisConstant integralApproximationDegreeFactor)
    (wedgeRigidityConstant secondMinkowskiConstant) (fun _ _ d =>
    d) integralPointScalingConstant) splitSubspaceCountBound :=
  finiteness_of_auxiliary_bounds (initial_annihilator_height_bound) wedge_height_bound_assembly2
      uniform_split_subspace_bound linear_forms_estimate successive_minima_product_bound reduced_basis_bound2
      compound_matrix_identities determinant_min_product_bound ultrametric_determinant_bound complementary_wedge_normal
      large_gap_span_bound rigid_subspace_height_statement
    small_normal_to_proper_subspace integral_form_scaling_bound_finrank integral_vector_scaling_bound

theorem exists_rigid_exponent_bound : SplitSubspaceBoundExists :=
  ⟨splitSubspaceCountBound, fun n R d t hn => ⟨_, explicit_rigid_exponent_bound n R d t hn⟩⟩

theorem explicit_combined_rigid_bound : UniformSubspaceBound (combinedRigidConstant) :=
  effective_bounds_of_inputs2 (initial_annihilator_height_bound) wedge_height_bound_assembly2 uniform_split_subspace_bound
      linear_forms_estimate successive_minima_product_bound reduced_basis_bound2 compound_matrix_identities
      determinant_min_product_bound ultrametric_determinant_bound complementary_wedge_normal large_gap_span_bound
      rigid_subspace_height_statement
    small_normal_to_proper_subspace integral_form_scaling_bound_finrank integral_vector_scaling_bound height_basic_facts

theorem exists_combined_rigid_bound : SubspaceBoundExists := fun n R d t hn => ⟨_, explicit_combined_rigid_bound n R d t hn⟩

theorem explicit_zero_sum_bound : UniformZeroSumProximityBound (importedKappa39 importedKappa41 secondMinkowskiConstant
    (reducedBasisConstant integralApproximationDegreeFactor) (wedgeRigidityConstant secondMinkowskiConstant)
    integralPointScalingConstant) :=
  bound_chain_of (initial_annihilator_height_bound) wedge_height_bound_assembly2 unit_equation_reduction
      linear_forms_estimate successive_minima_product_bound reduced_basis_bound2 compound_matrix_identities
      determinant_min_product_bound ultrametric_determinant_bound complementary_wedge_normal large_gap_span_bound
      integral_vector_scaling_bound
    rigid_tail_forces_vanishing_subsum

theorem exists_zero_sum_bound : ZeroSumProximityBoundExists := fun n d t hn => ⟨_, explicit_zero_sum_bound n d t hn⟩

theorem explicit_kappa40_bound : UniformZeroSumRadicalBound (kappa40_2 (importedKappa39 importedKappa41
    secondMinkowskiConstant (reducedBasisConstant integralApproximationDegreeFactor)
    (wedgeRigidityConstant secondMinkowskiConstant) integralPointScalingConstant)) :=
  uniform_zero_sum_radical_bound_of_proximity (explicit_zero_sum_bound) zero_sum_frame_proximity_bound
      zero_sum_tail_height_bounds sum_coordinate_forms_discriminant_identity
    list_height_and_log_bounds

theorem exists_kappa40_bound : ZeroSumRadicalBoundExists := fun n d t hn => ⟨_, explicit_kappa40_bound n d t hn⟩

theorem explicit_general_position_bound : CubicBoundsWithThresholds (truncatedCountingBoundConstant
    (combinedRigidConstant) frameInequalityConstant) :=
  uniform_truncated_counting_bound (explicit_combined_rigid_bound) general_position_frame_inequality
      truncated_counting_sum_nonneg general_position_forms_nonzero list_height_and_log_bounds

theorem exists_general_position_bound : TruncatedCountingBoundExists := fun n q d t hn => ⟨_, explicit_general_position_bound n q d t hn⟩

end

theorem computable_importedBlockSize : Computable importedBlockSize :=
    AdmissibleBounds.computable_transfer_bound AdmissibleBounds.primrec_two_nat_pow
    AdmissibleBounds.computable_nat_arithmetic

theorem primeSelectionConstant_computable : Computable (blockPrimeSelectionBound importedConstantZero importedBlockSize) :=
  show Computable fun k => (importedConstantZero (importedBlockSize k) + 1) * (importedBlockSize k + 1) from
    computable_nat_mul (computable_nat_add (ArithmeticCore.Roth2.computable_imported_constant_zero.comp
        computable_importedBlockSize) (computable_nat_const 1)) (computable_nat_add computable_importedBlockSize
        (computable_nat_const 1))

theorem computable_choose_two2 : Computable fun p : ℕ × ℕ × ℕ => p.1.choose 2 :=
  (computable_nat_div (computable_nat_mul Computable.fst (computable_nat_sub2 Computable.fst (computable_nat_const 1)))
      (computable_nat_const 2)).of_eq
    fun p => (Nat.choose_two_right p.1).symm

theorem computable_secondMinkowskiConstant : Computable fun p : ℕ × ℕ × ℕ => secondMinkowskiConstant p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 6 * ((p.1 + 1) ^ 2 * (p.2.2 + 1) ^ 2 * (p.2.1 ^ p.1 + p.2.2 + 2)) from
    computable_nat_mul (computable_nat_const 6) (computable_nat_mul (computable_nat_mul (computable_nat_pow
        (computable_nat_add Computable.fst (computable_nat_const 1)) (computable_nat_const 2))
      (computable_nat_pow (computable_nat_add (Computable.snd.comp Computable.snd) (computable_nat_const 1)) (computable_nat_const 2)))
      (computable_nat_add (computable_nat_add (computable_nat_pow (Computable.fst.comp Computable.snd) Computable.fst)
          (Computable.snd.comp Computable.snd))
        (computable_nat_const 2)))

theorem computable_exponentialSizeConstant :
    Computable fun p : ℕ × ℕ × ℕ => reducedBasisConstant integralApproximationDegreeFactor p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 2 ^ p.1 * p.1 + p.1 ^ 2 + p.1 * (2 * p.2.2 * (p.2.2 + 1)) from
    computable_nat_add (computable_nat_add (computable_nat_mul (computable_nat_pow (computable_nat_const 2)
        Computable.fst) Computable.fst) (computable_nat_pow Computable.fst (computable_nat_const 2)))
      (computable_nat_mul Computable.fst (computable_nat_mul (computable_nat_mul (computable_nat_const 2)
          (Computable.snd.comp Computable.snd))
        (computable_nat_add (Computable.snd.comp Computable.snd) (computable_nat_const 1))))

theorem computable_composedSizeConstant : Computable fun p : ℕ × ℕ × ℕ => wedgeRigidityConstant secondMinkowskiConstant p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ =>
      p.1 * secondMinkowskiConstant p.1 p.2.1 p.2.2 + 16 * (p.2.1 ^ p.1 + 1) * 2 ^ p.1 * (p.1 + 1) ^ 3 from
    computable_nat_add (computable_nat_mul Computable.fst computable_secondMinkowskiConstant)
      (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 16) (computable_nat_add
          (computable_nat_pow (Computable.fst.comp Computable.snd) Computable.fst) (computable_nat_const 1)))
        (computable_nat_pow (computable_nat_const 2) Computable.fst)) (computable_nat_pow
            (computable_nat_add Computable.fst (computable_nat_const 1)) (computable_nat_const 3)))

theorem computable_generalPositionConstant : Computable fun p : ℕ × ℕ => frameInequalityConstant p.1 p.2 :=
  show Computable fun p : ℕ × ℕ => 2 * (p.1 + 1).factorial * p.2 ^ (p.1 + 2) from
    computable_nat_mul (computable_nat_mul (computable_nat_const 2) (computable_nat_factorial
        (computable_nat_add Computable.fst (computable_nat_const 1)))) (computable_nat_pow Computable.snd
        (computable_nat_add Computable.fst (computable_nat_const 2)))

theorem computable_linearConstant : Computable integralPointScalingConstant :=
  show Computable fun d : ℕ => 2 * d + 2 from computable_nat_add (computable_nat_mul (computable_nat_const 2)
      Computable.id) (computable_nat_const 2)

theorem computable_galoisClosureConstant : Computable galoisDiscriminantConstant :=
  show Computable fun d : ℕ => 2 * d.factorial ^ 2 + 2 * d.factorial * d ^ 2 * (d + 2) from
    computable_nat_add (computable_nat_mul (computable_nat_const 2) (computable_nat_pow
        (computable_nat_factorial Computable.id) (computable_nat_const 2)))
      (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 2)
          (computable_nat_factorial Computable.id)) (computable_nat_pow Computable.id (computable_nat_const 2)))
        (computable_nat_add Computable.id (computable_nat_const 2)))

theorem computable_third_proj : Computable fun p : ℕ × ℕ × ℕ => (fun _ _ d => d) p.1 p.2.1 p.2.2 :=
  Computable.snd.comp Computable.snd

section

theorem initialAnnihilatorConstant_computable :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => importedKappa41 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  composed_kappa_computable _ compositeKappa primeSelectionConstant_computable computable_kappa

theorem finitePlaceConstant_computable :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => finitePlaceAnnihilatorConstant p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  computable_nat_add (computable_comp_five (C := importedKappa41) initialAnnihilatorConstant_computable Computable.fst
      (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (computable_nat_add (computable_nat_mul (computable_nat_const 2) (Computable.fst.comp (Computable.snd.comp
          (Computable.snd.comp Computable.snd))))
        (computable_nat_const 1))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
    (computable_nat_mul (computable_nat_const 2) (computable_nat_add (Computable.fst.comp (Computable.snd.comp
        (Computable.snd.comp Computable.snd)))
      (computable_nat_const 1)))

theorem zeroSumConstant_computable :
    Computable fun p : ℕ × ℕ × ℕ => importedKappa39 importedKappa41 secondMinkowskiConstant
        (reducedBasisConstant integralApproximationDegreeFactor) (wedgeRigidityConstant secondMinkowskiConstant)
        integralPointScalingConstant p.1 p.2.1 p.2.2 :=
  computable_subspace_constant (Cₛ := fun _ _ _ => 0) initialAnnihilatorConstant_computable
      computable_secondMinkowskiConstant computable_exponentialSizeConstant computable_composedSizeConstant
      (Computable.const 0) computable_linearConstant Computable.fst
    (computable_nat_add Computable.fst (computable_nat_const 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)

theorem combinedRigidConstant_computable :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => combinedRigidConstant p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  Primrec.nat_max.to_comp.comp
    (computable_subspace_constant initialAnnihilatorConstant_computable computable_secondMinkowskiConstant
        computable_exponentialSizeConstant computable_composedSizeConstant computable_third_proj
        computable_linearConstant Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)))
    (rigid_exponent_constant_computable.comp Computable.fst)


theorem exists_computable_subspace_bound : SubspaceGapEffective :=
  computable_subspace_bound_of_minima finitePlaceConstant_computable computable_secondMinkowskiConstant
      computable_exponentialSizeConstant computable_composedSizeConstant computable_third_proj computable_linearConstant
      (finite_place_annihilator_bound) wedge_height_bound_reduction subspace_bound_from_minima
    linear_forms_estimate successive_minima_product_bound reduced_basis_bound2 compound_matrix_identities
        determinant_min_product_bound ultrametric_determinant_bound complementary_wedge_normal large_gap_span_bound
        rigid_subspace_height_bound_of_integral small_normal_to_proper_subspace integral_form_scaling_bound_finrank
        integral_vector_scaling_bound

theorem exists_computable_galois_bound : IntegerSubspaceGapEffective :=
  computable_rational_bound_of_descent finitePlaceConstant_computable computable_secondMinkowskiConstant
      computable_exponentialSizeConstant computable_composedSizeConstant computable_third_proj computable_linearConstant
      computable_galoisClosureConstant (finite_place_annihilator_bound) wedge_height_bound_reduction
      subspace_bound_from_minima
    linear_forms_estimate successive_minima_product_bound reduced_basis_bound2 compound_matrix_identities
        determinant_min_product_bound ultrametric_determinant_bound complementary_wedge_normal large_gap_span_bound
        rigid_subspace_height_bound_of_integral small_normal_to_proper_subspace integral_form_scaling_bound_finrank
        integral_vector_scaling_bound
    rational_subspace_bound_reduction galois_extension_discriminant_bound affine_height_embedding_invariant2
        affine_height_automorphism_invariant
    integer_relation_descent_bound2

theorem computable_exceptional_count_bound : SubspaceGapSplitEffective :=
  subspace_theorem_computable finitePlaceConstant_computable computable_secondMinkowskiConstant
      computable_exponentialSizeConstant computable_composedSizeConstant computable_third_proj computable_linearConstant
      (finite_place_annihilator_bound) wedge_height_bound_reduction exceptional_subspace_from_minima
    linear_forms_estimate successive_minima_product_bound reduced_basis_bound2 compound_matrix_identities
        determinant_min_product_bound ultrametric_determinant_bound complementary_wedge_normal large_gap_span_bound
        rigid_subspace_height_statement small_normal_to_proper_subspace integral_form_scaling_bound_finrank
        integral_vector_scaling_bound
    height_basic_facts

theorem computable_rigid_exponent_bound : ComputableSplitSubspaceBound :=
  computable_split_subspace_bound_of_inputs initialAnnihilatorConstant_computable computable_secondMinkowskiConstant
      computable_exponentialSizeConstant computable_composedSizeConstant computable_third_proj computable_linearConstant
      (initial_annihilator_height_bound) wedge_height_bound_assembly2
    uniform_split_subspace_bound linear_forms_estimate successive_minima_product_bound reduced_basis_bound2
        compound_matrix_identities determinant_min_product_bound ultrametric_determinant_bound complementary_wedge_normal
        large_gap_span_bound rigid_subspace_height_statement small_normal_to_proper_subspace
        integral_form_scaling_bound_finrank
    integral_vector_scaling_bound

theorem computable_combined_rigid_bound : ComputableSubspaceBound :=
  ⟨fun p => combinedRigidConstant p.1 p.2.1 p.2.2.1 p.2.2.2, combinedRigidConstant_computable, explicit_combined_rigid_bound⟩

theorem exists_computable_zero_sum_bound : ComputableZeroSumProximityBound :=
  ⟨fun p => importedKappa39 importedKappa41 secondMinkowskiConstant (reducedBasisConstant integralApproximationDegreeFactor)
      (wedgeRigidityConstant secondMinkowskiConstant) integralPointScalingConstant p.1 p.2.1 p.2.2,
      zeroSumConstant_computable, explicit_zero_sum_bound⟩

theorem exists_computable_kappa40_bound : ComputableZeroSumRadicalBound :=
  ⟨fun p => kappa40_2 (importedKappa39 importedKappa41 secondMinkowskiConstant (reducedBasisConstant
      integralApproximationDegreeFactor) (wedgeRigidityConstant secondMinkowskiConstant) integralPointScalingConstant)
      p.1 p.2.1 p.2.2,
    computable_nat_add (computable_comp_three (C := importedKappa39 importedKappa41 secondMinkowskiConstant
        (reducedBasisConstant integralApproximationDegreeFactor) (wedgeRigidityConstant secondMinkowskiConstant)
        integralPointScalingConstant) (zeroSumConstant_computable) Computable.fst
        (Computable.fst.comp Computable.snd)
        (computable_nat_mul (computable_nat_add (Computable.snd.comp Computable.snd) (computable_nat_const 1))
            (computable_nat_add computable_choose_two2 (computable_nat_const 1))))
      (computable_nat_mul (computable_nat_mul (computable_nat_const 2) Computable.fst) Computable.fst),
    explicit_kappa40_bound⟩

set_option maxHeartbeats 2000000 in
theorem computable_truncated_counting_bound {C_c : ℕ → ℕ → ℕ} (hP : GeneralPositionFrameInequality C_c) (hc :
    Computable fun p : ℕ × ℕ => C_c p.1 p.2) :
    ComputableTruncatedCountingBound := by
  have hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => combinedRigidConstant p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1) :=
    computable_comp_four (C := combinedRigidConstant) combinedRigidConstant_computable Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (computable_nat_add (computable_nat_mul (computable_nat_const 2) (Computable.snd.comp
          (Computable.snd.comp Computable.snd))) (computable_nat_const 1))
  have hB : Computable fun p : ℕ × ℕ × ℕ × ℕ => 2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1 :=
    computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_const 2) (computable_nat_add
        (Computable.snd.comp (Computable.snd.comp Computable.snd)) (computable_nat_const 1)))
      (hc.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))) (computable_nat_const 1)
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      max (combinedRigidConstant p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1)) (2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1) :=
    Primrec.nat_max.to_comp.comp hA hB
  have hM' : Computable fun p : ℕ × ℕ × ℕ × ℕ => truncatedCountingBoundConstant combinedRigidConstant C_c p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    hM.of_eq fun p => by unfold truncatedCountingBoundConstant; rfl
  exact ⟨_, hM', uniform_truncated_counting_bound explicit_combined_rigid_bound hP truncated_counting_sum_nonneg
      general_position_forms_nonzero list_height_and_log_bounds⟩

theorem computable_general_position_bound : ComputableTruncatedCountingBound :=
    computable_truncated_counting_bound general_position_frame_inequality computable_generalPositionConstant

end

end ArithmeticCore.Roth2.Subspace2
