/- Reading edition
Specializes the subspace estimates and supplies a bound for the log absolute discriminant
in terms of the height of a generating tuple. Its coefficient 2d³ depends only on field
degree d.
-/

import P.Roth.C.ComputableSubspaceTheoremAssembly
import P.Roth.S.SubspaceTheoremCorollaries
import P.Roth.E.ExponentialSumReductionAssembly
import P.Roth.U.UnitEquationHeightBounds
import P.Roth.O.OneVariableInverseHeight
import P.Roth.P.PrimitiveTupleFinitePlaces
import P.Roth.P.PrimitiveTwoTermRelation
import P.Roth.D.DiscriminantBoundFromFieldGenerators

namespace ArithmeticCore.Roth2.Subspace2

noncomputable abbrev specializedSubspaceData := assembledRationalSubspaceConstant finitePlaceAnnihilatorConstant
    secondMinkowskiConstant (reducedBasisConstant integralApproximationDegreeFactor)
    (wedgeRigidityConstant secondMinkowskiConstant)
  (fun _ _ d => d) integralPointScalingConstant galoisDiscriminantConstant

noncomputable abbrev specializedKappa39 := importedKappa39 importedKappa41 secondMinkowskiConstant
    (reducedBasisConstant integralApproximationDegreeFactor)
  (wedgeRigidityConstant secondMinkowskiConstant) integralPointScalingConstant

theorem subspace_data_bound : UniformCountingBounds (linearFormRecursiveBound specializedSubspaceData) :=
    recursive_bound_of_quantitative explicit_galois_subspace_bound
theorem subspace_data_bound_exists : UniformCountingBoundExistence := exists_recursive_bound explicit_galois_subspace_bound
theorem subspace_data_bound_computable : ComputableUniformCountingBounds := computable_recursive_bound exists_computable_galois_bound

theorem subspace_aux_bound : SimultaneousProductBounds (simultaneousApproximationConstant specializedSubspaceData) :=
    rounding_bound_of_quantitative explicit_galois_subspace_bound
theorem subspace_aux_bound_exists : SimultaneousProductBoundExistence := exists_rounding_bound explicit_galois_subspace_bound
theorem subspace_aux_bound_computable : ComputableSimultaneousProductBounds := computable_rounding_bound exists_computable_galois_bound

theorem derived_subspace_bound : RootApproximationBounds (rootApproximationConstant (linearFormRecursiveBound
    specializedSubspaceData)) := polynomial_bound_of_quantitative explicit_galois_subspace_bound
theorem derived_subspace_bound_exists : RootApproximationBoundExistence := exists_polynomial_bound explicit_galois_subspace_bound
theorem derived_subspace_bound_computable : ComputableRootApproximationBounds :=
    computable_polynomial_bound exists_computable_galois_bound

theorem first_corollary_explicit : UnitEquationHeightBounds (unitEquationBoundConstant (kappa40_2 specializedKappa39)) :=
  unit_equation_bound_of_subspace explicit_zero_sum_bound unit_equation_height_radical_reduction form_height_le_of_mul_eq_one
theorem first_corollary_exists : UnitEquationBoundExistence :=
  exists_unit_equation_bound explicit_zero_sum_bound unit_equation_height_radical_reduction form_height_le_of_mul_eq_one
theorem first_corollary_computable : ComputableUnitEquationHeightBounds :=
  computable_unit_equation_bound exists_computable_zero_sum_bound unit_equation_height_radical_reduction form_height_le_of_mul_eq_one

theorem dependent_int_bound_explicit : ZeroSumRadicalBounds (integerRadicalBoundConstant (kappa40_2 specializedKappa39)) :=
  abc_bound_of_subspace explicit_zero_sum_bound primitive_integer_height_radical_bounds
    primitive_pair_input
theorem dependent_int_bound_exists : ZeroSumRadicalBoundExistence :=
  exists_abc_bound explicit_zero_sum_bound primitive_integer_height_radical_bounds
    primitive_pair_input
theorem dependent_int_bound_computable : ComputableZeroSumRadicalBounds :=
  computable_abc_bound2 exists_computable_zero_sum_bound primitive_integer_height_radical_bounds
    primitive_pair_input

theorem radical_estimate_explicit (n t : ℕ) (hn : 2 ≤ n) :
    ArithmeticResults.NTermAbcBound (n + 1) ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) (Real.exp (kappa40_2 specializedKappa39 n 1 t)) :=
  nterm_abc_of_subspace explicit_zero_sum_bound primitive_integer_height_radical_bounds
    primitive_pair_input n t hn

theorem specialized_rec_bound_valid : ExponentialPolynomialZeroBounds (exponentialZeroBoundConstant
    (kappa40_2 specializedKappa39) heightGapDenominator) :=
  recurrence_bound_of_subspace explicit_zero_sum_bound
theorem rec_bound_exists : ExponentialZeroBoundExistence := exists_recurrence_bound explicit_zero_sum_bound
theorem rec_bound_computable : ComputableExponentialZeroBounds := computable_recurrence_bound exists_computable_zero_sum_bound

theorem aux_rec_bound_explicit : WeightedZeroSumHeightBounds (dimensionShiftedConstant (kappa40_2 specializedKappa39)) :=
  weighted_zero_sum_height_bound_of_subspace explicit_zero_sum_bound
theorem aux_rec_bound_exists : WeightedZeroSumBoundExistence := exists_weighted_zero_sum_bound explicit_zero_sum_bound
theorem aux_rec_bound_computable : ComputableWeightedZeroSumBounds := computable_weighted_zero_sum_bound exists_computable_zero_sum_bound

theorem cube_bound_valid : GeneratorDiscriminantBounds cubicDegreeBound := generator_discr_bound_cube
theorem cube_bound_exists : GeneratorDiscriminantBoundExistence := fun n d => ⟨_, generator_discr_bound_cube n d⟩
theorem cube_bound_computable_exists : ComputableGeneratorDiscriminantBounds :=
  ⟨fun p => cubicDegreeBound p.1 p.2,
    (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd)
        Computable.snd)).of_eq fun p => by simp only [cubicDegreeBound]; ring,
    generator_discr_bound_cube⟩

theorem first_corollary_consequence : ExponentialZerosFiniteCosetUnion := reduction_of_common_unit_support first_corollary_exists

theorem first_corollary_explicit_consequence : ZeroSumPartitionRatioHeightBound (unitEquationBoundConstant
    (kappa40_2 specializedKappa39)) :=
  binary_exponential_sum_reduction _ first_corollary_explicit

theorem derived_dependent_int_bound : PrimePowerSystemSolutionBound (mixedSystemSolutionBound (integerRadicalBoundConstant
    (kappa40_2 specializedKappa39))) :=
  unary_bound_reduction _ dependent_int_bound_explicit

theorem dependent_int_computable_consequence : ComputablePrimePowerSolvability :=
    extended_unary_bound_reduction dependent_int_bound_computable

theorem first_corollary_secondary_consequence : MatrixProductZerosFiniteCosetUnion :=
    reduction_of_exponential_sum_closure first_corollary_exists

end ArithmeticCore.Roth2.Subspace2
