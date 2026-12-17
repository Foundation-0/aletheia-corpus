/- Reading edition
Assembles the proof components to obtain a side bound and a relative fixed-degree abc
inequality, then derives the sharp fixed-degree inequality.
-/

import P.Arithmetic.F.FixedDegreeMainAssemblyPart2
import P.Arithmetic.L.LocalizedUniversalQuotientFamily
import P.Arithmetic.W.WittDenominatorForwardChainReduction
import P.Arithmetic.A.AckermannGrowthExponentTransferPart2
import P.Arithmetic.P.ProjectiveLevelGrowthAssembly
import P.Arithmetic.F.FilteredQuotientBoundAssembly
import P.Arithmetic.E.EffectiveStageChainLogBound
import P.Arithmetic.W.WittChartPolynomialDegreeEstimates
import P.Arithmetic.W.WittFiltrationCriterionProof
import P.Arithmetic.W.WittLinearChangeOfVariablesPart2
import P.Arithmetic.F.FilteredPolynomialFormalInverse
import P.Arithmetic.P.PolynomialMultiplicityGridVanishing
import P.Arithmetic.H.HighDegreeCoefficientAssembly
import P.Arithmetic.T.TangentSubstitutionAssembly
import P.Arithmetic.W.WeightedSpanReductionAssembly
import P.Arithmetic.T.TriangularPivotFiltrationAssembly
import P.Arithmetic.P.PowerFiltrationEliminationBound
import P.Arithmetic.U.UniformStageChainFiltration
import P.Arithmetic.S.StageParametrizationFromPolynomialBounds
import P.Arithmetic.L.LocalExponentSelection
import P.Arithmetic.I.IntegralScalingBasisReduction
import P.Arithmetic.P.PivotedEliminationAndMinorBounds
import P.Arithmetic.S.StageChainConstructionAssemblyPart2
import P.Arithmetic.S.SmallParameterWittSpanEstimates
import P.Arithmetic.F.FixedDegreeHeightIterationStep
import P.Arithmetic.T.TowerHeightBoundAssembly

namespace ArithmeticCore.FixedDegree2

theorem fixed_degree_abc_ingredients : FixedDegreeAbcSteps where
  generic2 := localized_universal_holds
  algebra := forward_chain_vanishing_reduction
  wide := general_bound_polynomial_exponent
  scaledLevelSum := forward_chain_obstruction_reduction
  input := filtered_quotient_bound_holds
  chain := effective_assembly_bound
  modelData4 := auxiliary_polynomials_reduction
  witt_filtration_criterion := witt_filtration_criterion
  linear := linear_component
  inverse := formal_inverse_bound
  exists_bounded_coeffs_det_ne_zero := shifted_vanishing_theorem
  Lemmas2 := cone_auxiliary_bound
  normal := tangent_substitution_assembly
  chart2 := split_component
  triangular := combined_bound
  false_of_approximation_and_cells := one_var_elimination_bound
  diagonalIteratedJump := uniform_component
  plain := assembled_main_bound
  kinds := local_exponent_selection
  localSystem := fixed_degree_main_theorem
  decomposition := gaussian_elimination_bound
  exists_routing := combine_component
  small := small_parameter_estimate
  step := height_estimate_of_lifting_data
  sectionFamily_exists := tower_height_bound3

theorem side_bound : SmallTangentRelationExists := side_bound_of_proofs fixed_degree_abc_ingredients

theorem fixedDegreeProof : sourceAbcRelativeFixedDegree := relative_fixed_degree_abc_of_proofs fixed_degree_abc_ingredients

theorem importedSharpFixedDegreeProof : SharpInequalityFixedDegree2 := absolute_degree_abc_of_relative_degree_abc fixedDegreeProof

end ArithmeticCore.FixedDegree2
