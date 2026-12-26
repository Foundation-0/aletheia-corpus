/- Reading edition
Separates the octic results from the four-term height bound. For exponents at least seven
other than eight, the latter follows directly by applying the reduction allowing a zero
coordinate to the estimate for four nonzero terms.
-/

import P.Arithmetic.B.BranchConfigurationInputs
import P.Arithmetic.O.OcticVanishingLocusParametrised
import P.Arithmetic.E.EllipticCurveBirationalWitness
import P.Arithmetic.P.PlaneOcticIrreducibility
import P.Arithmetic.Q.QuarticFormPermutationSymmetry
import P.Arithmetic.Q.QuarticRelationRootAdjustment
import P.Arithmetic.A.AlgebraicClosureTransfer
import P.Arithmetic.P.PivotFromDichotomy
import P.Arithmetic.E.EllipticCurveSolutionCorrespondence
import P.Arithmetic.E.EighthPowerHeightReduction
import P.Arithmetic.A.AckermannHeightBoundThreeTerms
import P.Arithmetic.H.HyperellipticFunctionFieldExists
import P.Arithmetic.V.ValuationBranchBound
import P.Arithmetic.G.GenusAtMostOneTransfer
import P.Arithmetic.R.RegularLogDifferentialOnCurve
import P.Arithmetic.T.TranscendentalRatioCriteria
import P.Arithmetic.Q.QuadricNormalizationByRoots
import P.Arithmetic.L.LineCaseTranscendence
import P.Arithmetic.Q.QuadricConeParametrization
import P.Arithmetic.S.SpecialFamilyParametrisation
import P.Arithmetic.S.SpecialFamilyCountsAndDisjointness
import P.Arithmetic.P.PowerSumConeClassification

namespace ArithmeticCore.PlaneOctic2

theorem core_birational_derived : PlaneOcticParametrization ∧ SubfieldDescentOffFiniteLocus ∧ OcticIrreducibleAndPermutesDistinct :=
  ⟨core_property_holds, birational_witness, plane_octic_irreducible core_property_holds hyperelliptic_function_field_exists⟩

theorem pivot_condition_holds : FullTupleHeightBound := pivot_of_dichotomy pairing_radical_bound permuted_octic_of_eighth_power_witness

theorem tuple_infinite_iff_affine_cubic_infinite : FullTupleInfinitudeEquivalence := curve_correspondence pivot_condition_holds (algebraic_closure_transfer core_property_holds birational_witness)

theorem eighth_power_projective_finiteness : EighthPowerSumFiniteness := dyadic_reduction_holds pivot_condition_holds (algebraic_closure_transfer core_property_holds birational_witness)

theorem offLinesProof : sourceOffLines := off_lines_bound_of_four_nonzero_terms four_nonzero_terms_height_bound

theorem assembled_and_closing_hold : LowGenusFermatClassification ∧ CountingAndHeightBounds :=
  ⟨cone_classification (genus_le_one_case low quadratic_model_genus_formula hyperelliptic_function_field_exists (branch_valuation_bound FourPointHypotheses.function_field_main_theorem permuted_octic_of_eighth_power_witness))
    (transcendental_case_input core_property_holds birational_witness (twisted_differential_regular transcendental_parameter_input)) (fermat_factor_relation core_property_holds)
    quadric_normalization line_case_transcendental quadric_cone_closed (special_family_parametrised quadratic_model_genus_formula hyperelliptic_function_field_exists), closing_condition_holds⟩

end ArithmeticCore.PlaneOctic2
