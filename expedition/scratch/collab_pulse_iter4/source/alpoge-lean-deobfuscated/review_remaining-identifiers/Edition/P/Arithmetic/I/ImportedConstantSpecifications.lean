/- Reading edition
Substitutes explicit constants into the integer and number-field inequalities for
Hall, Szpiro, heights and periods. The number-field abc variant also yields bounds
for unit equations, generalized Fermat, Thue–Mahler and related equations.
-/

import P.Arithmetic.E.ExplicitTowerConstantsPrimitiveRecursive
import P.Consequences.D.DirectCorollaryAssembly
import P.AdditionalResults.C.ComputableBoundsFromReciprocalInputs

namespace ArithmeticCore.Effective.ImportedConstantSpecs

open ArithmeticResults

theorem imported_bound_spec : HallConjecture (hallConstant ImportedConstants.importedIntegerConstant) :=
  corollary_of_initial_input _ ImportedConstants.natural_inequality_holds

theorem imported_bound_companion : PrimitiveCubeSquareAbc (szpiroConstant ImportedConstants.importedIntegerConstant) :=
  corollary_of_independent_input _ ImportedConstants.natural_inequality_holds

theorem imported_bound_main : CurveSizeRadicalBound (sizeConstant2 ImportedConstants.importedIntegerConstant) :=
  corollary_of_shared_input _ ImportedConstants.natural_inequality_holds

theorem discriminantSzpiro_bound : DiscriminantSzpiroBound (sizeConstant2 ImportedConstants.importedIntegerConstant) :=
  joint_corollary_of_shared_inputs _ ImportedConstants.natural_inequality_holds

theorem imported_bound_aux : BoundedCoefficientsByRadical (coefficientBound ImportedConstants.importedIntegerConstant) :=
  companion_corollary_of_shared_inputs _ ImportedConstants.natural_inequality_holds

theorem imported_bound_extra : FaltingsHeightBound (faltingsConstant ImportedConstants.importedIntegerConstant) :=
  corollary_of_auxiliary_input _ ImportedConstants.natural_inequality_holds

theorem imported_bound_variant : PeriodLowerBound (periodConstant ImportedConstants.importedIntegerConstant) :=
  corollary_of_separate_input _ ImportedConstants.natural_inequality_holds

theorem imported_bound_closing : DivisorCountBound (divisorCountConstant ImportedConstants.importedIntegerConstant) :=
  corollary_of_augmented_shared_input _ ImportedConstants.natural_inequality_holds

theorem field_szpiro_and_j_height_bounds :
    FieldSzpiroBound (jHeightConstant ImportedConstants.abcVariantConstant) ∧ FieldJHeightBound (jHeightConstant ImportedConstants.abcVariantConstant) :=
  corollary_of_reused_input _ ImportedConstants.abc_variant_holds

theorem field_naive_and_faltings_height_bounds :
    FieldNaiveHeightBound (jHeightConstant ImportedConstants.abcVariantConstant) ∧ FieldFaltingsHeightBound (faltingsFieldConstant ImportedConstants.abcVariantConstant) :=
  corollary_of_specialized_input _ ImportedConstants.abc_variant_holds

theorem good_reduction_j_height_bound : GoodReductionJHeightBound (goodReductionConstant ImportedConstants.abcVariantConstant) :=
  joint_corollary_of_reused_input _ ImportedConstants.abc_variant_holds

theorem importedFieldBounds :
    ImportedSzpiroFieldSharpWith (szpiroFieldSharpConst2 ImportedConstants.importedSharpConstant) ∧
      importedJInvariantHeightFieldSharpWith (szpiroFieldSharpConst2 ImportedConstants.importedSharpConstant) :=
  corollary_of_standalone_input _ ImportedConstants.sharp_inequality_holds

theorem generalised_and_secondary_sharp :
    importedGeneralisedSzpiroFieldSharpWith (szpiroFieldSharpConst2 ImportedConstants.importedSharpConstant) ∧
      FieldFaltingsHeightDiscrTermBound (faltingsFieldDiscrConstant ImportedConstants.importedSharpConstant) :=
  corollary_of_supporting_input _ ImportedConstants.sharp_inequality_holds

theorem unit_equation_family_spec :
    ReciprocalBoundConsequences.unitEquationFamily (ReciprocalBoundConsequences.unitBound ImportedConstants.abcVariantConstant) :=
  ReciprocalBoundConsequences.unit_bound_valid ImportedConstants.abc_variant_holds

theorem two_root_superelliptic_family_spec :
    ReciprocalBoundConsequences.twoRootSuperellipticFamily (ReciprocalBoundConsequences.quarterBound ImportedConstants.abcVariantConstant) :=
  ReciprocalBoundConsequences.quarter_bound_valid ImportedConstants.abc_variant_holds

theorem generalized_fermat_family_spec :
    ReciprocalBoundConsequences.generalizedFermatFamily (ReciprocalBoundConsequences.fiftiethBound ImportedConstants.abcVariantConstant) :=
  ReciprocalBoundConsequences.fiftieth_bound_valid ImportedConstants.abc_variant_holds

theorem hyperelliptic_family_spec :
    ReciprocalBoundConsequences.hyperellipticFamily (ReciprocalBoundConsequences.iteratedUnitBound ImportedConstants.abcVariantConstant) :=
  ReciprocalBoundConsequences.iterated_unit_bound_valid ImportedConstants.abc_variant_holds

theorem superelliptic_family_spec :
    ReciprocalBoundConsequences.superellipticFamily (ReciprocalBoundConsequences.derivedQuarterBound ImportedConstants.abcVariantConstant) :=
  ReciprocalBoundConsequences.derived_quarter_bound_valid ImportedConstants.abc_variant_holds

theorem elliptic_integral_point_spec :
    ReciprocalBoundConsequences.ellipticIntegralPointConst (ReciprocalBoundConsequences.specializedUnitBound ImportedConstants.abcVariantConstant) :=
  ReciprocalBoundConsequences.specialized_unit_bound_valid ImportedConstants.abc_variant_holds

theorem thue_mahler_family_spec :
    ReciprocalBoundConsequences.thueMahlerFamily (ReciprocalBoundConsequences.thueMahlerConst ImportedConstants.abcVariantConstant) :=
  ReciprocalBoundConsequences.thueMahler_family_of_heightConductor ImportedConstants.abc_variant_holds

theorem thue_int_family_spec :
    ReciprocalBoundConsequences.thueIntFamily (ReciprocalBoundConsequences.primarySequenceBound ImportedConstants.abcVariantConstant) :=
  ReciprocalBoundConsequences.primary_sequence_bound_valid ImportedConstants.abc_variant_holds

theorem thue_mahler_int_family_spec :
    ReciprocalBoundConsequences.thueMahlerIntFamily (ReciprocalBoundConsequences.companionSequenceBound ImportedConstants.abcVariantConstant) :=
  ReciprocalBoundConsequences.companion_sequence_bound_valid ImportedConstants.abc_variant_holds

theorem perfect_power_family_spec :
    ReciprocalBoundConsequences.perfectPowerFamily (ReciprocalBoundConsequences.powerExponentBound ImportedConstants.abcVariantConstant) :=
  ReciprocalBoundConsequences.power_exponent_bound_valid ImportedConstants.abc_variant_holds

end ArithmeticCore.Effective.ImportedConstantSpecs
