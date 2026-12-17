/- Reading edition
Combines basis data and injective form evaluation with a birational bound to derive
logarithmic height results and constructs a positive-dimensional general type transfer
site.
-/

import P.Arithmetic.A.AckermannProjectiveHeightBounds
import P.Arithmetic.I.IndependentMonomialsOfSections
import P.Arithmetic.P.PluricanonicalRatiosOverConstants
import P.Arithmetic.V.ValuationCentresAndGeneralType
import P.Arithmetic.N.NoEntireCurveMonotonicity
import P.Arithmetic.H.HyperbolicHeightBoundAssembly
import P.Arithmetic.B.BoundedGeneralTypeSiteExistence
import P.Vojta.B.BombieriLangReductionAssembly
import P.Vojta.S.SmoothAlgebraCoversOfValuationRings
import P.Vojta.R.RegularDomainsAreIntegrallyClosed
import P.Vojta.N.NormalDomainHeightOneMembership
import P.Vojta.H.HeightOneLocalizationsAreDivisorial
import P.Vojta.L.LocalPluriFormGenerator
import P.Vojta.P.PluriFormSpanningRegularity
import P.Vojta.D.DivisorialRegularityReductionProof
import P.Vojta.H.HyperellipticGeneralTypeModel
import P.Vojta.M.ModelRegularityImpliesValuativeRegularity
import P.Hyperbolicity.V.ValuativeFormsFromHyperbolicityPart2
import P.Arithmetic.C.ConeVarietyHyperbolicGeneralCase
import P.Arithmetic.G.GeneralCaseTransferAcrossEquivalences
import P.Arithmetic.D.DerivationBasisFromTranscendence
import P.Vojta.S.SignedPolynomialEncodingCorrectness

namespace ArithmeticCore.ProjectiveHeights2

open V.SchemeSetting2 SearchHeights2

theorem recursive_step_holds : recursiveStep := logarithmic_sections_ack_bound monomial_section_criterion_holds (le_refl 16)

theorem general_case_transfer_holds : GeneralCaseTransfer :=
  general_case_transfer_proof trdeg_over_rational rational_derivation_basis pluriform_evaluation_of_basis

theorem general_type_implies_search_condition : generalTypeImpliesSearchCondition := general_type_search_reduction_holds valuation_cover_by_algebras
  (divisorial_regularity_of_height_one regular_implies_normal height_one_reduction height_one_divisorial
    local_form_generator forms_regular_univ divisorial_regularity_reduction) general_case_transfer_holds

theorem cases_of_input_bound (h : Birational2 fun n => ack 9 (n + 1)) :
    (ImportedGeneralCase ∧ ImportedProjectiveSpecialAck ∧ Hyperbolic2 ∧ ProjectedTupleHeightBoundAck) ∧ finiteFamilyBounds fun g => ack 21 (g + 5) := by
  obtain ⟨field, point, image⟩ := projective_height_ack_bounds monomial_section_criterion_holds (by norm_num : 9 ≤ 16) le_rfl
    (ordered_levels_from_controlled_ratios _ (fun _ => ack_pos _ _) h)
  exact ⟨⟨fun g M X hM hX gen => field g M X hM hX fun _ => general_type_implies_search_condition M X gen,
    fun g M hM F _ _ y hy => (point g M hM F y hy).imp_right fun ⟨X, a, b, c, d, e⟩ =>
      ⟨X, a, b, c, d, fun gen => e (general_type_implies_search_condition M X gen)⟩,
    logarithmic_hyperbolic_reduction general_case_transfer_holds (hyperbolic_general_case_proof Hyperbolic2.left_conclusion general_case_transfer_holds)
      (height_gap_of_inputs Hyperbolic2.valuative_forms_of_constant_curves general_case_transfer_holds) _ point,
    image (dual_derivation_basis_reduction signed_polynomial_correctness rational_derivation_basis) general_type_implies_search_condition⟩, point⟩

theorem final_consequence : ∃ (M g : ℕ) (X : HeightTransfer2.ImportedHeightTransferSite M), 0 < X.n ∧ M ≤ g ∧ X.Size2 g ∧ IsGeneralType2 ℚ X.K X.n :=
  exists_bounded_general_type_site (dual_derivation_basis_reduction signed_polynomial_correctness rational_derivation_basis) exists_general_type_model_dim_one
    general_type_of_model_forms

end ArithmeticCore.ProjectiveHeights2
