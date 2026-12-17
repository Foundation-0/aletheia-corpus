/- Reading edition
Instantiates the reduction statements with concrete inputs to obtain atlases, Weil
functions, canonical divisors, height comparisons and bigness, and derives uniform abc for
number fields from the main inequality.
-/

import P.Arithmetic.M.MainConsequencesOfAtlasBoundsPart2
import P.Arithmetic.A.AffineValuationCenter
import P.Arithmetic.V.ValuativeCenterUniqueness
import P.Arithmetic.A.AtlasWeilFunctionCriterion
import P.Arithmetic.W.WeilFunctionExistenceReduction
import P.Arithmetic.D.DivisorsOfRationalTopForms
import P.Arithmetic.R.RegularDivisorHeightBounds
import P.Arithmetic.A.AmpleHeightComparison
import P.Arithmetic.B.BigDivisorSectionSpaceEstimates
import P.Arithmetic.C.CompletedCotangentIndependence
import P.Arithmetic.C.CompletedLocalParameterCriterion
import P.Arithmetic.N.NormalCrossingDivisorConstruction
import P.Arithmetic.H.HyperplaneBignessFromCoordinates
import P.Arithmetic.P.PointEvaluationUpToScalar
import P.Arithmetic.C.CanonicalSectionLocalRegularity
import P.Arithmetic.W.WeilBoundAwayFromNormalCrossings
import P.Arithmetic.U.UniformAbcReduction
import P.Vojta.A.ArithmeticDataAndUniformAbcPart2

namespace ArithmeticCore.Complete2
open ArithmeticCore.V.SchemeSetting2 Variety2

theorem finite_atlas_existence : FiniteAtlasExistence :=
  basicSubs.atlas counting_prerequisites.primal basicSubs.embedCoordVars basicSubs.first3 (basicSubs.transcendenceBasis basicSubs.first3)

theorem dual_bound_exists : DualBasisAndAlgebraicRelations := basicSubs.dualBasis basicSubs.rank counting_prerequisites.basis counting_prerequisites.dual

theorem adjoin_bounded_values : AdjoinBoundedValues := basicSubs.adjoin_bounded_values basicSubs.slot_optional_label_card_le

theorem local_weil_equation_bound : LocalWeilEquationBound := basicSubs.local_weil_equation_bound basicSubs.slot_optional_label_card_le adjoin_bounded_values basicSubs.modelData2

theorem weil_function_of_atlas : WeilFunctionFromLocalEquations := atlas_weil_function_criterion basicSubs.slot_optional_label_card_le adjoin_bounded_values affine_valuation_center valuative_center_unique

theorem weil_function_exists : WeilFunctionsExist := weil_function_exists_reduction finite_atlas_existence weil_function_of_atlas

theorem canonical_divisor_exists : CanonicalDivisorExistence :=
  top_form_divisor_existence basicSubs.embedCoordVars basicSubs.first3 (basicSubs.transcendenceBasis basicSubs.first3) basicSubs.rank counting_prerequisites.wedge

theorem fourfoldJump : RationalFunctionHeightBound :=
  regular_divisor_height_bound basicSubs.slot_optional_label_card_le finite_atlas_existence dual_bound_exists adjoin_bounded_values local_weil_equation_bound basicSubs.placeExtension _ explicit_inequalities_hold.2.2.2

theorem ample_height_comparison_holds : AmpleHeightComparison := ample_height_comparison basicSubs.slot_optional_label_card_le finite_atlas_existence dual_bound_exists
  adjoin_bounded_values local_weil_equation_bound basicSubs.placeExtension _ explicit_inequalities_hold.2.2.2

theorem isBig_iff_isBigBy {k : Type} [Field k] [NumberField k] {V : Variety2 k} (A : V.Divisor2) :
    A.IsBig2 ↔ ∃ m σ, A.IsBigBy2 m σ :=
  have dim := basicSubs.linearSystem basicSubs.linearSystemData basicSubs.linearSystemSpec
  ⟨basicSubs.atlasData dim finite_atlas_existence dual_bound_exists basicSubs.centre k V A,
    fun ⟨m, σ, h⟩ => derive_big_divisor_section_estimates dim finite_atlas_existence dual_bound_exists basicSubs.centre k V A m σ h⟩

theorem hyperplane_divisor_isBig : HyperplaneDivisorIsBig :=
  hyperplane_big_reduction basicSubs.first3 finite_atlas_existence dual_bound_exists fun _ _ _ _ A m σ h => (isBig_iff_isBigBy A).2 ⟨m, σ, h⟩

theorem normal_crossing_divisor_exists_holds : NormalCrossingDivisorExists := normal_crossing_divisor_exists derive_completed_parameter_criterion

theorem main_inequality_implies_target : boundedDegreeLocalHeightBound → SchemeTopFormHeightBound :=
  uniform_abc_reduction basicSubs.slot_optional_label_card_le weil_function_exists (basicSubs.placeData3 basicSubs.slot_optional_label_card_le) canonical_divisor_exists fourfoldJump
    ample_height_comparison_holds basicSubs.placeExtension basicSubs.rank normal_crossing_divisor_exists_holds hyperplane_divisor_isBig point_evaluation_up_to_scalar
    canonical_section_regularity (weil_bound_away_from_support_reduction basicSubs.slot_optional_label_card_le nonvanishing_form_off_support weil_function_exists hyperplane_divisor_isBig
      fourfoldJump ample_height_comparison_holds basicSubs.placeExtension)

theorem uniform_abc_of_main_inequality (h : boundedDegreeLocalHeightBound) : StatementData.UniformNumberFieldAbc :=
  uniform_abc_of_scheme_height (main_inequality_implies_target h)

theorem uniform_abc_of_sharp_atlas (G : ℕ → ℕ) (h : SharpAtlasInequality G) : StatementData.UniformNumberFieldAbc :=
  uniform_abc_of_main_inequality ((basicSubs.residueData3 basicSubs.slot_optional_label_card_le finite_atlas_existence (fun _ _ _ _ A => (isBig_iff_isBigBy A).1) dual_bound_exists
    basicSubs.rank counting_prerequisites.evaluation adjoin_bounded_values local_weil_equation_bound basicSubs.placeExtension _ explicit_inequalities_hold.2.2.2 G).1 h)

theorem exists_canonical_ncd_ample_weil : ∃ (K D A : (toVariety3 projectiveLineModel).Divisor2)
    (lK2 onePlusLogAbsDiscriminant hLocPair8 : (toVariety3 projectiveLineModel).LocalHeight2), K.IsCanonical2 ∧ D.IsNormalCrossings2 ∧ A.IsBig2 ∧
      D.support2 = (boundaryIdeal.support : Set projectiveLine) ∧ K.IsWeilFunction2 lK2 ∧ D.IsWeilFunction2 onePlusLogAbsDiscriminant ∧
        A.IsWeilFunction2 hLocPair8 := by
  obtain ⟨K, hK⟩ := (canonical_divisor_exists ℚ (toVariety3 projectiveLineModel)).2
  obtain ⟨D, -, hD, supp⟩ := normal_crossing_divisor_exists_holds ℚ (toVariety3 projectiveLineModel) _ projective_line_example_data.1
  obtain ⟨A, -, hA⟩ := hyperplane_divisor_isBig ℚ projectiveLineModel
  obtain ⟨lK2, wK⟩ := weil_function_exists ℚ _ K
  obtain ⟨onePlusLogAbsDiscriminant, hWeilD⟩ := weil_function_exists ℚ _ D
  obtain ⟨hLocPair8, hWeilA⟩ := weil_function_exists ℚ _ A
  exact ⟨K, D, A, lK2, onePlusLogAbsDiscriminant, hLocPair8, hK, hD, hA, supp, wK, hWeilD, hWeilA⟩

end ArithmeticCore.Complete2
