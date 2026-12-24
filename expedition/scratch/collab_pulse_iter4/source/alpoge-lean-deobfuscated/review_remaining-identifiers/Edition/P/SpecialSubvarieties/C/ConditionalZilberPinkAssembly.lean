/- Reading edition
Combines the imported component results to derive the theta-zero comparison, the
quantitative statement, and the arithmetic datum existence, yielding the full mixed
Zilber–Pink conjunction.
-/

import P.SpecialSubvarieties.F.FrameReductionAssembly
import P.SpecialSubvarieties.S.SymplecticActionOnSiegelSpace
import P.SpecialSubvarieties.C.ConjugateCongruenceIntegrality
import P.SpecialSubvarieties.R.RationalNormalizerConjugation
import P.SpecialSubvarieties.H.HomogeneousComponentConeReduction
import P.SpecialSubvarieties.T.ThetaModularProductBounds
import P.SpecialSubvarieties.P.PolynomialHeightBoundsSiegel
import P.SpecialSubvarieties.S.SlashOperatorGrowthBounds
import P.Siegel.F.FiniteTranslatesMeetingReducedSet

set_option autoImplicit false
namespace Siegel4.AlgIndependence
open ZilberPinkAssembly3

theorem act2 : BoundedThetaActionMatrices := GroupAction2.bounded_theta_action_matrices (coeff_norm_holds ⟨⟩)
theorem cusp_of_orders_11223 : ThetaModularProducts := ThetaModularProducts.thetaModularProducts_of_hypotheses ⟨coeff_norm_holds ⟨⟩, prelim_auxiliary_hypothesis ⟨⟩, block_lie_products ⟨⟩, reduced_metric_complex_bounds ⟨⟩, core_frame_statement ⟨⟩, aux_index_holds ⟨⟩, derived_analytic_input ⟨⟩,
  Siegel2.finite_translates_meeting_reduced_set2, act2⟩
theorem thetaZerosAsModularZeros_proved : ThetaZerosAsModularZeros := ThetaZerosAsModularZeros.thetaZerosAsModularZeros_proved act2 (coeff_norm_holds ⟨⟩) (aux_index_holds ⟨⟩) (derived_analytic_input ⟨⟩) (lambda_bounds_hold ⟨⟩) (analytic_uniformization_conjugation ⟨⟩)
theorem reduction_main : Quantitative2 := FrameReduction.quantitative_of_components (commonModelFieldGenerator.hControl5 (scheme_setting_applied ⟨⟩)) cusp_of_orders_11223 thetaZerosAsModularZeros_proved GaloisEquivThetaRatios.norm2
theorem real_ceiling_bound : ArithmeticSubgroupGivesDatum := NormalizerConjugation.published_result (coeff_norm_holds ⟨⟩) act2 (ConjugateCongruenceIntegrality.published_result (coeff_norm_holds ⟨⟩) (isometry_congruent_identity_mod_four ⟨⟩))
theorem siegel_zilber_pink : ZilberPink2 := ⟨reduction_main, real_ceiling_bound⟩

end Siegel4.AlgIndependence
