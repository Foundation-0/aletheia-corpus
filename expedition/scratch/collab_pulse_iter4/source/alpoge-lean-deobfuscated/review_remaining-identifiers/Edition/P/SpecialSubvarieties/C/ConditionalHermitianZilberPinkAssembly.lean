/- Reading edition
Combines analytic closure, automorphic closed set criteria, domain correspondences, and
representation results to derive the conditional Hermitian Zilber–Pink statement.
-/

import P.SpecialSubvarieties.C.ConditionalZilberPinkAssembly
import P.SpecialSubvarieties.D.DefinableActionStability
import P.SpecialSubvarieties.H.HermitianTransferAssembly
import P.SpecialSubvarieties.A.ArithmeticGroupGrowthOnDomain
import P.SpecialSubvarieties.H.HermitianBoundsPullAssembly
import P.SpecialSubvarieties.S.SiegelHeightBounds
import P.SpecialSubvarieties.A.AnalyticityFromSlicesAndDomainCharts
import P.SpecialSubvarieties.H.HermitianLiftsFromTraceForms
import P.SpecialSubvarieties.C.ComplexStructureRigidity
import P.SpecialSubvarieties.A.AnalyticFramesFromAdjointEigenspaces
import P.SpecialSubvarieties.B.BoundedFramesAndComplexProjectors
import P.SpecialSubvarieties.C.ConjugationActionAndTransferInputs
import P.SpecialSubvarieties.I.IntegralConjugationAction
import P.SpecialSubvarieties.R.RationalSubspaceDomains

set_option autoImplicit false
namespace HermitianTransfer.AlgIndependence
open ZilberPinkAssembly3

theorem analyticity_and_normal_sums : AnalyticityAndNormalSums := DomainAnalyticity.analyticity_and_normal_sums (coeff_norm_holds ⟨⟩) (stabilizer_finiteness ⟨⟩) (galois_twist_scalars ⟨⟩) (block_lie_products ⟨⟩)
theorem automorphic_closed_set_criterion : AutomorphicClosedSetCriterion := SiegelHeightBounds.automorphic_closed_set_criterion analyticity_and_normal_sums
theorem bounded_automorphic_zilber_pink : BoundedAutomorphicZilberPink := DefinableActionStability.adjoin_eq_top_of_tower_generators (coeff_norm_holds ⟨⟩) (prelim_auxiliary_hypothesis ⟨⟩) (approximate_quadratic_form_principle2 ⟨⟩) (height_bridge_theta_consequence ⟨⟩) automorphic_closed_set_criterion
  (SiegelGrowth.closed_set_reduction Siegel4.AlgIndependence.real_ceiling_bound Siegel4.AlgIndependence.act2 automorphic_closed_set_criterion) BoundsAssembly.bounds_pull
theorem domain_points_have_hermitian_lifts : DomainPointsHaveHermitianLifts := HermitianLiftConstruction.bilin_reduction (coeff_norm_holds ⟨⟩) (local_uniformization2 ⟨⟩) (energy_valuation_bounds2 ⟨⟩) (block_lie_products ⟨⟩) (gradient_stability_holds2 ⟨⟩)
theorem jet_block_map_eq_top : HermitianPointsHaveDomainLifts := ComplexStructureRigidity.jet_block_map_eq_top (coeff_norm_holds ⟨⟩) (local_uniformization2 ⟨⟩)

theorem hermitian_zilber_pink : ZilberPink2 :=
  FrameTransport.hermitian_zilber_pink_reduction (coeff_norm_holds ⟨⟩) analyticity_and_normal_sums bounded_automorphic_zilber_pink (B.right_independent_of_basis_change (coeff_norm_holds ⟨⟩) (local_uniformization2 ⟨⟩)) domain_points_have_hermitian_lifts jet_block_map_eq_top (AnalyticFrames.left_supplement_of_base domain_points_have_hermitian_lifts jet_block_map_eq_top) (FrameCompactness.nu2 (coeff_norm_holds ⟨⟩) domain_points_have_hermitian_lifts)
    (U.transfer_statement_of_inputs (coeff_norm_holds ⟨⟩) (prelim_auxiliary_hypothesis ⟨⟩) (local_uniformization2 ⟨⟩) (preliminary_consequence_input ⟨⟩) (reduced_metric_complex_bounds ⟨⟩) (prelim_reduction_input ⟨⟩) domain_points_have_hermitian_lifts)
    (ConjugationAction.lowerComparison_of_inputs (coeff_norm_holds ⟨⟩) (prelim_auxiliary_hypothesis ⟨⟩) (atypical_estimates ⟨⟩) domain_points_have_hermitian_lifts jet_block_map_eq_top)
    (RationalSubspaceDomains.lie_slices_compatibility (coeff_norm_holds ⟨⟩) (atypical_estimates ⟨⟩) (local_uniformization2 ⟨⟩) (block_lie_products ⟨⟩) domain_points_have_hermitian_lifts)

end HermitianTransfer.AlgIndependence
