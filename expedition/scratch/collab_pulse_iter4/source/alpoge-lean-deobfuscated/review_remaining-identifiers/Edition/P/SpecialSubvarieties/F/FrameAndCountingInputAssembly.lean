/- Reading edition
Assembles the dyadic theta dependence frame from its component inputs and derives the
counting input statement from the conditional preliminary hypotheses.
-/

import P.SpecialSubvarieties.Z.ZilberPinkDependencyAssembly
import P.Siegel.T.ThetaFrameworkMainInputsPart2
import P.AdditionalResults.C.ConditionalHeightConsequences
import P.SpecialSubvarieties.C.CoreAssemblyOfBounds
import P.AdditionalResults.R.RegularZeroTowerBoundAssembly
import P.Siegel.E.ExplicitTowerBoundsCollection
import P.Siegel.E.ExplicitTowerBoundDerivations
import P.Siegel.E.EffectiveDomainBoundsAssembly
import P.AdditionalResults.H.HermiteMomentGrowthBounds
import P.AdditionalResults.E.ExponentialGrowthLatticeThetaSeries

set_option autoImplicit false
namespace GrowthBounds.J
open Siegel2 ZilberPinkAssembly3

theorem dyadic_theta_frame : ThetaAndLieBounds.Frame :=
  ⟨coeff_norm_holds ⟨⟩, prelim_auxiliary_hypothesis ⟨⟩, atypical_estimates ⟨⟩, local_uniformization2 ⟨⟩, polynomial_perturbation_bounds2 ⟨⟩, stabilizer_finiteness ⟨⟩, subalgebra_gradient_models2 ⟨⟩, galois_twist_scalars ⟨⟩, energy_valuation_bounds2 ⟨⟩, minimal_lie_domain_properties2 ⟨⟩,
    block_lie_products ⟨⟩, lie_domain_transport_by_iso ⟨⟩, prelim_scaling_input ⟨⟩, prelim_reduction_hypothesis ⟨⟩, reduced_metric_complex_bounds ⟨⟩, prelim_reduction_input ⟨⟩, orbit_distance_holds ⟨⟩, quadratic_projection_bound2 ⟨⟩, atypical_branch ⟨⟩,
    preliminary_consequence_input ⟨⟩, atypical_reduction ⟨⟩, galois_inverse_commutant ⟨⟩, galois_action_on_domain_points3 ⟨⟩, galois_transport_lie_domains ⟨⟩⟩

theorem counting_input_holds : EffectiveModularRelations.existsCountingInput :=
  have h := PfaffianCounting.AlgIndependence.preliminary_hypotheses
  have l := EffectiveModularRelations.AlgIndependence.preliminary_hypotheses
  l.left_independent_input_proof h.alg (l.constantLift h.alg h.reg) (l.low h.alg
    (h.hyp h.alg (h.auxiliary_bound_of_function_estimate h.alg (h.step h.alg h.exit h.lan)) h.det h.reg) (l.fork l.rel l.lift))

end GrowthBounds.J
