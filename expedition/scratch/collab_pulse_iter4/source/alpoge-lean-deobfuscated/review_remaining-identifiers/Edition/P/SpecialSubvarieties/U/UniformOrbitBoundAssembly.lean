/- Reading edition
Establishes the uniform orbit bound statement by applying a general construction to a
collection of previously proved component results.
-/

import P.SpecialSubvarieties.Z.ZilberPinkFinalAssemblyPart2
import P.MixedShimura.E.ExplicitBoundsAssembly

set_option autoImplicit false

namespace ZilberPink3.J
open Siegel2 BundledAxiomProjections

theorem uniform_orbit_bound_holds : MixedShimura2.Special2.SegmentOutputsStatement :=
  MixedShimura2.Special2.G.explicit_bounds_assembly (special_group_orbit ⟨⟩) (polynomial_perturbation_bounds2 ⟨⟩) (minimal_lie_domain_properties2 ⟨⟩) (MixedShimura2.PointedDifferentialAlgebra.exists_uniform_reduction_constant) (lieEquationEstimate_holds) (ThetaAndLieBounds.lie_size_exponent_bound
    (polynomial_perturbation_bounds2 ⟨⟩) explicit_projection_entry_bound) (explicit_bounds_bundle.2.2.2.2.2.1) (explicit_projection_entry_bound) (linear_system_small_solution)

end ZilberPink3.J
