/- Reading edition
Combines canonical height bounds and several auxiliary hypotheses into a single assembled
consequence used later in the main argument.
-/

import P.PureShimura.V.VariationPullback
import P.PureShimura.Z.ZilberPinkReductionStatementsPart2
import P.PureShimura.M.MinimalLieSpanAndRationalMatrixCasts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.IsNoetherNormal
open Matrix PureShimura2.FunctionalTranscendence PureShimura2.L

theorem assembly_of_height_inputs (lv : F.CanonicalHeights2) (minLie : F.MinimalLieDomainProperties) (chartBound_scale : PeriodCoordinateTopology) (commutator_span_proof : CommutatorSpanStatement) (reduction_main2 : ChartVariationExists) : ConnectedCoverTranscendence := by
  intro D g P d e _ _ h S Γ j hcov hconn
  obtain ⟨-, R, r1, r2⟩ := PureShimura2.FinitenessEstimates.VariationPullback.continuous_point chartBound_scale reduction_main2 P j
  have hX : ∀ x ∈ S, x.2.1 ∈ g.X := fun x hx => (hcov.mem x hx).2 1 (one_mem _)
  refine RationalSubspaceAndMatrixCast.exists_minimal_span_of_commutators minLie D (fun γ : SubFamily g => (P.ρ j γ).1) (hconn.1.image _)
    (Set.image_subset_iff.2 fun x hx => (P.mem j _ (hX x hx)).1) ?_ ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨(((lv D 3).1 _).1 (P.ρ j γ).2).1, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact ⟨γ * δ, mul_mem hγ hδ, congrArg Subtype.val (map_mul (P.ρ j) γ δ)⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hcov.exists_stabilize_of_monotone γ hγ x hx, (P.mem j _ (hX x hx)).2 γ⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    obtain ⟨s, t, hScaledLe, hTagCapacity⟩ := commutator_span_proof _ d e h S Γ hcov hconn _ R x hx x' hx'
    refine ⟨s, fun i => 2⁻¹ * t i, fun i hi => ⟨i, hScaledLe i hi, rfl⟩, fun b => ?_⟩
    have := congrArg ((2 : ℝ)⁻¹ • ·) (hTagCapacity b)
    simp only [r1, r2 _ (hX x hx), r2 _ (hX x' hx'), ← smul_sub, ← ad_sub, smul_mul_assoc, mul_smul_comm,
      inv_smul_smul₀ (two_ne_zero' ℝ), Finset.smul_sum, map_inv (P.ρ j)] at this
    exact this.trans (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)

end PureShimura2.H.IsNoetherNormal
