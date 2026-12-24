/- Reading edition
Shows under a positivity hypothesis that the scale in the rank gap statement depends on
the input data through a controlled growth class of degree eight.
-/

import P.SpecialPoints.R.RationalBoundsAndUniformTransfer
import P.PureShimura.R.RankGapScaleFromHeights
import P.SpecialPoints.P.PositiveFactorizationDefinability

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.ProjectionRank
open PureShimuraBounds2.WeightedTensor PureShimuraBounds2.WeightedTensor.Decomposition3
theorem rank_gap_scale_rate [Sc] (pos : GlobalPositivityFromOnePoint) (D₀ m₀ ρ₀ backMap a₀ z₀ y₀ t₀ e₀) (d : SubdataAndModularForms.GaussianFiltrationData (D := D₀) (m := m₀) ρ₀ backMap a₀ y₀ z₀ t₀ e₀) :
    PureShimuraBounds2.WeightedTensor.ExponentVector (residualTerm2 ρ₀ backMap a₀ y₀ z₀ t₀ e₀) (affineLineGrading 8) Lower fun η => η > 0 ∧ frobeniusPower ρ₀ backMap a₀ z₀ y₀ t₀ e₀ η :=
  .up (.hundred_le_lam (j := 9) (rank_gap_of_global_positivity pos _ _ _ _ _ _ _ _ _ d) fun R b ⟨⟨⟨s1, _⟩, s2, hIterateStep⟩, hFrame, hScale, hGrowthDomination, hGrowthBound, _, hYNonneg⟩ =>
    have g := rank_gap_of_bounded_inputs _ _ _ _ _ _ _ pos ground_relation_ninefold_iterate (PureShimuraBounds2.TorusRealizesGoodSet.Proof4.etaOfScale ground_relation_ninefold_iterate) b (certificateBoxes s1) hFrame (vector_bound_iff_bounded_coords.1 s2) (by
      rintro (⟨i, a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨i, a, b, _⟩ | ⟨i, a, b, _⟩)
      exacts [real_bound_of_rat_block (hScale i a b), real_bound_of_rat_block (hGrowthDomination a b), real_bound_of_rat_block (hGrowthBound a b), real_bound_of_rat_block (hIterateStep i a b), real_bound_of_rat_block (hYNonneg i a b)]) d
    ⟨_, ((congrArg abs (inv_inv _)).trans (Nat.abs_cast _)).le, inv_pos.2 (Nat.cast_pos.2 g.1), g.2⟩)
end PureShimura2.ModularFunctionBounds.ProjectionRank
