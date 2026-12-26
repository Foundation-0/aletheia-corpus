/- Reading edition
Shows that a realization at a prime gives agreement on pairs of adapted partition paths
and identifies growth rates of matrix constructions with dimensions.
-/

module
public import P.Auxiliary.F.FullLimitConstructionConditionsPart2
import P.Auxiliary.U.UpperRayProfileMatchesSpanProfile

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace Full2
variable (Z : Full2)

theorem tower_value_eq_hinge {ℓ : ℕ} (hℓ : ℓ.Prime) (R : Realization PartitionPath.IsFinitelyAdapted (Z.Δ ℓ)) {x x' : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted)
    (hx' : x'.IsFinitelyAdapted) (ϑ : ℝ) : Z.Δ ℓ (PathScheme.pairOfPaths x x' ϑ) = Z.J (PathScheme.pairOfPaths x x' ϑ) := by
  rcases le_total 0 ϑ with h | h
  · exact Valuation3.delta_pair_eq_J_of_nonneg Z hℓ R hx hx' h
  rw [Valuation3.pair_swap_neg_shift (Z.model.nestedBound_at_prime hℓ).additionLawsExistIff hx hx',
    Valuation3.pair_swap_neg_shift Z.model.nestedBound_self.additionLawsExistIff hx hx',
    Valuation3.delta_pair_eq_J_of_nonneg Z hℓ R hx' hx (neg_nonneg.2 h)]
theorem adapted_delta_condition_of_realization {ℓ : ℕ} (hℓ : ℓ.Prime) (R : Realization PartitionPath.IsFinitelyAdapted (Z.Δ ℓ)) : SatisfiesHingeLaw PartitionPath.IsFinitelyAdapted (Z.Δ ℓ) := by
  intro I x x' ϑ hx hx' hc
  refine (Z.tower_value_eq_hinge hℓ R hx hx' ϑ).trans ?_
  rw [Valuation3.J_pair_eq_add_gaussianHinge Z hx hx', Z.rep.dist_eq_quantileDist chainClosure_reachable Z.model hx hx' hc]
theorem upperRay_span_growth_eq_columnSpan_dim {ℓ : ℕ} (hℓ : ℓ.Prime) (R : Realization PartitionPath.IsFinitelyAdapted (Z.Δ ℓ)) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (x : κ → PartitionPath CoordSlot) (b : κ → ℝ) (hx : ∀ i, (x i).IsFinitelyAdapted) :
    R.T.growthRate (R.T.hom_isSaturated (SubmoduleModel.Sub.columnImageSpan v fun i => R.upperRay (x i) (b i))) =
      FiniteRankModel.size2 (columnSpan v fun i => (Z.F (x i)).step (b i)) := by
  have h := Valuation3.growthProfile_zero_eq_dimProfile_zero Z hℓ R (Z.adapted_delta_condition_of_realization hℓ R) v hx b
  simp only [Valuation3.upperRayGrowthProfile, Valuation3.columnSpanProfile, zero_add] at h
  rwa [columnSpan_eq_span_cast]

end Full2

end AuxiliaryTheory
