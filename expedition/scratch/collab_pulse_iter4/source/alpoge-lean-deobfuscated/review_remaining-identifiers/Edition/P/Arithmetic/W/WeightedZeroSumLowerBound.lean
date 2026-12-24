/- Reading edition
Sums pointwise inequalities with nonnegative weights and uses a vanishing weighted sum to
derive a lower bound for the weighted sum of μ.
-/

module
public import P.Arithmetic.W.WeightedHeightInequalityStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves.heightBound29

namespace WeightedZeroSumLowerBound

theorem weighted_sum_le_of_pointwise_le {W : Type} [Fintype W] (wt h μ ν r : W → ℝ) (n η : ℝ) (hwt : ∀ w, 0 ≤ wt w)
    (hle : ∀ w, h w ≤ n * μ w + η * n * ν w + r w) :
    ∑ w, wt w * h w ≤
      n * ∑ w, wt w * μ w + η * n * ∑ w, wt w * ν w + ∑ w, wt w * r w := by
  calc ∑ w, wt w * h w ≤ ∑ w, wt w * (n * μ w + η * n * ν w + r w) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle w) (hwt w)
    _ = ∑ w, (n * (wt w * μ w) + η * n * (wt w * ν w) + wt w * r w) :=
        Finset.sum_congr rfl fun w _ => by ring
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end WeightedZeroSumLowerBound

theorem weighted_zero_sum_lower_bound : WeightedZeroSumLowerBound := by
  intro W _ wt h μ ν r n η hn hwt hh hle
  have key := WeightedZeroSumLowerBound.weighted_sum_le_of_pointwise_le wt h μ ν r n η hwt hle
  rw [hh] at key
  have hWeightedSumEq : -(η * ∑ w, wt w * ν w) - (∑ w, wt w * r w) / n =
      (-(η * n * ∑ w, wt w * ν w) - ∑ w, wt w * r w) / n := by
    field_simp
  rw [hWeightedSumEq, div_le_iff₀ hn]
  linarith

end ArithmeticCore.HankelDeterminantsAndCurves.heightBound29
