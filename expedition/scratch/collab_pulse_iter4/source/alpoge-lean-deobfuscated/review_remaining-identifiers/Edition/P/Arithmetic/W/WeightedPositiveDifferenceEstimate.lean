/- Reading edition
Bounds the positive part of a difference pointwise and sums with nonnegative weights using
cancellation and a lower bound on the shared error.
-/

module
public import P.Arithmetic.W.WeightedHeightInequalityStatements

@[expose] public section

namespace ArithmeticCore.HankelDeterminantsAndCurves.heightBound29

namespace WeightedPositiveDifferenceBound

theorem positive_difference_le {Ω Ω' e Δ Δ' : ℝ} (h : Ω + e ≤ Δ) (h' : Ω' + e ≤ Δ') (hΔ : 0 ≤ Δ) (hDeltaNonneg12 : 0 ≤ Δ') :
    max 0 (Ω - Ω') ≤ Δ + Δ' - Ω' - e :=
  max_le (by linarith) (by linarith)

end WeightedPositiveDifferenceBound

theorem weighted_positive_difference_bound : WeightedPositiveDifferenceBound := by
  intro W _ wt Ω Ω' e Δ Δ' A hwt _ hParam h h' hΔ hDeltaNonneg12 hA
  have hle : ∑ w, wt w * max 0 (Ω w - Ω' w) ≤ ∑ w, wt w * (Δ w + Δ' w - Ω' w - e w) :=
    Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (WeightedPositiveDifferenceBound.positive_difference_le (h w) (h' w) (hΔ w) (hDeltaNonneg12 w)) (hwt w)
  have hsplit : ∑ w, wt w * (Δ w + Δ' w - Ω' w - e w) =
      ∑ w, wt w * Δ w + ∑ w, wt w * Δ' w - ∑ w, wt w * Ω' w - ∑ w, wt w * e w := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

end ArithmeticCore.HankelDeterminantsAndCurves.heightBound29
