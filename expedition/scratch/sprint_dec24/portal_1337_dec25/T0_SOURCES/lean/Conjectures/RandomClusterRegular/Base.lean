import Conjectures.RandomClusterRegular.Comparison

/-!
# The range `x ≥ 1`, `y ≥ 1`

This combines the two arguments for the two parts of that range.
-/

open Filter SimpleGraph Finset
open scoped Classical Topology

namespace RandomClusterRegular

/-- The limit of the normalised logarithm for `x ≥ 1`, `y ≥ 1`. -/
lemma log_limit_of_one_le (d : ℕ) (hd : 2 ≤ d) (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ∃ t : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))), LargeGirthSeq d n G →
      (∀ i, 0 < T (G i).edgeFinset x y) ∧
      Tendsto (fun i => Real.log (T (G i).edgeFinset x y) / n i) atTop (𝓝 t) := by
  rcases lt_or_ge ((x - 1) * (y - 1)) 2 with hq | hq
  · exact log_limit_closed d hd x y hx hy hq
  refine log_limit_large_q hd (lt_of_le_of_ne hy fun h => ?_) hq
  rw [← h, sub_self, mul_zero] at hq
  norm_num at hq

end RandomClusterRegular
