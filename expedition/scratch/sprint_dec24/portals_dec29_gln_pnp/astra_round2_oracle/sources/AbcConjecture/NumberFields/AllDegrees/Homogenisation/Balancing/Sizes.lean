import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.HypothesesStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog.Balance
open AbcFoundations MvPolynomial NumberField UniformInequality

private lemma le_quarter_double {x t J L : ℝ} (hJ : 0 < J) (hL : L ≤ J / 4) (ht : t ≤ 1 / 4)
    (hx : x ≤ t * J + L) : x ≤ 1 / 4 * (2 * J) := by
  nlinarith

theorem balanceSizes : BalanceSizes := by
  intro F _ _ ι s J z u τ U V hJ hμ hz hUV l
  rcases l with l | j | j
  · obtain ⟨h1, h2⟩ := hz l
    refine ⟨?_, ?_⟩
    · change lh (z l) ≤ τ l / 2 * (2 * J)
      linarith
    · change τ l / 2 ≤ 1 / 4
      linarith
  · refine ⟨?_, ?_⟩
    · change lh (U j) ≤ 1 / 4 * (2 * J)
      exact le_quarter_double hJ hμ (hz (u j)).2
        ((hUV j).1.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl
  · refine ⟨?_, ?_⟩
    · change lh (V j) ≤ 1 / 4 * (2 * J)
      exact le_quarter_double hJ hμ (hz (u j)).2
        ((hUV j).2.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl

end AbcNumberFields.DegreeFree.Homog.Balance
