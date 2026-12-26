import Definitions.Def_Prove2MeUnitPlane

open Filter Prove2MeUnitPlane

theorem Prove2MeUnitPlane.dyadic_estimate :
    (∀ n : ℕ, 2 ≤ n →
      (optimum n : ℝ) - n + 3/2 ≤ dyadic n ∧ dyadic n ≤ (optimum n : ℝ)) ∧
    Tendsto (fun n : ℕ => (optimum n : ℝ) / dyadic n) atTop (nhds 1) := by sorry
