import Definitions.Def_Prove2MeUnitMoments

open Prove2MeUnitPlane Prove2MeUnitMoments

theorem Prove2MeUnitMoments.finite_formula (n : ℕ) (hn : 2 ≤ n) :
    0 < moment n (power n) ∧
    optimum n = ⌊logarithm n (moment n (power n)) / (power n : ℝ) + 1/2⌋₊ ∧
    (optimum n : ℝ) - n - 1 < logarithm n (1 + moment n 1) ∧
    logarithm n (1 + moment n 1) < (optimum n : ℝ) + 2 := by sorry
