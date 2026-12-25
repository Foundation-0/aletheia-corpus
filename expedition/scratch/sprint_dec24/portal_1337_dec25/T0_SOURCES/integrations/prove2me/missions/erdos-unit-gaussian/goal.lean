import Definitions.Def_Prove2MeUnitPlane

open Prove2MeUnitPlane

theorem Prove2MeUnitPlane.rational_limit (n : ℕ) (hn : 2 ≤ n) :
    ∃ g : ℚ, HasExponent n (g : ℝ) ∧
      3/2 ≤ (n : ℝ) + g - optimum n ∧
      ∀ q r : ℕ, 1 ≤ q → 1 ≤ r → r ≤ n → 2*q*r ≤ optimum r →
        (n : ℝ) + g - optimum n ≤ (r : ℝ) + 3*n/((q : ℝ) + 1) := by sorry
