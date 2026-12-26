import Definitions.Def_Prove2MeUnitActivation

open Prove2MeUnitPlane Prove2MeUnitActivation

theorem Prove2MeUnitActivation.binary_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      let D := density n
      let A := scale n
      ErrorBound n (C * (A / D)) ∧
      ∀ (d : ℕ) (x : Config n), Function.Injective x → (contacts x).card + d = optimum n →
        OrderedRank x two (C * (A / D + min ((d : ℝ) / D) (Real.sqrt (A * d)))) := by sorry
