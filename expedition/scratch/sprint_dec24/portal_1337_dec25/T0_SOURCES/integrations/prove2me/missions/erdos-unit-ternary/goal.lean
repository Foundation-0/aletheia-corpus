import Definitions.Def_Prove2MeUnitActivation

open Prove2MeUnitPlane Prove2MeUnitActivation

theorem Prove2MeUnitActivation.ternary_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 8 ≤ n →
      let L := smallDensity n
      let A := scale n
      ErrorBound n (C * (A / Real.sqrt L)) ∧
      ∀ (d : ℕ) (x : Config n), Function.Injective x → (contacts x).card + d = optimum n →
        let e := min ((d : ℝ) / L) (Real.sqrt (A * d))
        OrderedRank x three (C * (A / Real.sqrt L + e)) ∧
        Approximation x (C * (A * height L / Real.sqrt L + e)) := by sorry
