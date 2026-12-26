import Definitions.Def_Prove2MeUnitActivation

open Prove2MeUnitPlane Prove2MeUnitActivation

theorem Prove2MeUnitActivation.anchors :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ErrorBound n (C * scale n) ∧
      ∀ (d : ℕ) (x : Config n), Function.Injective x → (contacts x).card + d = optimum n →
        let b := C * (scale n + Real.sqrt (scale n * d))
        OrderedRank x three b ∧ Approximation x b := by sorry
