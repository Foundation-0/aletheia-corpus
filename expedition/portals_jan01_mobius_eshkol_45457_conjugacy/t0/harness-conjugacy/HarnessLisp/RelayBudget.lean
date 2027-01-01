import HarnessLisp.RelayCost
import HarnessLisp.WidthGeneration

/-! Joint minimization with the previous notions of generation and
    width. All comparisons are componentwise. No weights are used. -/
namespace HarnessLisp.Relay
open Unmarked

/-- Number of seeds, number of live slots and number of external tags.
    As in the width result, a schedule itself uses a single seed.
    The generating family is measured separately and may be different. -/
def Budget (M : System) (n w k : Nat) : Prop :=
  Software M ∧ (∃ seed : Fin n → M.X, Width.Generates M seed) ∧
    Width.Feasible M w ∧ Feasible M k

/-- A least budget is attained, and no other competitor can improve
    even one coordinate. -/
def JointMinimum (M : System) : Prop :=
  ∃ n w k, Budget M n w k ∧
    ∀ (N : System) i j l, Budget N i j l → n ≤ i ∧ w ≤ j ∧ k ≤ l

end HarnessLisp.Relay
