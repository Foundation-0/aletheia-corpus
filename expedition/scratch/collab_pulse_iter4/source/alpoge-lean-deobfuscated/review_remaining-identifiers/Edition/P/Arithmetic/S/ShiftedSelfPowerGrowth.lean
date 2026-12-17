/- Reading edition
Shows that the function b ↦ (b + 2)^(b + 2) satisfies the growth conditions and bounds its
iterated jumps by Ackermann values.
-/

import P.Vojta.A.AckermannBoundsForEffectiveGrowth
import P.Vojta.G.GrowthIterationAndJumpClosure

namespace ArithmeticCore.Effective.ShiftedPowerIteration
open ArithmeticCore.V.Vojta

def power2 (b : ℕ) : ℕ := (b + 2) ^ (b + 2)

theorem power_isGrowthFunction : Good power2 := ⟨fun _ _ h => (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _).trans
  (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_right h 2)), fun _ => le_rfl⟩

theorem jump_iterate_mono (i b : ℕ) : jump2^[i] power2 b ≤ _root_.ack (4 + i + 1) (b + 5) :=
  add_comm b 5 ▸ (iterate_amplify_le_ack_iterate (fun b => (Nat.le_add_right _ _).trans (imported_base_le_ack_four_iterate b)) i b).trans
    (iterate_ack_le_ack_succ _ 5 b)

end ArithmeticCore.Effective.ShiftedPowerIteration
