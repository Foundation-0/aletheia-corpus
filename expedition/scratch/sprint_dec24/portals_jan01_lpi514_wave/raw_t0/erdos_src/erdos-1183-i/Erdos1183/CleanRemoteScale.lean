import Erdos1183.TreeClockSetup

/-! The clock pays for the finite union of all fast matches,
uniformly over the band of the remote partner. -/

namespace Erdos1183.Tree.Remote
open Finset Growth Growth.Design Word Terminal Terminal.Run.Recipe.Tuning Compare.Clock
open scoped Classical
noncomputable section

variable {H B c n e i : ℕ}

theorem thin_scale (h : Good H B c n (uAt n) (wAt n) e (padAt n))
    (hi : e ≤ i) :
    (limit B n * ((lg n+1)*(lg n+1)*128)) * (2^wAt n)^24 ≤ scaleY i := by
  have h₁ : limit B n ≤ wAt n := by
    refine h.enough.trans ((Nat.le_of_succ_le h.sparse).trans ?_)
    refine le_trans (b := count (padAt n)) ?_ (h.budget.trans ?_)
    · exact (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans
        (Nat.le_mul_of_pos_left _ (by decide))
    exact Nat.le_self_pow (by decide : (64:ℕ) ≠ 0) _
  have h₂ : limit B n ≤ 2^wAt n := h₁.trans Nat.lt_two_pow_self.le
  have h₃ : lg n+1 ≤ 2^wAt n :=
    (Nat.succ_le_of_lt (lg_hi (lg n))).trans
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by unfold limit at h₁; omega))
  have h₄ : 128 ≤ 2^wAt n :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 7 ≤ wAt n by unfold limit at h₁;omega)
  have h₅ : (2^wAt n)^256 ≤ scaleY i := by
    refine le_trans (b := Design.size i) ?_ (Space.seed_ge.trans (Nat.le_self_pow (by decide) _))
    exact (h.reach.later hi).mono (Nat.div_le_self (stretch i) 64)
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul h₂
    (Nat.mul_le_mul (Nat.mul_le_mul h₃ h₃) h₄))).trans ?_
  rw [show (2^wAt n)*((2^wAt n)*(2^wAt n)*(2^wAt n))*(2^wAt n)^24 = (2^wAt n)^28 by ring]
  exact (Nat.pow_le_pow_right (by positivity) (by decide : 28 ≤ 256)).trans h₅

end
end Erdos1183.Tree.Remote
