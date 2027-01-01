import Erdos1183.TerminalTuning
import Erdos1183.TerminalGiantOverlap
import Erdos1183.TerminalOverlapTree

/-! The population cap q pays for the active endpoint menu, all
carried ranks, and the p incompatible items, simultaneously. -/

namespace Erdos1183.Terminal.Run.Recipe.Tuning.Large
open Giant
open scoped Classical
noncomputable section

variable {R : Tuning} {n u w l : ℕ}
variable (h : R.Large n u w l)
include h

theorem slots :
    2^(8*u)*(2*2^(8*u))*(2*2^(8*u))*(2*2^(8*u))*2 < 2^(64*u) := by
  rw [← pow_succ' 2 (8*u),← pow_add,← pow_add,← pow_add,← pow_succ]
  exact Nat.pow_lt_pow_right (by decide) (by have := h.pos; omega)

theorem pool :
    2^(8*u)*(2*2^(8*u))*(2*2^(8*u)) ≤ 2^(64*u) := by
  have ht : 0 < 2*2^(8*u) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  exact le_trans (Nat.le_mul_of_pos_right _ ht)
    ((Nat.le_mul_of_pos_right _ (by decide : 0 < 2)).trans h.slots.le)

theorem places : u^7+1 ≤ 2^(8*u) := by
  have hh : u^7 ≤ 2^(u*7) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  exact lt_of_le_of_lt hh (Nat.pow_lt_pow_right (by decide) (by have := h.pos;omega))

theorem scale_ok : Scale (64*u) (u^7) (2^(8*u)) := by
  have ht : Window.pool (u^7) (2^(8*u)) ≤ 2^(8*u)*(2*2^(8*u))*(2*2^(8*u)) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h.places)
  exact ⟨Nat.mul_pos (by decide) h.pos,ht.trans h.pool,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)) h.slots⟩

theorem levels : R.B*Nat.log 2 n+1 ≤ 2^(64*u) := by
  have hh := Nat.mul_le_mul (h.B.trans Nat.lt_two_pow_self.le) h.visible.le
  rw [← pow_add] at hh
  exact lt_of_le_of_lt hh (Nat.pow_lt_pow_right (by decide) (by have := h.pos;omega))

theorem small_log : Nat.log 2 (R.Q*n)+1 ≤ 2^w := by
  have hm := Nat.mul_lt_mul_of_pos_left
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n) R.pos
  have hq := Nat.mul_le_mul_right (2^(Nat.log 2 n+1)) (h.Q.trans Nat.lt_two_pow_self.le)
  have ht : R.Q*n < 2^(u+(Nat.log 2 n+1)) := by
    rw [pow_add]
    exact hm.trans_le hq
  have hs := Nat.log_lt_of_lt_pow (Nat.mul_pos R.pos h.npos).ne' ht
  have hw : u+1 ≤ w := by
    have hc : 2*u ≤ u^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (le_trans (by decide) h.big)
    have := hc.trans ((Nat.pow_le_pow_right h.pos (by decide : 2 ≤ 64)).trans h.slow)
    have := h.pos
    omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) hw)
  rw [pow_succ]
  have := h.visible
  have := Nat.lt_two_pow_self (n:=u)
  omega

end
end Erdos1183.Terminal.Run.Recipe.Tuning.Large
