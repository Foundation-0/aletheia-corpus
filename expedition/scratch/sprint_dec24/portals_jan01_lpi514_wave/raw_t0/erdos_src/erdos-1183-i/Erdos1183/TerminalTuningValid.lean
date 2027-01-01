import Erdos1183.TerminalTuningCost
import Erdos1183.TerminalTuningPool
import Erdos1183.TerminalTuningRatios

/-! Every recipe field follows from six scalar inequalities. -/

namespace Erdos1183.Terminal.Run.Recipe.Tuning.Large
open scoped Classical
noncomputable section

variable {R : Tuning} {n u w l : ℕ}
variable (h : R.Large n u w l)
include h

theorem valid : (R.atSize n u w l).Valid := by
  refine ⟨h.npos,R.pos,Nat.pow_pos (by decide),le_trans (by decide) h.bits,
    h.extra,(h.base.trans h.spread).trans Nat.lt_two_pow_self.le,h.small_log,?_,
    (Nat.div_le_self _ _).trans (Nat.le_mul_of_pos_left _ R.capRatio),Nat.mul_div_le _ _,
    h.height,h.need,h.levels,h.Q.trans (Nat.le_self_pow (by decide) _),h.slope,h.free,
    h.gap,h.scale_ok,h.pool,h.slots⟩
  change (2^w)^20 ≤ (2:ℕ)^l
  rw [← pow_mul,mul_comm]
  exact Nat.pow_le_pow_right (by decide) h.early

theorem index_gap : (R.atSize n u w l).gap ≤ w := h.C.trans h.spread

omit h in
theorem quad (i : ℕ) (hi : 8 ≤ i) : 4*i ≤ 2^i := by
  induction i,hi using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ]
    omega

theorem tiny : 2*(R.atSize n u w l).b*2^l ≤ n := by
  let m := Nat.log 2 n
  have hl : 2*l ≤ m := h.late
  have hv : 8 ≤ m-l := by
    have ht := h.early
    have := h.bits
    omega
  have hh : 2*(R.atSize n u w l).b ≤ 2^(m-l) := by
    refine le_trans ?_ (quad _ hv)
    have hc : (R.atSize n u w l).b ≤ m := Nat.div_le_self _ _
    omega
  refine (Nat.mul_le_mul_right _ hh).trans ?_
  rw [← pow_add,Nat.sub_add_cancel (by omega : l ≤ m)]
  exact Nat.pow_log_le_self 2 h.npos.ne'

end
end Erdos1183.Terminal.Run.Recipe.Tuning.Large
