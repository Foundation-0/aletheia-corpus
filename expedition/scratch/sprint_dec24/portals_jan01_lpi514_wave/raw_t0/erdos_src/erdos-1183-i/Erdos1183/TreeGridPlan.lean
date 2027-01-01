import Erdos1183.TreeClockPlan

/-! Uniform scales for the product grids at a heavy stop.
Write m for the local binary logarithm. The tested side length is
m/u^12. The input of u*m distinct labels is enough for all grids. -/

namespace Erdos1183.Tree.Compare.Clock
open Terminal Terminal.Run Recipe.Tuning Growth Incoming
open scoped Classical
noncomputable section

variable {H B c e s u n w l a b k C m t : ℕ} {R : Recipe.Tuning}

def side (u m : ℕ) := m/u^12
def depth (u m : ℕ) := 4*side u m
def columns (u : ℕ) := u^16-1
def level (u : ℕ) := 2*u

variable (h : R.Large n u w l)
include h

theorem spare {d : ℕ} (hd : d ≤ 256) : u^d ≤ lg n := by
  refine (Nat.pow_le_pow_right h.pos hd).trans ?_
  rw [show 256 = 64*4 by decide,pow_mul]
  exact (Nat.pow_le_pow_left h.slow _).trans h.width

theorem digits : u ≤ lg n := h.spread.trans
  ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans h.width)

theorem side_lower : u^145 ≤ side u (lg n) := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos h.pos)).mpr
  rw [← pow_add]
  exact spare h (by decide)

theorem side_pos : 0 < side u (lg n) := (Nat.pow_pos h.pos).trans_le (side_lower h)

theorem side_upper : side u (lg n) ≤ (R.atSize n u w l).f := by
  change lg n/u^12 ≤ lg n/R.A/128
  rw [Nat.div_div_eq_div_mul]
  refine Nat.div_le_div_left ?_ (Nat.mul_pos R.threshold (by decide))
  have ht := Nat.mul_le_mul h.A (le_trans (by decide : 128 ≤ 2^32) h.big)
  rw [← sq] at ht
  exact ht.trans (Nat.pow_le_pow_right h.pos (by decide))

theorem coverage : lg n ≤ 2*u^12*side u (lg n) := by
  have hp : 0 < u^12 := Nat.pow_pos h.pos
  have hh : lg n < (side u (lg n)+1)*u^12 := by
    apply (Nat.div_lt_iff_lt_mul hp).mp
    exact Nat.lt_succ_self _
  refine hh.le.trans ?_
  rw [mul_comm (side u (lg n)+1),mul_comm 2,mul_assoc (u^12)]
  exact Nat.mul_le_mul_left _ (by have := side_pos h;omega : side u (lg n)+1 ≤ 2*side u (lg n))

theorem side_room : 2^32*(columns u+1)^9 ≤ side u (lg n) := by
  rw [columns,Nat.sub_add_cancel (Nat.pow_pos h.pos),← pow_mul]
  apply le_trans _ (side_lower h)
  rw [show 145=16*9+1 by decide,pow_succ' u (16*9)]
  exact Nat.mul_le_mul_right _ h.big

theorem labels : u*lg n ≤ (columns u+1)*side u (lg n)/32 := by
  rw [columns,Nat.sub_add_cancel (Nat.pow_pos h.pos)]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (coverage h))).trans ?_
  rw [show u*(2*u^12*side u (lg n))*32 = 64*u^13*side u (lg n) by ring]
  apply Nat.mul_le_mul_right
  have ht := Nat.mul_le_mul_right (u^13) (le_trans (by decide : 64 ≤ 2^32) h.big)
  rw [← pow_succ'] at ht
  exact ht.trans (Nat.pow_le_pow_right h.pos (by decide))

theorem enough (z : Good H B c n u w e s) : u*lg n ≤ pad s := by
  have hu := z.enough.trans ((Nat.le_succ _).trans z.sparse)
  unfold Remote.limit at hu
  have hv : lg n ≤ 2^(lg (lg n)+1) := (lg_hi _).le
  refine (Nat.mul_le_mul ((digits h).trans hv) hv).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (le_trans (by omega)
    (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) s))

theorem scale :
    GridScale (side u (lg n)) (depth u (lg n)) (R.B*lg n) (depth u (lg n)) (level u) := by
  have hm := side_pos h
  have ht : side u (lg n) ≤ depth u (lg n) := Nat.le_mul_of_pos_left _ (by decide)
  refine ⟨hm.trans_le ht,le_rfl,?_,le_rfl,?_⟩
  · refine ((Nat.mul_le_mul_left _ (coverage h)).trans ?_).trans (Nat.mul_le_mul ht ht)
    rw [← mul_assoc,← mul_assoc]
    apply Nat.mul_le_mul_right
    have hg := Nat.mul_le_mul h.B (le_trans (by decide : 2 ≤ 2^32) h.big)
    rw [← sq] at hg
    refine (Nat.mul_le_mul_right _ hg).trans ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right h.pos (by decide)).trans (side_lower h)
  rw [level,two_mul,pow_add]
  exact Nat.mul_lt_mul_of_le_of_lt (h.B.trans Nat.lt_two_pow_self.le)
    h.visible (Nat.pow_pos (by decide))

end
end Erdos1183.Tree.Compare.Clock


