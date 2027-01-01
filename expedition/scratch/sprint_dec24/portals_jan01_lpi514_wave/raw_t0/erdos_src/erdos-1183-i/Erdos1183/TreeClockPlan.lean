import Erdos1183.TreeTuning

/-! At every sufficiently large length the slow numerical recipe
supplies a BandPlan with explicit padding and incoming entropy bounds. -/

namespace Erdos1183.Tree.Compare.Clock
open Finset Terminal Terminal.Neighbourhood Terminal.Run Growth Growth.Design Word
open scoped Classical BigOperators
noncomputable section

variable {H B c e s u n w l a b k C m t : ℕ} {R : Recipe.Tuning}
    {v : Kit H}

namespace Good
variable (z : Good H B c n u w e s) (h : R.Large n u w l)
include z

theorem size : s^2 ≤ u := (Nat.le_mul_of_pos_left _ (by decide : 0 < (2:ℕ))).trans z.budget

theorem top_le : s ≤ u := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans z.size

theorem limit : Remote.limit B n ≤ u :=
  z.enough.trans (((Nat.le_succ _).trans z.sparse).trans z.top_le)

theorem rank_cap (h : R.Large n u w l) : rank s+1 ≤ 2^w :=
  z.sparse.trans (z.top_le.trans (h.spread.trans Nat.lt_two_pow_self.le))

include h

theorem small : (pad s)^12 < n := by
  have hw : 13*w ≤ w^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (le_trans (by decide) h.bits)
  have hu : s^2*12 < Nat.log 2 n := by
    refine lt_of_lt_of_le ?_ ((Nat.pow_le_pow_right (by have := h.bits;omega : 0 < w)
      (by decide : 2 ≤ 4)).trans h.width)
    have := z.size.trans h.spread
    have := h.bits
    omega
  rw [pad,← pow_mul]
  exact (Nat.pow_lt_pow_right (by decide) hu).trans_le (Nat.pow_log_le_self 2 h.npos.ne')

def plan (z : Good H B c n u w e s) (h : R.Large n u w l) (a b k C : ℕ) :
    BandPlan H B c (R.atSize n u w l) where
  e := e
  top := s
  K := pad s
  labels := pad s
  g := count s
  a := a
  l := b
  k := k
  C := C
  valid := h.valid
  gap := h.index_gap
  hidden := z.hidden
  level := z.level
  exact_le := z.exact_le
  enough := z.enough
  slots := z.rank_cap h
  reach := le_trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < (2:ℕ))) (by decide : 200 ≤ 256)) z.reach
  small := z.small h
  positive := by unfold pad; positivity
  names := by rw [pad,← pow_add,count,two_mul]
  room := h.room z.ratio (Nat.pow_le_pow_right (by decide) z.size) z.budget
  tiny := h.tiny


theorem early : (z.plan h a b k C).Early := ⟨z.begin,z.epoch⟩

theorem floor (hC : C ≤ u) (hk : fibreCost k 1 ≤ u) :
    Remote.Floor n C (fibreCost k 1) (count s) (z.plan h a b k C).loss e := by
  have hr : 2^(w*256) ≤ 2^(stretch e/128) := by rw [pow_mul];exact z.reach
  have ht := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hr
  have hp : (z.plan h a b k C).loss ≤ w := h.loss z.budget
  have hl : lg (lg n)+1 ≤ u := h.log
  have hq := z.budget
  have hh := h.spread
  have hw := h.bits
  refine ⟨?_⟩
  rw [Nat.mul_comm]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 128)).mp
  unfold Remote.demand
  omega

theorem many (ht : 0 < t) (hs : t ≤ u) :
    10*((z.plan h a b k C).loss+Remote.limit B n+2) ≤ Nat.log 2 n/t :=
  h.many ht hs z.budget z.limit

omit h in
theorem horizon (v : Kit H) (hn : 0 < n)
    (h₀ : 0 < e) (hH : H < lg (lg n)) (ha : a < lg (lg n)) (hb : b < lg (lg n))
    (hm : lg (lg n) < m) : Remote.Horizon v m e a b n := by
  let i := max H (max e (max a b))
  have hi : i < lg (lg n) := by have := z.epoch;unfold i;omega
  have hx : 0 < i := by unfold i;omega
  refine ⟨by change i+1 < m;omega,?_⟩
  have hh : 0 < lg n := Nat.pos_of_ne_zero (by intro h;rw [h] at hi;simp [lg] at hi)
  have hk : 2^i < lg n := (Nat.pow_lt_pow_right (by decide) hi).trans_le (lg_lo hh)
  exact (v.place hx).2.le.trans ((Nat.pow_le_pow_right (by decide) hk).trans (lg_lo hn))

end Good
end
end Erdos1183.Tree.Compare.Clock


