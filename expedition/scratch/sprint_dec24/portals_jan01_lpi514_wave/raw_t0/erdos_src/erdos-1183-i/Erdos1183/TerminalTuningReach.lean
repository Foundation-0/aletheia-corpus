import Erdos1183.TerminalTuningLimit
import Erdos1183.TimeOpen

/-! The W key at an exposed epoch supplies every fixed power of
the slow angular budget, uniformly over the chosen horizon. -/

namespace Erdos1183.Terminal.Run.Recipe.Tuning
open Growth Growth.Design Growth.Time Filter
open scoped Classical
noncomputable section

theorem order_margin (k : ℕ) :
    ∀ᶠ i in atTop, ∀ e, lg i ≤ 3*lg e → order i/2+k ≤ order e := by
  filter_upwards [order_large.eventually (eventually_ge_atTop (4*k))] with i hi
  intro e he
  have h := Nat.pow_le_pow_left
    (show 4*(order i/2+k) ≤ 3*order i by omega) 4
  rw [mul_pow,mul_pow] at h
  change _ ≤ quart (lg e)
  apply root.mpr
  have hm : order i^4 ≤ lg i := quart_lo _
  linarith only [h,he,hm,Nat.zero_le (lg e)]

theorem exponent_margin (k : ℕ) :
    ∀ᶠ i in atTop, ∀ e, lg i ≤ 3*lg e → k+k*powerIndex i ≤ scaleLog e := by
  filter_upwards [order_margin (k+6)] with i hi
  intro e he
  have hr := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (hi e he)).trans (rank_lower e)
  change 2^(order i/2+(k+6)) ≤ _ at hr
  rw [pow_add _ _ (k+6),pow_add] at hr
  have h0 := Nat.mul_le_mul_left (powerIndex i)
    (Nat.mul_le_mul_right (2^6) (show k+1 ≤ 2^k from Nat.lt_two_pow_self))
  have hp : 0 < powerIndex i := Nat.pow_pos (by decide)
  have hh := h0.trans hr
  rw [← mul_assoc,mul_comm (powerIndex i),add_mul,one_mul] at hh
  have hx : lg e ≤ rank e := (Nat.le_add_right _ _).trans (rank_pair e).1
  have hm := Nat.le_mul_of_pos_right k hp
  unfold scaleLog
  omega

theorem reach (k : ℕ) :
    ∀ᶠ i in atTop, ∀ e, lg i ≤ 3*lg e → Reach e ((2^(spend i))^k) := by
  filter_upwards [exponent_margin (k*128+64)] with i hi
  intro e he
  rw [← pow_mul]
  apply Bits.mono (Bits.refl _)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 128)).mpr
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=k*128)).le).trans ?_
  rw [spend,parameter,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  linarith only [hi e he,Nat.zero_le (k*128*powerIndex i)]

theorem exact_band (C D : ℕ) :
    ∀ᶠ i in atTop, ∀ J, i ≤ 2*J → J ≤ i →
      C ≤ exacted J ∧ exacted J+D ≤ i ∧ lg i ≤ 3*lg (exacted J) := by
  filter_upwards [lg_large.eventually (eventually_ge_atTop (3*C+12)),
    eventually_ge_atTop (2*D),eventually_gt_atTop 0] with i hi hd hp
  intro J hj hl
  have hh : lg i ≤ lg J+1 :=
    lg_le (hj.trans_lt (by rw [pow_succ'];exact Nat.mul_lt_mul_of_pos_left (lg_hi J) (by decide)))
  have hx : lg (exacted J) = 4*lg J/5 := Nat.log_pow (by decide) _
  have ht : 2*exacted J ≤ i := by
    have hm := lg_mono hl
    rw [exacted,← pow_succ']
    exact (Nat.pow_le_pow_right (by decide) (by omega : 4*lg J/5+1 ≤ lg i)).trans (lg_lo hp)
  have hb : C ≤ 2^(4*lg J/5) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨hb,by omega,by omega⟩

theorem exact_reach (k : ℕ) :
    ∀ᶠ i in atTop, ∀ J, i ≤ 2*J → J ≤ i → Reach (exacted J) ((2^(spend i))^k) := by
  filter_upwards [reach k,exact_band 0 0] with i hi ht
  exact fun J hj hl => hi _ (ht J hj hl).2.2

end
end Erdos1183.Terminal.Run.Recipe.Tuning
