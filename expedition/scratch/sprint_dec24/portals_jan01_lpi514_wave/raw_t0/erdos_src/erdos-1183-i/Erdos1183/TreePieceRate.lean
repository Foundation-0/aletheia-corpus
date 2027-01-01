import Erdos1183.TreePieceNames

/-! Arithmetic for the AP and square witness counts. -/

namespace Erdos1183.Tree.Pieces
open Finset Growth Terminal Erdos1183.Tree.Dyadic Compare.Clock
open scoped Classical BigOperators
noncomputable section

variable {a B g d n m i : ℕ}

def quota (B n : ℕ) := quoteRate (power B n)

structure Room (a B n : ℕ) : Prop where
  big : 2^16 ≤ idx n+1
  cap : 64 ≤ B
  size : B ≤ idx n+1
  floor : a ≤ idx n+1
  pos : 0 < a
  gaps : a ≤ lg n

theorem quota_bits (hr : Room a B n) :
    quota B n+2 ≤ 2^15*(idx n+1)^6 := by
  have hh := Nat.mul_le_mul_right ((idx n+1)^5)
    (show B+1 ≤ 2*(idx n+1) by have := hr.size;omega)
  rw [mul_assoc,← pow_succ'] at hh
  change _ ≤ 2*(idx n+1)^6 at hh
  have hp : 0 < (idx n+1)^6 := Nat.pow_pos (Nat.succ_pos _)
  unfold quota quoteRate rate power exponent
  omega

theorem Room.rows (hr : Room a B n) (hg : lg n / a ≤ g) :
    (lg n+1)*quota B n + ((lg n+1)+(lg n+1)) ≤ g*(idx n+1)^12 := by
  have hg' : 1 ≤ g := ((Nat.le_div_iff_mul_le hr.pos).mpr
    (show 1*a ≤ lg n by simpa using hr.gaps)).trans hg
  have hh := units_low hr.pos (lg n)
  have hm : lg n+1 ≤ (idx n+1)*(2*g) :=
    hh.trans (Nat.mul_le_mul hr.floor (by unfold Dyadic.units;omega))
  rw [← Nat.mul_two,← Nat.mul_add]
  refine (Nat.mul_le_mul hm (quota_bits hr)).trans ?_
  have hx : 2^16*(idx n+1)^7 ≤ (idx n+1)^12 := by
    refine (Nat.mul_le_mul_right _ hr.big).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left g hx)

theorem Room.small (hr : Room a B n) (hc : 64*a ≤ m)
    (hd : 0 < d) (he : d < 2^(lg n/m)) : 32*(lg d+1) ≤ lg n / a := by
  have hl : lg d < lg n/m := Nat.log_lt_of_lt_pow hd.ne' he
  apply (Nat.le_div_iff_mul_le hr.pos).mpr
  refine le_trans ?_ (Nat.div_mul_le_self (lg n) m)
  rw [Nat.mul_comm 32, Nat.mul_assoc]
  exact Nat.mul_le_mul hl ((Nat.mul_le_mul_right a (by decide : 32 ≤ 64)).trans hc)

theorem Room.long (hr : Room a B n) (hd : d < n) : 32*(lg d+1) ≤ B*lg n := by
  have ht := lg_mono hd.le
  have hm := hr.pos.trans_le hr.gaps
  exact le_trans (by omega : 32*(lg d+1) ≤ 64*lg n) (Nat.mul_le_mul_right _ hr.cap)


theorem Room.squares (hr : Room a B n) :
    (lg n+1)*quota B n + (lg n+1)*(1+(Rect.side (idx n+1)+Rect.side (idx n+1))) ≤
      Rect.cost (idx n+1) := by
  let t := idx n+1
  have hb : 2^16 ≤ t := hr.big
  have ht : 64*t ≤ t^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have hh : Bits (lg n+1) t := lg_hi _
  have hm : Bits (quota B n) (t^2/4) :=
    (((Bits.refl 15).mul ((Bits.nat t).pow 6)).sub
      ((Nat.le_add_right _ 2).trans (quota_bits hr))).mono (by omega)
  have hh' : Bits (Rect.side t+Rect.side t) (t^2/4+1) :=
    (Bits.refl _).add (Bits.refl _)
  have hl := hh.mul (((Bits.one _).add hh').add (hm.mono (by omega : _ ≤ t^2/4+1+1)))
  rw [← Nat.mul_add,Nat.add_comm (quota B n)]
  refine (Nat.le_div_iff_mul_le (show 0 < Rect.width t from Nat.pow_pos (by decide))).mpr ?_
  rw [show Rect.side t*Rect.side t=2^(t^2/4+t^2/4) by rw [pow_add];rfl]
  exact (hl.mul (Bits.refl (t^2/16))).mono (by omega)

end
end Erdos1183.Tree.Pieces


