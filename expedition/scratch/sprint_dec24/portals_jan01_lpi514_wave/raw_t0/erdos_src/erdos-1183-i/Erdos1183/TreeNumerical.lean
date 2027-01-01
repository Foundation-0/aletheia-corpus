import Erdos1183.TreeRange
import Erdos1183.TreeDesign
import Erdos1183.GrowthBook

/-! Finite, slot-only choices for the projection allowance. The
available family size grows as 2^(stretch/64). The larger scalar
credit also pays possible deficits in a primary row. The optional
cap leaves room for two extra rounding units. -/

namespace Erdos1183.Tree.Remote
open Finset Slot Erdos1183.Angle Growth Growth.Design Word Terminal.Giant
open scoped Classical BigOperators
noncomputable section

variable {c i H : ℕ}

def credit (i : ℕ) := 2^(320*stretch i)
def denominator (i : ℕ) := 2^(321*stretch i)

theorem denom_pos (i : ℕ) : 0 < denominator i := Nat.pow_pos (by decide)
theorem credit_le (i : ℕ) : mag i ≤ credit i :=
  Nat.pow_le_pow_right (by decide) (show leash i ≤ 320*stretch i by unfold leash;omega)

def roomCap (i : ℕ) := mag i/8

theorem room_bits (i : ℕ) : Bits (roomCap i) (leash i) := (mag_bound i).div 8

theorem room_reach (w : Space i) : 4*(roomCap i+1+1) ≤ mag i := by
  have h : 16 ≤ mag i :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show 4 ≤ leash i by have := w.expand;have := w.index;unfold leash;omega)
  unfold roomCap
  omega

theorem load_room (w : Space i) :
    load (mag i) (roomCap i) (mag i) (denominator i) ≤ scaleY i * size i := by
  have hs : Bits 144 8 := by unfold Bits;decide
  have h₁ := (hs.mul (Bits.refl (321*stretch i))).mul
    (((mag_bound i).mul (room_bits i).succ.succ).pow 2)
  have h₂ := (((Bits.nat 2).mul (mag_bound i)).succ).mul (mag_bound i).succ
  have h₃ := (h₁.mul h₂).mul (mag_bound i)
  unfold scaleY seed size
  rw [← pow_mul,← pow_mul,← pow_add]
  exact h₃.mono (by have := w.stretch_big;unfold leash;omega)

theorem reserve_bits (w : Space i) (hc : c ≤ i) :
    Bits (Remote.reserve c i) (4*leash i) := by
  have h₁ := ((Bits.nat 16).mul (Bits.nat c)).mul (Bits.refl i).succ
  exact h₁.succ.succ.mono (by have := w.expand;have := w.index;unfold leash;omega)

theorem rate_room (w : Space i) (hc : c ≤ i) :
    990*credit i*(mag i*(roomCap i+2))*(3*(roomCap i+1)+10)*(Remote.reserve c i)^2 ≤ denominator i := by
  have h₁ := ((show Bits 990 10 by unfold Bits;decide).mul (Bits.refl (320*stretch i))).mul
    ((mag_bound i).mul (room_bits i).succ.succ)
  have h₂ := ((Bits.nat 3).mul (room_bits i).succ).add
    ((show Bits 10 4 by unfold Bits;decide).mono (by omega))
  exact ((h₁.mul h₂).mul ((reserve_bits w hc).pow 2)).mono
    (by have := w.stretch_big;unfold leash;omega)

theorem bill_room (w : Space i) (hc : c ≤ i) :
    bill (roomCap i) (mag i) (denominator i) (credit i) * (Remote.reserve c i:ℝ)^2 ≤ 1 := by
  have hs : 0 < (denominator i:ℝ) := Nat.cast_pos.mpr (denom_pos i)
  unfold bill Network.factor
  rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hs,one_mul]
  exact_mod_cast rate_room w hc


theorem price_room (w : Space i) (U : Datum i) :
    load (mag i) (roomCap i) (mag i) (denominator i) * scaleY i * U.B (size i) ≤ radix U.prime := by
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (load_room w))).trans ?_
  refine le_trans ?_ (w.broad_payment U)
  exact le_of_eq (by ring)

variable (v : Kit H)

theorem short_place (hi : v.book.P i ≠ 1) :
    Threshold.cutoff (openChannel v hi) ≤ (openChannel v hi).D^16 := by
  have hs := (v.hidden_iff i).mp hi
  have hp := v.place (by have := (v.large i hs.1).index;omega : 0 < i)
  have hq := ((v.radix_cost i).mono ((v.small _ hs.1).trans (Nat.div_le_self _ 4))).le
  have hu := Threshold.upper (openChannel v hi)
  rw [(open_reads v hi).radix_eq] at hu
  apply hu.trans
  refine (Nat.mul_le_mul_left _ (hq.trans hp.1)).trans ?_
  change v.book.D i * v.book.D i ≤ (v.book.D i)^16
  rw [← sq]
  exact Nat.pow_le_pow_right (openChannel v hi).pos (by decide)

theorem band_place (hi : v.book.P i ≠ 1) :
    2^(2^i) ≤ Threshold.cutoff (openChannel v hi) ∧
    Threshold.cutoff (openChannel v hi) ≤ (2^(2^i+1))^16 := by
  have hp := v.place (by have := (v.large i ((v.hidden_iff _).mp hi).1).index;omega : 0 < i)
  exact ⟨hp.1.trans (Threshold.lower (openChannel v hi)),
    (short_place v hi).trans (Nat.pow_le_pow_left hp.2.le _)⟩

end
end Erdos1183.Tree.Remote



