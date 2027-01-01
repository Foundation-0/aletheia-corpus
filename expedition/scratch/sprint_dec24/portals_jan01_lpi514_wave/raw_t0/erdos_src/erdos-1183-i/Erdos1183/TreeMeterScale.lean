import Erdos1183.TreeMeterPay
import Erdos1183.TreeCoverRange
import Erdos1183.TreeOffsetCharge

/-! Concrete prices for the measured angular panel. The slot index
absorbs both rounding costs and the sum over all eligible channels. -/

namespace Erdos1183.Tree.Sweep
open Finset Filter Terminal.Giant Growth Growth.Design Remote Word
open scoped Classical BigOperators
noncomputable section

variable {c i j H : ℕ} {v : Kit H}

def small (i : ℕ) := 2^(leash i/64)
def cash (i : ℕ) := 2^(leash i/3)
def denom (i : ℕ) := 2^(3*leash i/4)

def Safe (i : ℕ) := 256*(i+1) ≤ leash i

theorem safe_large : ∀ᶠ i in atTop, Safe i := by
  filter_upwards [stretch_large (64*256) 1] with i h
  rw [pow_one] at h
  unfold Safe leash
  omega

def first : ℕ := (eventually_atTop.1 safe_large).choose

theorem safe (hi : first ≤ i) : Safe i :=
  (eventually_atTop.1 safe_large).choose_spec i hi

theorem small_bits (i : ℕ) : Bits (small i) (leash i/64) := Bits.refl _

theorem charge_room (h : Safe i) : 4*(small i+1+1+2*small i) ≤ mag i := by
  have hi := (small_bits i).succ.succ
  have hh := (Bits.nat 2).mul (small_bits i)
  refine ((Bits.nat 4).mul (hi.add (hh.mono (by omega)))).mono ?_
  unfold Safe at h
  omega

theorem cash_margin (h : Safe i) : 128*denom i*(small i+1) ≤ mag i := by
  have hs : Bits 128 7 := by unfold Bits;decide
  refine ((hs.mul (Bits.refl (3*leash i/4))).mul (small_bits i).succ).mono ?_
  unfold Safe at h
  omega

theorem density (h : Safe i) (hc : c ≤ i) :
    990*cash i*(small i*(small i+2))*(small i*(small i+2))*
      (3*(small i+1)+10)*(Remote.reserve c i)^2 ≤ denom i := by
  have h₀ : Bits (Remote.reserve c i) (20*(i+1)) := reserve_large hc
  have h₁ := (show Bits 990 10 by unfold Bits;decide).mul (Bits.refl (leash i/3))
  have h₂ := (small_bits i).mul (small_bits i).succ.succ
  have h₃ := ((Bits.nat 3).mul (small_bits i).succ).add
    ((show Bits 10 4 by unfold Bits;decide).mono (by omega))
  refine ((((h₁.mul h₂).mul h₂).mul h₃).mul (h₀.pow 2)).mono ?_
  unfold Safe at h
  omega

variable (v)

def fixed (hi : v.book.P i ≠ 1) (hs : Safe i) : Meter (openChannel v hi) where
  J := small i
  Z := denom i
  a := cash i
  cash := by
    refine of_threshold _ (Nat.pow_pos (by decide)) ?_ ?_
    · exact_mod_cast cash_margin hs
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast charge_room hs) (Int.natCast_nonneg _)
  span := short_place v hi

theorem bill (hi : v.book.P i ≠ 1) (hs : Safe i) (hc : c ≤ i) :
    (fixed v hi hs).bill * (Remote.reserve c i:ℝ)^2 ≤ 1 := by
  have hh : 0 < (denom i:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  change 990*(cash i:ℝ)*(↑(small i*(small i+2):ℕ):ℝ)*
    ((↑(small i*(small i+2):ℕ):ℝ)/denom i)*(↑(3*(small i+1)+10:ℕ):ℝ)*
      (Remote.reserve c i:ℝ)^2 ≤ 1
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hh,one_mul]
  exact_mod_cast density hs hc

end
end Erdos1183.Tree.Sweep

