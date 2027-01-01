import Erdos1183.GrowthChannels
import Erdos1183.FastSkip

/-! A finite stabilized blacklist suffices even for the infinite
sequence of future prefixes. It depends only on the slot scale. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}

open Fast Slot

def seen (p : ℕ) :=
  if h : ∃ j, p ∣ (channels j).period then Nat.find h else 0

theorem seen_dvd (hp : p ∣ (channels i).period) : p ∣ (channels (seen p)).period := by
  have h : ∃ j, p ∣ (channels j).period := ⟨i,hp⟩
  rw [seen,dif_pos h]
  exact Nat.find_spec h

def stopAt (a : ℕ) := (range ((2*a^51)^2+1)).sup seen
def banned (a : ℕ) := ban a (channels (stopAt a)).period

theorem free_card (ha : 4 ≤ a) (hr : r ≤ a^51) : (banned a).card + r ≤ a^100 :=
  ban_margin (Fast.chain.reserve batch (stopAt a)).1 ha hr

theorem avoids {L w R : ℕ} [NeZero R] (ha : 4 ≤ a)
    (U : Data a m L w R (banned a)) (i : ℕ) :
    (radix U.prime).Coprime (channels i).period := by
  have hc := Fast.skip ha (valid (stopAt a)).positive U
  unfold radix at *
  apply Nat.coprime_prod_left_iff.mpr
  intro j hj
  apply (U.isPrime j).coprime_iff_not_dvd.mpr
  intro hd
  have ht := (U.narrow j).2
  have hu := U.qhigh
  have hv : a^98 ≤ a^102 := Nat.pow_le_pow_right (by omega) (by decide)
  have hp : U.prime j ≤ (2*a^51)^2 := by
    rw [mul_pow,← pow_mul]; norm_num; omega
  have he : seen (U.prime j) ≤ stopAt a :=
    Finset.le_sup (f := seen) (mem_range.mpr (Nat.lt_succ.mpr hp))
  exact (U.isPrime j).coprime_iff_not_dvd.mp (Nat.coprime_prod_left_iff.mp hc j hj)
    ((seen_dvd hd).trans (divides he))
end
end Erdos1183.Growth
