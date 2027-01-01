import Erdos1183.Bits
import Erdos1183.GrowthChannels
import Erdos1183.CleanFew

/-! Arithmetic fast-reading losses. Only a literal step class without
interpolation has to pay for the full period. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}

open Erdos1183.Near.Schedule

open Fast

theorem word_bits (h : Bits n b) (k : ℕ) :
    Bits (wordBudget n k) ((b+(b*k+(k+b*k))+1)*k) :=
  ((h.mul ((h.pow k).mul ((Bits.nat k).mul (h.pow k)))).succ).pow k

theorem anchor_bits (h : Bits n b) : Bits (anchorBudget n) (64*(b+1)) :=
  ((word_bits h 4).mul (word_bits h 2)).mono (by omega)

theorem interp_bits (h : Bits n b) (k : ℕ) :
    Bits (interpBudget n k) (b*k*k*k) := ((h.pow k).pow k).pow k

theorem five_bits (h : Bits n b) : Bits (fiveBudget n) (320*(b+1)) :=
  (((anchor_bits h).mul ((interp_bits h 5).pow 2)).mul (Bits.nat 3)).mono (by omega)

theorem freq_bits (h : Bits n b) : Bits (106*frequencyBudget n) (256*(b+1)) :=
  ((Bits.nat 106).mul ((word_bits h 4).mul (interp_bits h 4))).mono (by omega)

theorem length_bits (hn : n ≤ 4*2^i) : Bits n (i+2) := by
  unfold Bits
  rw [pow_add,mul_comm]
  exact hn

def fastFee (i : ℕ) := 320*(i+3)*(i+2)

theorem fast_small (hi : 0 < i) (hl : l ≤ group i+1) (hn : n ≤ 4*2^i) :
    Bits ((channels l).anchorLoss n) (fastFee i) ∧
    Bits ((channels l).fiveLoss n) (fastFee i) ∧
    Bits ((channels l).massLoss n) (fastFee i) := by
  have he : (channels l).batches ≤ i+2 := by rw [batches]; have := group_le hi; omega
  have hh := length_bits hn
  have ha := (anchor_bits hh).mono (show 64*(i+2+1) ≤ 320*(i+3) by omega)
  have hf := (freq_bits hh).mono (show 256*(i+2+1) ≤ 320*(i+3) by omega)
  exact ⟨ha.pow_le he,(five_bits hh).pow_le he,hf.pow_le he⟩

theorem class_bits (j : ℕ) :
    Bits (Fintype.card (channels j).Class) (2*(j+1)+target j) := by
  have ht := (valid j).classes
  rw [batches,primes] at ht
  exact ((((show Bits 3 2 by unfold Bits; decide).pow _).mul (Bits.refl _))).sub ht

theorem coarse_bits : ∀ᶠ i in atTop,
    Bits (channels (group i)).coarseLoss (3*width i) := by
  filter_upwards [period,batch_ratio] with i hp hh
  change Bits (channels (group i)).period (width i) at hp
  have hc : Bits (Fintype.card (channels (group i)).Class) (width i) := by
    apply (class_bits _).mono
    rw [batches,sampled_primes] at hh
    rw [sampled]
    have hu : 2*budget i ≤ width i :=
      Nat.mul_le_mul_right _ (show 2 ≤ 8192*(rank i+2) by omega)
    omega
  exact ((hp.mul hp).mul hc).mono (by omega)
end
end Erdos1183.Growth
