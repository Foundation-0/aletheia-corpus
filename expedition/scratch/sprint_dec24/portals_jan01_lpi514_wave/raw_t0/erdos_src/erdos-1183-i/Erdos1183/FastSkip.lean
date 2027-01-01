import Erdos1183.FastReserve
import Erdos1183.SlotChoice

/-! Only a tiny part of an arbitrary late fast period has to be
excluded when selecting a slow slot, independent of the endpoint. -/
namespace Erdos1183.Fast
open Finset
open scoped Classical
noncomputable section

variable {a b c p q r n t u v i j k : ℕ} {S T : Finset ℕ}


def ban (a n : ℕ) := n.primeFactors.filter fun p => p ≤ (2*a^51)^2

theorem ban_size (h : Sparse n.primeFactors) (a : ℕ) :
    (ban a n).card ≤ 2*a^51 := h _

theorem ban_margin (h : Sparse n.primeFactors) (ha : 4 ≤ a) (hr : r ≤ a^51) :
    (ban a n).card + r ≤ a^100 := by
  refine ((Nat.add_le_add (ban_size h a) hr).trans ?_)
  calc
    2*a^51+a^51 ≤ a*a^51 := by
      have h1 : 4*a^51 ≤ a*a^51 := Nat.mul_le_mul_right _ ha
      omega
    _ = a^52 := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

open Slot
variable {m L w R : ℕ} [NeZero R]

theorem skip (ha : 4 ≤ a) (hn : 0 < n) (U : Data a m L w R (ban a n)) :
    (radix U.prime).Coprime n := by
  unfold radix
  apply Nat.coprime_prod_left_iff.mpr
  intro i _
  apply (U.isPrime i).coprime_iff_not_dvd.mpr
  intro hd
  apply U.skip i
  apply mem_filter.mpr
  refine ⟨Nat.mem_primeFactors.mpr ⟨U.isPrime i,hd,hn.ne'⟩,?_⟩
  have ht := (U.narrow i).2
  have hu := U.qhigh
  have hv : a^98 ≤ a^102 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [mul_pow,← pow_mul]
  norm_num
  omega

end
end Erdos1183.Fast
