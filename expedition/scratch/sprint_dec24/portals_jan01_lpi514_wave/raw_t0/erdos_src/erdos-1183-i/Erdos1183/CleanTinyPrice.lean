import Erdos1183.CleanTinyBands

/-!
At the protected cutoff the exact digits distinguish every site
of the original n-window. Each later hit pays the cost of all the
sites in a padded piece, including the discarded remainder.
-/
namespace Erdos1183.World.Lid.Tiny
open Growth Growth.Time
open scoped Classical

variable {P : World} {n g d s j u : ℕ}

def start (j : ℕ) := 2^(32*j)
def fee (j : ℕ) := 2^(16*j)
def target (n : ℕ) := (lg (lg n)+1)^12

theorem cheap (hj : 100 ≤ j) : fee j+9 ≤ start j/2 := by
  have hu := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 16*j+5 ≤ 32*j by omega)
  rw [pow_add] at hu
  have hp : 1 ≤ 2^(16*j) := Nat.pow_pos (by decide)
  unfold fee start
  omega

namespace Plan
variable (h : Plan P n g d s j)
include h

theorem exposed (hu : start j ≤ u) : lg (lg n)+1 ≤ exacted u := by
  have hj := h.active
  have hh := P.large
  have hv : 32*j ≤ lg u := le_lg hu
  refine h.reaches.trans ?_
  rw [show 16*2^j = 2^(j+4) by rw [pow_add];ring,exacted]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem pay : 2*(2*pad j+1)*(target n+1) ≤ fee j := by
  have hj := h.active
  have hh := P.large
  have hp : 1 ≤ 2^j := Nat.pow_pos (by decide)
  have hm : 2*(2*pad j+1) ≤ 2^(j+5) := by rw [Time.pad,pow_add]; omega
  have hs : target n+1 ≤ 2^((j+4)*12+1) := by
    have he := Nat.pow_le_pow_left h.reaches 12
    have ht : 1 ≤ target n := Nat.pow_pos (by omega)
    rw [show 16*2^j = 2^(j+4) by rw [pow_add];ring,← pow_mul] at he
    rw [pow_succ]
    unfold target at *
    omega
  refine (Nat.mul_le_mul hm hs).trans ?_
  rw [← pow_add,fee]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Plan
end Erdos1183.World.Lid.Tiny
