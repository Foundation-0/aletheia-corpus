import Erdos1183.TimeBoundary
import Erdos1183.TimeTests

/-! One footprint for each band, growing faster than every constant
multiple of the band but within even its earliest assignment slab. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Time

def border (i : ℕ) := i*(lg i+2)
def pad (i : ℕ) := 4*2^i

theorem border_mono : Monotone border := fun _ _ h =>
  Nat.mul_le_mul h (Nat.add_le_add_right (lg_mono h) _)

theorem border_gt (hi : 0 < i) : i < border i :=
  (show i < i*2 by omega).trans_le (Nat.mul_le_mul_left _ (by omega : 2 ≤ lg i+2))

theorem border_large (c : ℕ) : ∀ᶠ i in atTop, c*i ≤ border i := by
  filter_upwards [lg_large.eventually (eventually_ge_atTop c)] with i h
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (by omega : c ≤ lg i+2)

theorem within_slab :
    ∀ᶠ J in atTop, ∀ i < assign J, border i ≤ slab J := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((rank_dilate 2 32 1).and (rank_weak 2 1))
  filter_upwards [eventually_ge_atTop k] with J h
  intro i hi
  let x := J+J/10
  obtain ⟨hd,hu⟩ := hk x (by unfold x;omega)
  have hr := hd (2*J) (by unfold x;omega)
  rw [pow_one] at hu hr
  have ht : lg i ≤ rank x/16 := by
    refine lg_le (lt_of_lt_of_le hi ?_)
    exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have he : lg i+2 ≤ 2^(lg x+1) := (show lg i+2 ≤ x by omega).trans (lg_hi x).le
  apply (Nat.mul_le_mul hi.le he).trans
  unfold assign slab front
  rw [← pow_add]
  exact le_trans (Nat.pow_le_pow_right (by decide)
    (by unfold x at *;omega : rank (J+J/10)/16+(lg (J+J/10)+1) ≤ rank (2*J)/16))
    (Nat.le_add_right _ _)

theorem late_signs : ∀ᶠ J in atTop, ∀ i < nextEpoch J, ∀ j ≥ assign J,
    i+2 ≤ back j := by
  filter_upwards [eventually_ge_atTop 100] with J h
  intro i hi j hj
  have hh := next_small h
  have hp : 0 < j := (show 0 < assign J from Nat.pow_pos (by decide)).trans_le hj
  have ht := mt (assigned (x := J+J/10) hp).mpr (not_lt_of_ge hj)
  omega

theorem pad_price : ∀ᶠ i in atTop, Bits (pad i) (envelope i) := by
  filter_upwards [envelope_large 2 1] with i h
  rw [pow_one] at h
  exact (length_bits (show pad i ≤ 4*2^i from le_rfl)).mono (by omega)
end Time
end
end Erdos1183.Growth
