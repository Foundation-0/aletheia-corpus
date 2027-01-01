import Erdos1183.GrowthBasics

/-!
Accelerate the shortest step sizes alone. Uniformly over all
larger steps the multiplier is one, so a linear fraction of
logarithmic length is enough.
-/
namespace Erdos1183.World.Lid.Tiny
open Growth Filter
open scoped Classical

variable {A B n g d m i : ℕ}

def speed (n : ℕ) := 2^(lg (lg n)/4)

structure Room (A B n : ℕ) : Prop where
  positive : 0 < lg n
  index : 2^(B+1)+1 ≤ lg (lg n)/4
  cheap : 8*A ≤ speed n

theorem ready (A B : ℕ) : ∀ᶠ n in atTop, Room A B n := by
  have h := lg_large.comp lg_large
  filter_upwards [lg_large.eventually (eventually_ge_atTop 1),
    h.eventually (eventually_ge_atTop (4*(2^(B+1)+1+8*A)))] with n hv hi
  change 4*(2^(B+1)+1+8*A) ≤ lg (lg n) at hi
  have hp : 0 < 2^B := by positivity
  exact ⟨hv,by omega,(show 8*A ≤ lg (lg n)/4 by omega).trans Nat.lt_two_pow_self.le⟩

theorem speed_fourth (hr : Room A B n) : speed n ^ 4 ≤ lg n := by
  rw [speed,← pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (Nat.div_mul_le_self _ _)).trans (lg_lo hr.positive)

theorem boost (hr : Room A B n) (ha : 0 < A) (hg : lg n / A ≤ g)
    (hd : 0 < d) (hu : d ≤ n) (hh : 32*(lg d+1) ≤ g) :
    ∃ s : ℕ, 0 < s ∧ speed n ≤ s*d ∧ s*d ≤ n ∧ s*(8*lg (s*d)+1) ≤ g+1 := by
  rcases le_total (speed n) d with h|h
  · refine ⟨1,by decide,by simpa only [one_mul] using h,by simpa only [one_mul] using hu,?_⟩
    rw [one_mul,one_mul]
    omega
  let r := speed n
  have hp : 0 < r := Nat.pow_pos (by decide)
  have hd' : r*d ≤ r^2 := by rw [sq];exact Nat.mul_le_mul_left _ h
  have hs : r^4 ≤ lg n := speed_fourth hr
  have hm : r*d ≤ n := hd'.trans ((Nat.pow_le_pow_right hp (by decide : 2 ≤ 4)).trans
    (hs.trans (Nat.log_le_self ..)))
  refine ⟨r,hp,Nat.le_mul_of_pos_right _ hd,hm,?_⟩
  refine le_trans ?_ (hg.trans (Nat.le_succ _))
  apply (Nat.le_div_iff_mul_le ha).mpr
  have hl : lg (r*d)+1 ≤ r^2 := (Nat.log_lt_self 2
    (Nat.mul_pos hp hd).ne').trans_le hd'
  calc
    _ ≤ r*(8*r^2)*A := Nat.mul_le_mul_right A (Nat.mul_le_mul_left r (by omega))
    _ = (8*A)*r^3 := by ring
    _ ≤ r*r^3 := Nat.mul_le_mul_right _ hr.cheap
    _ = r^4 := by ring
    _ ≤ _ := hs

end Erdos1183.World.Lid.Tiny
