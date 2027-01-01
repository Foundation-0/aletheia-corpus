import Erdos1183.GrowthPoint
import Erdos1183.GrowthStable

/-! Assignment at an exclusive cutoff. The least observed height is
an exact inverse in the order sense, including at powers of two. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Time

def front (x : ℕ) := 2^(rank x/16)
def back (i : ℕ) := point (16*(lg i+1))

def nextEpoch (J : ℕ) := J+(J+19)/20
def assign (J : ℕ) := front (J+J/10)
def slab (J : ℕ) := front (2*J)+10
def exacted (J : ℕ) := 2^(4*lg J/5)
def moment (t : ℕ) := 2^(32*slab t)
def horizon (i : ℕ) := i*(rank i+1)^30

theorem front_mono : Monotone front := fun _ _ h =>
  Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (rank_mono h))

theorem back_mono : Monotone back := fun _ _ h =>
  point_mono (Nat.mul_le_mul_left _ (Nat.add_le_add_right (lg_mono h) _))

theorem back_large : Tendsto back atTop atTop := by
  apply point_large.comp
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [lg_large.eventually (eventually_ge_atTop k)] with i hi
  exact le_trans hi (by change lg i ≤ 16*(lg i+1); omega)

theorem back_rank : ∀ᶠ i in atTop, rank (back i) = 16*(lg i+1) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 reached
  filter_upwards [lg_large.eventually (eventually_ge_atTop k)] with i h
  exact hk _ (by omega : k ≤ 16*(lg i+1))

theorem assigned (hi : 0 < i) : i < front x ↔ back i ≤ x := by
  rw [← not_lt (a := x) (b := back i),back,point_iff,not_lt]
  constructor
  · intro h
    have he := Nat.log_lt_of_lt_pow hi.ne' h
    change lg i < rank x/16 at he
    omega
  · intro h
    exact (lg_hi i).trans_le (Nat.pow_le_pow_right (by decide) (by omega : lg i+1 ≤ rank x/16))

theorem front_big (c d : ℕ) : ∀ᶠ x in atTop, c*(x+1)^d ≤ front x := by
  filter_upwards [rank_strong (16*(c+d)) 1] with x h
  rw [pow_one] at h
  refine (Nat.mul_le_mul (Nat.lt_two_pow_self (n := c)).le (Nat.pow_le_pow_left (lg_hi x) d)).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr
  linarith only [h,Nat.zero_le (c*lg x)]

theorem front_large : Tendsto front atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  simpa using front_big k 0

theorem later (hi : 0 < i) (h : assign j ≤ i) : j+j/10 < back i :=
  lt_of_not_ge fun he => h.not_gt ((assigned hi).mpr he)
end Time
end
end Erdos1183.Growth
