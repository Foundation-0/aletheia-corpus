import Erdos1183.GrowthKnots
import Erdos1183.GrowthMeter

/-! The two simultaneous scales are the integer exponent of the prime
count and the linearly interpolated prime count. Both respect the
right endpoint of every dyadic interval. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}


def position (n x : ℕ) := (x-2^n)*delta n
def rankAt (n x : ℕ) := n+knot n+position n x/2^n
def valueAt (n x : ℕ) := 2^knot n * meter (2^n) (position n x)
def rank (x : ℕ) := rankAt (lg x) x
def mass (x : ℕ) := valueAt (lg x) x

theorem position_mono (n : ℕ) : Monotone (position n) :=
  fun _ _ h => Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h _)

theorem at_mono (n : ℕ) : Monotone (rankAt n) ∧ Monotone (valueAt n) :=
  ⟨fun _ _ h => Nat.add_le_add_left (Nat.div_le_div_right (position_mono n h)) _,
   fun _ _ h => Nat.mul_le_mul_left _ ((meter_mono (by positivity : 0 < 2^n)) (position_mono n h))⟩

theorem left (n : ℕ) :
    rankAt n (2^n) = n+knot n ∧ valueAt n (2^n) = 2^(n+knot n) := by
  simp [rankAt,valueAt,position,meter,pow_add,mul_comm]

theorem right (n : ℕ) :
    rankAt n (2^(n+1)) = n+1+knot (n+1) ∧
      valueAt n (2^(n+1)) = 2^(n+1+knot (n+1)) := by
  have he : position n (2^(n+1)) = 2^n*delta n := by
    rw [position,pow_succ,mul_two,Nat.add_sub_cancel]
  have hd : 0 < 2^n := by positivity
  rw [← delta_sum n,rankAt,valueAt,meter,he,Nat.mul_div_cancel_left _ hd,
    Nat.mul_mod_right,add_zero]
  exact ⟨rfl,by rw [pow_add,pow_add]; ac_rfl⟩

theorem ends (hl : 2^n ≤ x) (hr : x ≤ 2^(n+1)) :
    rank x = rankAt n x ∧ mass x = valueAt n x := by
  rcases hr.eq_or_lt with h|h
  · subst x
    have ht : lg (2^(n+1)) = n+1 := Nat.log_pow (by decide) _
    rw [rank,mass,ht,(right n).1,(right n).2,(left (n+1)).1,(left (n+1)).2]
    exact ⟨rfl,rfl⟩
  have ht := Nat.le_antisymm (lg_le h) (le_lg hl)
  rw [rank,mass,ht]
  exact ⟨rfl,rfl⟩

theorem adjacent (x : ℕ) :
    rank (x+1) = rankAt (lg x) (x+1) ∧ mass (x+1) = valueAt (lg x) (x+1) := by
  apply ends _ (lg_hi x)
  by_cases h : 0 < x
  · exact (lg_lo h).trans (Nat.le_succ _)
  simp [lg,show x = 0 by omega]

theorem rank_mono : Monotone rank := by
  apply monotone_nat_of_le_succ
  intro x
  rw [(adjacent x).1]
  exact (at_mono _).1 (Nat.le_succ _)

theorem mass_mono : Monotone mass := by
  apply monotone_nat_of_le_succ
  intro x
  rw [(adjacent x).2]
  exact (at_mono _).2 (Nat.le_succ _)

theorem mass_size (x : ℕ) : 2^rank x ≤ mass x ∧ mass x < 2^(rank x+1) := by
  have h := meter_size (by positivity : 0 < 2^lg x) (position (lg x) x)
  rw [mass,valueAt,rank,rankAt,add_assoc _ (_ / _) 1,
    pow_add (2:ℕ) (_ + knot (lg x)) (_ / _),pow_add (2:ℕ) (_ + knot (lg x)) (_ / _ + 1),
    pow_add (2:ℕ) (lg x) (knot (lg x))]
  constructor
  · exact le_trans (le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left _ h.1)
  · exact (Nat.mul_lt_mul_of_pos_left h.2 (by positivity)).trans_eq (by ac_rfl)

end
end Erdos1183.Growth
