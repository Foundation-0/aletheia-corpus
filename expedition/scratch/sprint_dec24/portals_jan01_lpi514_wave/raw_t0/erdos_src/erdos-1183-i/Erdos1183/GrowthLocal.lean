import Erdos1183.GrowthBase
import Erdos1183.GrowthGrid

/-! A relative price for an increment suitable for summing across
a group boundary. The unit is monotone even across dyadic steps. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}


def unit (x : ℕ) := 2^(99 * lg x / 100)

theorem unit_pos (x : ℕ) : 0 < unit x := by unfold unit; positivity

theorem unit_mono : Monotone unit := fun _ _ h =>
  Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.mul_le_mul_left _ (lg_mono h)))

theorem step_margin : ∀ᶠ n in atTop, (2*delta n)*2^(99*n/100) ≤ 2^n := by
  filter_upwards [step_upper,weak_base 100 100] with n h ht
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h)).trans ?_
  rw [← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem step_gain (hx : 0 < x) (hh : (2*delta (lg x))*unit x ≤ 2^lg x) :
    mass (x+1)*unit x ≤ mass x*unit x+mass x := by
  let n := lg x
  have hp : 0 < 2^n := by positivity
  have hl : delta n ≤ 2^n := by
    have := Nat.le_mul_of_pos_right (2*delta n) (unit_pos x)
    change (2*delta n)*unit x ≤ 2^n at hh
    omega
  have he : position n (x+1) = position n x + delta n := by
    rw [position,position,show x+1-2^n = x-2^n+1 by have : 2^n ≤ x := lg_lo hx; omega,
      add_mul,one_mul]
  have hm := meter_gain (x := position n x) (y := position n (x+1))
    hp (position_mono n (Nat.le_succ _)) (he.le.trans (Nat.add_le_add_left hl _))
  rw [he,Nat.add_sub_cancel_left] at hm
  have hh' : mass (x+1)*2^n ≤ mass x*(2^n+2*delta n) := by
    rw [(adjacent x).2,valueAt,mass,valueAt,mul_assoc,mul_assoc]
    rw [he]
    exact Nat.mul_le_mul_left _ hm
  apply Nat.le_of_mul_le_mul_right _ hp
  refine le_trans (le_of_eq (show _ = mass (x+1)*2^n*unit x from mul_right_comm ..)) ?_
  refine (Nat.mul_le_mul_right _ hh').trans ?_
  have h1 : mass x*(2*delta n*unit x) ≤ mass x*2^n := Nat.mul_le_mul_left _ hh
  linarith only [h1]

theorem small_growth : ∀ᶠ x in atTop, mass (x+1)*unit x ≤ mass x*unit x+mass x := by
  filter_upwards [eventually_gt_atTop 0,lg_large.eventually step_margin] with x hx hh
  exact step_gain hx hh

end
end Erdos1183.Growth
