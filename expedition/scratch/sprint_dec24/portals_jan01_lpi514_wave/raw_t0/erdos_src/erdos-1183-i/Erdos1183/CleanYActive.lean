import Erdos1183.CleanYRate
import Erdos1183.CleanYIndex

/-!
A common quantitative certificate for one remote group and epoch.
All conditions hold uniformly beyond a fixed threshold in A for
every finite horizon bounded by a fixed exponential.
-/
namespace Erdos1183.Near.Remote
open Finset Filter Growth Growth.Time Schedule
open scoped Classical
noncomputable section

variable {A J n i L : ℕ}

structure Active (A J n : ℕ) : Prop where
  large : 1024 ≤ A
  mature : 8 ≤ centre A
  room : ∀ i, A ≤ i → i ≤ 2*A → 5*centre A*i^8 ≤ budget i
  low : remoteStart A ≤ J
  clock : n+2 ≤ A^2
  margin : (lg J:ℝ)+8 ≤ remoteRate J
  power : ∀ i, A ≤ i → i ≤ 2*A →
    16777216*64*((n:ℝ)+1)*(n+2)*i*loadFactor i ≤ remoteRate J

theorem rate_margin : ∀ᶠ A in atTop, ∀ J, remoteStart A ≤ J → ∀ n ≤ 32*(lg J+1),
    ∀ i, A ≤ i → i ≤ 2*A →
      16777216*64*((n:ℝ)+1)*(n+2)*i*loadFactor i ≤ remoteRate J := by
  let C := 16777216*64*34*34*512
  filter_upwards [powerful C] with A h
  intro J hj n hn i hi ht
  have he : n+2 ≤ 34*(lg J+1) := by omega
  rw [remoteRate,le_div_iff₀ (by positivity)]
  exact_mod_cast (show
    16777216*64*(n+1)*(n+2)*i*loadFactor i*(512*(lg J+1)) ≤ J by
      refine le_trans ?_ (h i hi ht J hj)
      have h₁ := Nat.mul_le_mul_right (512*(lg J+1)) (Nat.mul_le_mul_right (loadFactor i)
        (Nat.mul_le_mul_right i (Nat.mul_le_mul
          (Nat.mul_le_mul_left (16777216*64) ((Nat.le_succ _).trans he)) he)))
      exact h₁.trans_eq (by unfold C; ring))

theorem center_room : ∀ᶠ A in atTop, 8 ≤ centre A ∧
    ∀ i, A ≤ i → i ≤ 2*A → 5*centre A*i^8 ≤ budget i := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp Levy.room
  filter_upwards [start_fits,eventually_ge_atTop k,
    rank_large.eventually (eventually_ge_atTop 8)] with A hs ha hr
  have hh : 4*A ≤ horizon A :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (rank (2*A)+1)^20)).trans hs
  refine ⟨Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 3 ≤
    19*rank (horizon A)/20 by have := hr.trans (rank_mono (horizon_ge A)); omega),?_⟩
  intro i hi ht
  exact hk i (ha.trans hi) _ (by omega) (horizon_increasing hi)

theorem active (C : ℕ) : ∀ᶠ A in atTop, ∀ J, remoteStart A ≤ J → J ≤ 2^(C*A) →
    ∀ n ≤ 32*(lg J+1), Active A J n := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp per_group
  filter_upwards [center_room,clock C,rate_margin,eventually_ge_atTop k,
    eventually_ge_atTop 1024] with A hr h hp hb ha
  intro J hj he n hn
  have hu : 3*A ≤ J := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (rank (2*A)+1)^20)).trans hj
  exact ⟨ha,hr.1,hr.2,hj,h _ he _ hn,hk J (by omega),hp _ hj _ hn⟩

namespace Active
variable (a : Active A J n)
include a

theorem rate : 8 ≤ remoteRate J :=
  (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans a.margin

theorem earlier (h : L ≤ horizon A) : charge A J ≤ Levy.charge L := by
  have hs : Levy.depth L ≤ centre A := Nat.pow_le_pow_right (by decide)
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ (rank_mono h)))
  rw [charge,Levy.charge,Real.exp_le_exp,neg_le_neg_iff,exponent]
  exact (Nat.cast_le.mpr hs).trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (by linarith only [a.rate]))

theorem ample : 8*remoteRate J ≤ exponent A J := by
  rw [exponent,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast a.mature) (rate_nn J)

theorem small : charge A J ≤ 1/2 := by
  rw [charge,Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  exact le_trans (by linarith only [a.rate,a.ample]) (Real.add_one_le_exp _)

end Active
end
end Erdos1183.Near.Remote
