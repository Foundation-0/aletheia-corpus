import Erdos1183.GrowthBounds
import Erdos1183.GrowthGap
import Erdos1183.CleanGroups

/-! The new-prime schedule samples the interpolant at group starts.
Height zero is a harmless dummy prefix. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}

open Erdos1183.Near.Schedule

def base (i : ℕ) := start (index i)
def budget (i : ℕ) := mass (base i)

def target : ℕ → ℕ
  | 0 => 0
  | g+1 => mass (start g)

def batch : ℕ → ℕ
  | 0 => 0
  | g+1 => target (g+1) - target g

theorem target_mono : Monotone target := by
  apply monotone_nat_of_le_succ
  intro g
  cases g with
  | zero => exact Nat.zero_le _
  | succ g => exact mass_mono (start_mono.monotone (Nat.le_succ g))

theorem total (g : ℕ) : ∑ i ∈ range (g+1), batch i = target g := by
  induction g with
  | zero => simp [batch,target]
  | succ g ih =>
    rw [sum_range_succ,ih,batch,Nat.add_sub_of_le (target_mono (Nat.le_succ g))]

theorem sampled (i : ℕ) : target (group i) = budget i := rfl

theorem base_pos (i : ℕ) : 0 < base i := (Nat.succ_pos _).trans_le (start_lb _)
theorem base_le_self (hi : 0 < i) : base i ≤ i := index_hits hi

theorem base_next (i : ℕ) : start (group i) = base i+1024*(lg (base i)+1) := by
  rw [group,start]; rfl

theorem base_close (i : ℕ) : i < base i+1024*(lg (base i)+1) := by
  rw [← base_next]; exact next_strict i

theorem base_large : Tendsto base atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (start b)] with i hi
  have h := past hi
  have hh := start_lb (index i)
  unfold base
  unfold group at h
  omega

theorem unit_large (c d : ℕ) : ∀ᶠ i in atTop, c*(lg i+1)^d ≤ unit i := by
  filter_upwards [lg_large.eventually (strong_base c d),
    lg_large.eventually (weak_base 100 0)] with i h hw
  refine h.trans (Nat.pow_le_pow_right (by decide) ?_)
  omega

theorem base_near : ∀ᶠ i in atTop, i ≤ 2*base i := by
  have hh : ∀ᶠ n in atTop, 1024*(lg n+1) ≤ n := by
    filter_upwards [lg_large.eventually (pow_small 1024 1),eventually_gt_atTop 0] with n hn hp
    rw [pow_one] at hn
    exact hn.trans (lg_lo hp)
  filter_upwards [base_large.eventually hh] with i h
  have := base_close i
  omega

theorem group_short : ∀ᶠ i in atTop, 2*(1024*(lg i+1)) ≤ unit i := by
  filter_upwards [unit_large 2048 1] with i h
  rw [pow_one] at h
  rw [← Nat.mul_assoc]
  exact h

end
end Erdos1183.Growth
