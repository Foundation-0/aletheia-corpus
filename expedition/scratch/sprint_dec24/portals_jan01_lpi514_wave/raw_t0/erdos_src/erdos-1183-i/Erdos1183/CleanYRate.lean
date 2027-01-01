import Erdos1183.CleanYReach

/-!
All remote groups use a common Bernoulli probability, spending at
most J/128 of the logarithmic density. The independent final thinning
pins still satisfy the direct early-witness price.
-/
namespace Erdos1183.Near.Remote
open Finset Filter Growth Growth.Time Schedule
open scoped Classical
noncomputable section

variable {J A m i n : ℕ}

theorem rate_nn (J : ℕ) : 0 ≤ remoteRate J := by unfold remoteRate; positivity

def thinning (J m : ℕ) := Zrate J / (nominal (remoteRate J))^m

theorem thinning_pos (J m : ℕ) : 0 < thinning J m :=
  div_pos (Zrate_pos J) (pow_pos (Real.exp_pos _) _)

theorem assembled (J m : ℕ) :
    thinning J m * (nominal (remoteRate J))^m = Zrate J :=
  div_mul_cancel₀ _ (pow_ne_zero _ (Real.exp_pos _).ne')

theorem group_cost (hm : m ≤ lg J+1) : (m:ℝ)*(4*remoteRate J) ≤ J/128 := by
  have h : (m:ℝ) ≤ lg J+1 := by exact_mod_cast hm
  refine (mul_le_mul_of_nonneg_right h
    (mul_nonneg (by norm_num) (rate_nn J))).trans_eq ?_
  unfold remoteRate
  field_simp
  ring

theorem thinning_small (hJ : 4 ≤ J) (hm : m ≤ lg J+1) :
    thinning J m ≤ nominal (witnessRate J) := by
  have hh : Zrate J ≤ Real.exp (-(J:ℝ)/4) := by
    have he : (J:ℝ)/4 ≤ ((4*J/5:ℕ):ℝ)/2 := by
      have h : (J:ℝ) ≤ 2*((4*J/5:ℕ):ℝ) := by exact_mod_cast
        (show J ≤ 2*(4*J/5) by omega)
      linarith only [h]
    rw [Zrate,neg_div,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) ((Real.exp_le_exp.mpr he).trans (exp_bits _))
  refine (div_le_div_of_nonneg_right hh
    (pow_nonneg (Real.exp_pos _).le m : 0 ≤ (nominal (remoteRate J))^m)).trans ?_
  rw [nominal,← Real.exp_nat_mul,← Real.exp_sub,Real.exp_le_exp,witnessRate]
  linarith only [group_cost hm,Nat.cast_nonneg (α := ℝ) J]

theorem thinning_valid (hJ : 4 ≤ J) (hm : m ≤ lg J+1) :
    thinning J m ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(thinning_pos J m).le,(thinning_small hJ hm).trans
    (valid (by unfold witnessRate; positivity : 0 ≤ witnessRate J)).2⟩

theorem per_group : ∀ᶠ J in atTop, (lg J:ℝ)+8 ≤ remoteRate J := by
  filter_upwards [lg_large.eventually (pow_small 4096 2),eventually_gt_atTop 0] with J hj hp
  have h : 4096*((lg J:ℝ)+1)^2 ≤ J := by exact_mod_cast hj.trans (lg_lo hp)
  unfold remoteRate
  rw [le_div_iff₀ (by positivity)]
  linarith only [h,Nat.cast_nonneg (α := ℝ) (lg J),sq_nonneg (lg J:ℝ)]

end
end Erdos1183.Near.Remote
