import Erdos1183.CleanScheduleCost
import Erdos1183.TimeHigh

/-!
Concrete cost and failure allowance at an ordinary gate. The
per-entry reading cost has exponent 2^(19 rank / 20). The much
smaller per-key pruning allowance pays for every legal entry of a
whole assignment slab.
-/
namespace Erdos1183.Near.Schedule.Levy
open Finset Filter Erdos1183.Growth Erdos1183.Growth.Time
open scoped Classical
noncomputable section

variable {i t Q n : ℕ}

def depth (t : ℕ) := 2^(19*rank t/20)
def charge (t : ℕ) := Real.exp (-(depth t:ℝ))
def prune (t : ℕ) := Real.exp (-(moment t:ℝ))
def net (t : ℕ) := 4*(depth t:ℝ)
def seed (t : ℕ) := (moment t:ℝ)*depth t

theorem covers (t : ℕ) : envelope t ≤ depth t :=
  Nat.pow_le_pow_right (by decide) (by omega : rank t/4 ≤ 19*rank t/20)

theorem enough (c d : ℕ) : ∀ᶠ t in atTop, c*(t+1)^d ≤ depth t :=
  (envelope_large c d).mono (fun _ h => h.trans (covers _))

theorem two (n : ℕ) : (2:ℝ)^n ≤ Real.exp n := by
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  refine (pow_le_pow_left₀ (by norm_num) he n).trans_eq ?_
  rw [← Real.exp_nat_mul,mul_one]

theorem balance (h : n+t ≤ Q) :
    (2:ℝ)^n * Real.exp (-(Q:ℝ)) ≤ Real.exp (-(t:ℝ)) := by
  refine (mul_le_mul_of_nonneg_right (two n) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ht : (n:ℝ)+t ≤ Q := by exact_mod_cast h
  linarith only [ht]

theorem small : ∀ᶠ t in atTop, ∀ n ≤ 2*t, charge t * (4*2^n) ≤ 1/2 := by
  filter_upwards [enough 4 1] with t ht
  intro n hn
  rw [pow_one] at ht
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm (charge _),
    mul_right_comm _ (charge t),show (4:ℝ)*2^n*2 = 2^(n+3) by rw [pow_add]; ring,
    charge,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
  exact (two _).trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr (by omega)))

theorem present : ∀ᶠ t in atTop,
    Funding (moment t) (net t) (seed t + Round.Atlas.overhead t (moment t))
      (charge t/4) (prune t) := by
  filter_upwards [enough 8 2] with t ht
  have hq : 0 < moment t := by unfold moment; positivity
  have hq' : (1:ℝ) ≤ moment t := by exact_mod_cast hq
  have hd : 2*((t:ℝ)+2)^2 ≤ depth t := by
    exact_mod_cast (show 2*(t+2)^2 ≤ depth t by nlinarith only [ht,Nat.zero_le t])
  have hc : 3 ≤ (depth t:ℝ) := by nlinarith only [hd,Nat.cast_nonneg (α := ℝ) t]
  refine ⟨⟨(depth t:ℝ)+2,moment t,?_,?_,le_rfl⟩⟩
  · have hh : (4:ℝ) ≤ Real.exp 2 := by convert two 2 using 1; norm_num
    rw [neg_add,Real.exp_add,Real.exp_neg 2,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hh
  unfold seed Round.Atlas.overhead net
  have hh := mul_le_mul_of_nonneg_left (show (moment t:ℝ)+1 ≤ 2*moment t by
    linarith only [hq']) (sq_nonneg ((t:ℝ)+2))
  linarith only [hh,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (moment t)),
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (moment t))]

end
end Erdos1183.Near.Schedule.Levy
