import Erdos1183.CleanLevy

/-!
All relevant earlier rows pay the same incidence exponent at a
fixed later gate, including the partition loss. The fast-letter
price fits the log moment available for the slab.
-/
namespace Erdos1183.Near.Schedule.Levy
open Finset Filter Erdos1183.Growth Erdos1183.Growth.Time
open scoped Classical
noncomputable section

theorem room : ∀ᶠ i in atTop, ∀ t, i ≤ t → t ≤ horizon i →
    5*depth t*i^8 ≤ budget i := by
  filter_upwards [rank_stable 30 100,rank_strong 512 1,budget_base] with i hr hi hb
  rw [pow_one] at hi
  intro t ht hu
  have hv := hr t ht hu
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  refine le_trans ?_ hb
  rw [← mul_assoc,← mul_assoc]
  refine (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (by decide : (2:ℕ)*5 ≤ 2^4))
    (Nat.pow_le_pow_left (lg_hi i).le 8)).trans ?_
  rw [depth,← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem slack : ∀ᶠ i in atTop, ∀ t, i ≤ t → t ≤ horizon i →
    net t + (((t+1)^6:ℕ):ℝ) ≤ saving i := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (enough 1 6)
  filter_upwards [room,eventually_gt_atTop 0,eventually_ge_atTop k] with i hr hi hb
  intro t ht hu
  have he := hk t (hb.trans ht)
  rw [one_mul] at he
  have hh : 5*(depth t:ℝ)*(i:ℝ)^8 ≤ (budget i:ℝ) := by exact_mod_cast hr t ht hu
  refine (le_div_iff₀ (by positivity : (0:ℝ) < (i:ℝ)^8)).mpr ?_
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hh
  unfold net
  linarith only [show (((t+1)^6:ℕ):ℝ) ≤ depth t from Nat.cast_le.mpr he]

theorem short : ∀ᶠ t in atTop, width t ≤ 2^t ∧ depth t ≤ 2^t := by
  filter_upwards [rank_weak 32 1,eventually_gt_atTop 0] with t ht hp
  rw [pow_one] at ht
  refine ⟨?_,Nat.pow_le_pow_right (by decide) (by omega : 19*rank t/20 ≤ t)⟩
  refine (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := rank t+2)).le)
    (budget_upper hp)).trans ?_
  rw [show (8192:ℕ) = 2^13 by decide,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem sizes : ∀ᶠ t in atTop, ∀ l ≤ group t, ∀ b ≤ slab t,
    (channels l).period ≤ 2^(2^t) ∧ 2^b+1+2^t+depth t ≤ moment t := by
  filter_upwards [short,period,front_big 1 1] with t hs hp hm
  intro l hl b hb
  refine ⟨(Nat.le_of_dvd (valid _).positive (divides hl)).trans
    (hp.trans (Nat.pow_le_pow_right (by decide) hs.1)),?_⟩
  have hu : t ≤ slab t := by
    have hv := front_mono (show t ≤ 2*t by omega)
    rw [pow_one,one_mul] at hm
    unfold slab
    omega
  have hu' := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hu
  have hb' := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hb
  have hv : 0 < slab t := by unfold slab; omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) (by omega : slab t+2 ≤ 32*slab t))
  rw [pow_add]
  have := Nat.pow_pos (n := slab t) (by decide : 0 < (2:ℕ))
  omega

end
end Erdos1183.Near.Schedule.Levy
