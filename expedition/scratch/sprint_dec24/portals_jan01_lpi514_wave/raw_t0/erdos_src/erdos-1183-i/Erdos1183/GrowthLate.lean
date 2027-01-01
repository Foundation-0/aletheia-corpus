import Erdos1183.GrowthSchedule
import Erdos1183.CleanNominal

/-! Exact growth and length contract of the near-stage machine. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}

open Erdos1183.Near.Schedule


theorem rise (h : 2*(1024*(lg (start k)+1)) ≤ unit (start k))
    (hs : SmoothFrom (start k)) :
    mass (start (k+1)) ≤ 2*mass (start k) := by
  apply hs.short (start_mono.monotone (Nat.le_succ _))
  rw [start,Nat.add_sub_cancel_left]
  exact h

theorem doubling : ∀ᶠ i in atTop, mass i ≤ 2*budget i := by
  filter_upwards [base_large.eventually group_short,base_large.eventually smooth] with i h hs
  exact (mass_mono (next_strict i).le).trans (rise h hs)

theorem late : ∀ᶠ i in atTop, ∀ t ≥ i, budget t ≤ budget i * 2^(1+(t-i)/64) := by
  obtain ⟨u,hu⟩ := eventually_atTop.1 (group_short.and smooth)
  filter_upwards [base_large.eventually (eventually_ge_atTop u),eventually_gt_atTop 0] with i hi hp
  intro t ht
  have hg : index i ≤ index t := Nat.le_of_succ_le_succ (group_mono hp ht)
  have hh (k : ℕ) (h : index i ≤ k) : mass (start k) ≤ budget i*2^(k-index i) := by
    induction k,h using Nat.le_induction with
    | base => simp [budget,base]
    | succ k h ih =>
      have hk := hu _ (hi.trans (start_mono.monotone h))
      refine (rise hk.1 hk.2).trans ((Nat.mul_le_mul_left _ ih).trans_eq ?_)
      rw [show k+1-index i = k-index i+1 by omega,pow_succ]
      ring
  have hv : index t-index i ≤ 1+(t-i)/64 := by
    have hm := growth_bound hp ht
    have hd := digits_pos i
    have hc := Nat.mul_le_mul_left (group t-group i-1) (show 64 ≤ 1024*digits i by omega)
    have := hc.trans hm
    unfold group at *
    omega
  exact (hh _ hg).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hv))

theorem budget_strong (c d : ℕ) : ∀ᶠ i in atTop, c*(i+1)^d ≤ budget i := by
  filter_upwards [mass_strong (2*c) d,doubling] with i h ht
  rw [mul_assoc] at h
  omega

theorem budget_small : ∀ᶠ i in atTop, budget i ≤ 2^(i/4096) := by
  filter_upwards [rank_weak 4096 1,eventually_gt_atTop 0] with i h hi
  rw [pow_one] at h
  exact (mass_mono (base_le_self hi)).trans ((mass_size i).2.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem scale : ∀ᶠ i in atTop, ∀ J ≤ i, ∀ s : ℕ, 2^i ≤ 2*s → s ≤ 4*2^i →
    Scale J i s (budget i : ℝ) := by
  filter_upwards [budget_strong 4096 1,budget_small,eventually_gt_atTop 0,
    lg_large.eventually (eventually_ge_atTop 256)] with i hp hu hi hl
  intro J hJ s hs ht
  have h : 4096*i ≤ budget i := by rw [pow_one] at hp; omega
  exact ⟨⟨hi,hl⟩,hJ,by exact_mod_cast h,by exact_mod_cast hu,
    by exact_mod_cast hs,by exact_mod_cast ht⟩

end
end Erdos1183.Growth
