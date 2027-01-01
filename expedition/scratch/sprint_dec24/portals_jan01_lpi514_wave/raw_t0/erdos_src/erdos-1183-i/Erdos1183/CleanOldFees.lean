import Erdos1183.CleanEventActual
import Erdos1183.CleanAverage

/-!
Each fresh site of a literal tuple is charged once. The numerical
comparison addresses the actual late interval, allowing any old-hit
inflation up to the activating height.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

structure Fees (α Y : Type*) where
  times : α → Finset ℕ
  hit : α → ℕ → Set Y
  weight : α → ℕ → ℝ
  mass : α → ℕ → ℝ
  weight_nn : ∀ i, ∀ t ∈ times i, 0 ≤ weight i t
  mass_nn : ∀ i, ∀ t ∈ times i, 0 ≤ mass i t

namespace Fees
variable {α Y : Type*} (b : Fees α Y)

def actual (y : Y) (i : α) := 1 + ∑ t ∈ b.times i, b.weight i t * ind (b.hit i t) y
def total (i : α) := ∑ t ∈ b.times i, b.weight i t * b.mass i t
def average (i : α) := Real.exp (b.total i)

theorem nn (y : Y) (i : α) : 0 ≤ b.actual y i :=
  add_nonneg zero_le_one (sum_nonneg fun t ht =>
    mul_nonneg (b.weight_nn i t ht) (ind_nn _ _))

theorem positive (i : α) : 0 ≤ b.average i := (Real.exp_pos _).le

end Fees

namespace Event.Actual
variable {s : ℕ} {ι α Y : Type*} [DecidableEq ι] [DecidableEq α]
  {κ : ℕ → ℕ → Type*} {r : Event s ι κ} {bank : Bank ι} {old : Finset ι}
  {a : r.Actual bank old} {y : Y} {b : Fees α Y} {S : Finset α}

structure Allocated (a : r.Actual bank old) (b : Fees α Y) (y : Y) (S : Finset α) where
  key : Fin s → α
  exactSites : S = (univ \ a.sign.stale).image key
  one : Set.InjOn key ↑(univ \ a.sign.stale)
  times : ∀ j ∉ a.sign.stale, b.times (key j) = r.times
  hit : ∀ j ∉ a.sign.stale, ∀ t ∈ r.times, a.openY j t → y ∈ b.hit (key j) t
  weight : ∀ j ∉ a.sign.stale, ∀ t ∈ r.times,
    (∏ k ∈ a.path j t, (bank k).1) ≤ b.weight (key j) t
  combined : ∀ j ∉ a.sign.stale, ∀ t ∈ r.times,
    b.weight (key j) t * b.mass (key j) t ≤
      r.i * density (r.A t) t (group r.i)
  rate : ∀ t ∈ r.times, 0 ≤ r.A t
  growth : ∀ t ∈ r.times, r.A t ≤ r.R * 2^(1+(t-r.i)/64)

namespace Allocated
variable (v : a.Allocated b y S)
include v

theorem paid : a.residual ≤ ∏ i ∈ S, b.actual y i := by
  rw [v.exactSites,prod_image v.one]
  refine prod_le_prod₀ (fun j _ => add_nonneg zero_le_one (a.fee_nn j)) ?_
  intro j hj
  have he := (mem_sdiff.mp hj).2
  rw [Fees.actual,v.times j he]
  refine add_le_add le_rfl (sum_le_sum ?_)
  intro t ht
  split
  · next hh =>
    rw [ind_of_mem (v.hit j he t ht hh),mul_one]
    exact v.weight j he t ht
  exact mul_nonneg (b.weight_nn _ _ (by rw [v.times j he]; exact ht)) (ind_nn _ _)

theorem point {k : α} (hk : k ∈ S) :
    b.total k ≤ r.i * (∑ t ∈ r.times, density (r.A t) t (group r.i)) := by
  rw [v.exactSites] at hk
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
  have he := (mem_sdiff.mp hj).2
  rw [Fees.total,v.times j he,mul_sum]
  exact sum_le_sum (v.combined j he)

theorem small : ∏ i ∈ S, b.average i ≤ Real.exp (r.R/256) := by
  have hc : (S.card:ℝ) ≤ s := by
    rw [v.exactSites]
    exact Nat.cast_le.mpr (card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin _)))
  have ht := r.scale.late_total r.times r.A (fun _ => group r.i)
    (fun _ h => (mem_Ioc.mp h).1) (fun _ h => (mem_Ioc.mp h).2.trans r.upper)
    (fun _ _ => le_rfl) v.rate v.growth
  have hi : 0 < (r.i:ℝ) := by exact_mod_cast r.scale.large.1
  have hn : 0 ≤ ∑ t ∈ r.times, density (r.A t) t (group r.i) := by
    refine sum_nonneg fun t h => ?_
    have hu := (mem_Ioc.mp h).1
    have h₀ := v.rate t h
    exact (show 0 ≤ finalRate (r.A t) t by unfold finalRate; positivity).trans
      (final_le (r.scale.large.sixteen.trans (by omega)) h₀ _)
  unfold Fees.average
  rw [← Real.exp_sum,Real.exp_le_exp]
  refine (sum_le_sum (fun _ h => v.point h)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (mul_nonneg hi.le hn)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left ht hi.le).trans_eq ?_
  unfold R
  field_simp

end Allocated
end Event.Actual
end
end Erdos1183.Near.Schedule
