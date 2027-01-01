import Erdos1183.CleanWordPaid

/-!
Combine overlapping subclasses of next rows and compare the surviving
exponential saving to a threshold, a posterior cost, and an allowed
per-key pruning probability.
-/
namespace Erdos1183.Near.Schedule
open Finset
open scoped Classical
noncomputable section

variable {τ β : Type*} [Fintype τ] {w : τ → Price} {T : β → Finset τ}
    {A : Finset β} {u v c t fee : ℝ} {k : ℕ}

theorem Paid.cover {f : β → ℝ}
    (hc : ∀ j, w j = .zero ∨ ∃ a ∈ A, j ∈ T a)
    (hp : ∀ a ∈ A, Paid w (T a) (f a)) :
    ∑ j, (w j).upper ≤ ∑ a ∈ A, Real.exp (-(f a)) := by
  refine le_trans ?_ (sum_le_sum hp)
  have hnn : ∀ j a, 0 ≤ if j ∈ T a then (w j).upper else 0 :=
    fun j a => by split; exact (w j).upper_nn; exact le_rfl
  have he : ∀ a, ∑ j ∈ T a, (w j).upper =
      ∑ j, if j ∈ T a then (w j).upper else 0 := by
    intro a
    rw [← sum_filter]
    simp
  simp only [he]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rcases hc j with hz|⟨a,ha,hj⟩
  · simp [hz,Price.upper,Price.base]
  exact (ite_eq_left hj).symm.le.trans (single_le_sum (fun a _ => hnn j a) ha)

theorem Paid.uniform
    (hc : ∀ j, w j = .zero ∨ ∃ a ∈ A, j ∈ T a)
    (hn : (A.card:ℝ) ≤ Real.exp v) (hp : ∀ a ∈ A, Paid w (T a) (u+v)) :
    ∑ j, (w j).upper ≤ Real.exp (-u) := by
  refine (cover (f := fun _ => u+v) hc hp).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,show v + -(u+v) = -u by ring]

structure Funding (k : ℕ) (u v t fee : ℝ) : Prop where
  sufficient : ∃ a b : ℝ, Real.exp (-a) ≤ t ∧
    v + k*(a-u) ≤ -b ∧ Real.exp (-b) ≤ fee

theorem Funding.paid (h : Funding k u v t fee) : Real.exp v * (Real.exp (-u)/t)^k ≤ fee := by
  obtain ⟨a,b,ht,he,hb⟩ := h.sufficient
  have hh : Real.exp (-u)/t ≤ Real.exp (a-u) := by
    refine (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) ht).trans_eq ?_
    rw [← Real.exp_sub,show -u - -a = a-u by ring]
  refine le_trans ?_ ((Real.exp_le_exp.mpr he).trans hb)
  rw [Real.exp_add,Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (Real.exp_pos _).le ((Real.exp_pos _).le.trans ht)) hh k)
    (Real.exp_pos _).le

end
end Erdos1183.Near.Schedule
