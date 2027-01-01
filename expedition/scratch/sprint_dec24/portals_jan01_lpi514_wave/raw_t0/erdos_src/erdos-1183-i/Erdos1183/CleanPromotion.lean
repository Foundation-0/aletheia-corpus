import Erdos1183.CleanAtRise

/-!
An activation time can be named at a cost of at most the length of
the later interval. No disjointness of the covering events is needed.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

theorem weighted_cover {Ω β : Type*} [Fintype Ω] {μ : Law Ω} {T : Finset β}
    {f : Ω → ℝ} {B : Set Ω} {C : β → Set Ω} {u : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hu : 0 ≤ u)
    (hc : ∀ x ∈ B, ∃ j ∈ T, x ∈ C j)
    (hb : ∀ j ∈ T, (C j).Nonempty → μ.E (fun x => f x * ind (C j) x) ≤ u) :
    μ.E (fun x => f x * ind B x) ≤ T.card*u := by
  calc
    _ ≤ μ.E (fun x => ∑ j ∈ T, f x * ind (C j) x) := by
      apply μ.E_mono
      intro x
      have hn : ∀ j ∈ T, 0 ≤ f x * ind (C j) x :=
        fun j _ => mul_nonneg (hf x) (ind_nn _ _)
      by_cases hx : x ∈ B
      · obtain ⟨j,hj,hc'⟩ := hc x hx
        rw [ind_of_mem hx,← ind_of_mem hc']
        exact single_le_sum hn hj
      rw [ind_of_notMem hx,mul_zero]
      exact sum_nonneg hn
    _ ≤ ∑ _ ∈ T, u := by
      rw [μ.E_sum T (fun j x => f x * ind (C j) x)]
      apply sum_le_sum
      intro j hj
      rcases (C j).eq_empty_or_nonempty with he|he
      · simp [he,ind,cut,hu]
      exact hb j hj he
    _ = _ := by rw [sum_const,nsmul_eq_mul]

namespace Schedule.Event

variable {s : ℕ} {ι : Type*} [DecidableEq ι] {κ : ℕ → ℕ → Type*}
  {r : Event s ι κ} {bank : Bank ι} {old : Finset ι} {f : (ι → Bool) → ℝ}

def Promotion (r : Event s ι κ) (bank : Bank ι) (old : Finset ι) :=
  r.actual ∧ group r.i < r.h ∧
    ∀ d < r.age, (r.activated d).Nonempty → Nonempty (r.AtRise d bank old)

theorem Promotion.price [Fintype ι] (a : r.Promotion bank old)
    (hf : Reads (κ := fun _ => Bool) old f) (hn : ∀ x, 0 ≤ f x) :
    bank.law.E (fun x => f x * ind r.bad x) ≤
      (r.age:ℝ) * Real.exp (-extraLoss r.R r.i) * bank.law.E f := by
  have he := bank.law.E_nn hn
  rw [mul_assoc,← card_range r.age]
  refine weighted_cover (C := r.activated) hn (by positivity)
    (fun _ => r.activation a.1 a.2.1) ?_
  intro d hd hne
  obtain ⟨w⟩ := a.2.2 d (mem_range.mp hd) hne
  exact w.price a.1 (mem_range.mp hd) hne hf hn

end Schedule.Event
end
end Erdos1183.Near
