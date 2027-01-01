import Erdos1183.CleanSheet

/-!
An ordered-list budget with the actual conditional probabilities, one
independent current table per list position, exterior comparison, and
concrete row evidence. The exterior law may vary from list to list.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

variable {ι α Y τ Ω K Ξ β : Type*} {κ : ℕ → ℕ → Type*}
    [∀ t h, Fintype (κ t h)] [Fintype ι] [DecidableEq ι]
    [DecidableEq α] [Fintype Y] [Fintype τ] [Fintype Ω]
    [Fintype K] [DecidableEq K] [Fintype Ξ]
    {μ ρ : Law Ω} {p t u c b : ℝ} {hp : p ∈ Set.Icc (0:ℝ) 1}
    {test : τ → Ω → Test K} {π : Ω → β}
    {k : ℕ} {q : List τ → τ → Price}

theorem sheet_budget (hc : 0 ≤ c) (hb : 0 ≤ b) (hcap : c * (b/t)^k ≤ u)
    (hs : ∀ h : List τ, h.length < k → ∑ j, listPrice q h j ≤ b)
    (compare : ∀ h : List τ, h.length = k →
      ∃ (ν : Law Ξ) (S : Ξ → Sheet κ ι α Y q h),
        μ.E (replicas hp test h) ≤ c * ν.E (fun ξ => (S ξ).value)) :
    Budget μ hp test t u := by
  refine ⟨k,c,b,listPrice q,hc,hb,hcap,fun h j => (q h j).upper_nn,hs,?_⟩
  intro h hh
  obtain ⟨ν,S,hc'⟩ := compare h hh
  refine hc'.trans (mul_le_mul_of_nonneg_left ?_ hc)
  exact (ν.E_mono (fun ξ => (S ξ).price)).trans_eq (ν.E_const _)

theorem compare_support {f g : Ω → ℝ} (hd : Dominates μ ρ Set.univ π c)
    (h : ∀ x, 0 < μ.mass x → f x ≤ g x)
    (hr : Sees π g) (hn : ∀ x, 0 ≤ g x) : μ.E f ≤ c * ρ.E g := by
  have he := hd _ hr hn
  rw [cut_univ] at he
  refine le_trans ?_ he
  apply sum_le_sum
  intro x _
  rcases (μ.nonneg x).eq_or_lt with hz|hp
  · simp [← hz]
  exact mul_le_mul_of_nonneg_left (h x hp) hp.le

theorem budget_from_readings (hc : 0 ≤ c) (hb : 0 ≤ b) (hcap : c * (b/t)^k ≤ u)
    (hs : ∀ h : List τ, h.length < k → ∑ j, listPrice q h j ≤ b)
    (expose : ∀ h : List τ, h.length = k →
      ∃ (ν : Law Ξ) (S : Ξ → Sheet κ ι α Y q h) (ρ : Law Ω) (π : Ω → β) (g : Ω → ℝ),
        Dominates μ ρ Set.univ π c ∧ (∀ x, 0 < μ.mass x → replicas hp test h x ≤ g x) ∧
        Sees π g ∧ (∀ x, 0 ≤ g x) ∧ ρ.E g ≤ ν.E (fun ξ => (S ξ).value)) :
    Budget μ hp test t u := by
  refine sheet_budget (κ := κ) (ι := ι) (α := α) (Y := Y) (Ξ := Ξ) hc hb hcap hs ?_
  intro h hh
  obtain ⟨ν,S,ρ,π,g,hd,he,hr,hn,hb⟩ := expose h hh
  exact ⟨ν,S,(compare_support hd he hr hn).trans (mul_le_mul_of_nonneg_left hb hc)⟩

end
end Erdos1183.Near.Schedule
