import Erdos1183.History
import Erdos1183.Resample

/-! Comparison of products of independent history slabs. -/
namespace Erdos1183.Law
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
variable {ν : Type*} [DecidableEq ν] {Ω : Type*} [Fintype Ω]

variable {γ : ι → Type*} {s : Finset ι} {π : ∀ i, κ i → γ i}
    {p r : ∀ i, Law (κ i)} {c : ι → ℝ}
open Function

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] in
def observe (s : Finset ι) (π : ∀ i, κ i → γ i) (x : ∀ i, κ i) :
    ∀ i : s, γ i := fun i => π i (x i)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] in
theorem Sees.read {f : (∀ i, κ i) → ℝ} (h : Sees (observe s π) f) :
    Reads s f := by
  intro x y he
  apply h
  funext i
  exact congrArg (π i) (he i i.property)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] in
theorem Reads.sees {f : (∀ i, κ i) → ℝ} (h : Reads s f) :
    Sees (observe s (fun _ => id)) f := by
  intro x y he
  exact h x y fun i hi => congrFun he ⟨i,hi⟩

omit [Fintype ι] [∀ i, Fintype (κ i)] in
theorem Sees.section_query {f : (∀ i, κ i) → ℝ} (h : Sees (observe s π) f)
    (i : ι) (x : ∀ i, κ i) : Sees (π i) (fun a => f (update x i a)) := by
  intro a b he
  apply h
  funext j
  obtain ⟨j,hj⟩ := j
  by_cases e : j = i
  · subst j
    simpa [observe] using he
  · simp [observe,e]

theorem dominates_product
    (hs : ∀ i ∈ s, Dominates (p i) (r i) Set.univ (π i) (c i))
    (hc : ∀ i ∈ s, 0 ≤ c i) :
    Dominates (product p) (product r) Set.univ (observe s π) (∏ i ∈ s, c i) := by
  intro f hf hn
  rw [cut_univ]
  apply coordinate_query p r hf.read c hc
  intro i hi x
  simpa only [cut_univ] using hs i hi _ (hf.section_query i x) (fun _ => hn _)

theorem Controlled.dominates {A : Set (∀ i, κ i)} {μ : Law (∀ i, κ i)} {δ : ℝ}
    (h : Controlled μ A δ) (ha : 0 < μ.P A) (s : Finset ι) :
    Dominates (μ.cond ha) μ Set.univ (observe s (fun _ => id)) (Real.exp (δ*s.card)) := by
  intro f hf hn
  rw [cut_univ]
  exact h.query ha hf.read hn

theorem renew_cost {δ : ℝ} (hd : 0 ≤ δ) (hs : δ ≤ 1/2) :
    1 ≤ Real.exp (2*δ) * (1-δ) := by
  have h : 0 ≤ 1-δ := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*δ)) h)
  nlinarith

theorem Dominates.renew_exp {Ξ : Type*} [Fintype Ξ] {α β : Type*}
    {μ ρ : Law Ω} {A : Set Ω} {K T : Ω → Law Ξ}
    {π : Ω → α} {q : Ξ → β} {u v δ : ℝ}
    (h : Dominates μ ρ Set.univ π (Real.exp u))
    (ha : 1-δ ≤ μ.P A) (hd : 0 ≤ δ) (hs : δ ≤ 1/2)
    (ht : Stable T π q)
    (hn : ∀ x ∈ A, Dominates (K x) (T x) Set.univ q (Real.exp v)) :
    ∃ hA : 0 < μ.P A,
      Dominates ((μ.cond hA).step K) (ρ.step T) Set.univ
        (fun z => (π z.1, q z.2)) (Real.exp (u+v+2*δ)) := by
  have hA : 0 < μ.P A := by linarith
  refine ⟨hA, (h.renew (Real.exp_pos _).le hA ht hn).bound ?_⟩
  rw [div_le_iff₀ hA,Real.exp_add,Real.exp_add,mul_assoc]
  conv_lhs => rw [← mul_one (Real.exp u * Real.exp v)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (renew_cost hd hs).trans (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le)

end
end Erdos1183.Law
