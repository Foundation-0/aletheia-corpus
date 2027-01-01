import Erdos1183.CleanSurvive

/-!
An old-Y comparison needs an upper bound only for products choosing
at most one epoch per site. It does not require independence of old Y
across epochs or even across sites. The unused constant term is free.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {Ω α β : Type*} [Fintype Ω] {μ : Law Ω} {I : Finset α}
    {ts : α → Finset β} {X : α → β → Ω → ℝ} {price : α → β → ℝ}
    {f : Ω → ℝ} {c : ℝ}

def Joint (μ : Law Ω) (f : Ω → ℝ) (c : ℝ) (I : Finset α) (ts : α → Finset β)
    (X : α → β → Ω → ℝ) (price : α → β → ℝ) : Prop :=
  ∀ J ⊆ I, ∀ sel : α → β, (∀ i ∈ J, sel i ∈ ts i) →
    μ.E (fun x => f x * ∏ i ∈ J, X i (sel i) x) ≤ c * ∏ i ∈ J, price i (sel i)

theorem Joint.mono (h : Joint μ f c I ts X price) {S : Finset α} (hs : S ⊆ I) :
    Joint μ f c S ts X price := fun J hj => h J (Subset.trans hj hs)

variable [DecidableEq α]

theorem Joint.extend {i : α} {t : β} (h : Joint μ f c (insert i I) ts X price)
    (hi : i ∉ I) (ht : t ∈ ts i) :
    Joint μ (fun x => f x * X i t x) (c * price i t) I ts X price := by
  intro J hj sel hsel
  let s := Function.update sel i t
  have hne : ∀ j ∈ J, j ≠ i := fun _ hx e => hi (e ▸ hj hx)
  have he : ∀ j ∈ J, s j = sel j := fun _ hx => Function.update_of_ne (hne _ hx) _ _
  have hs : s i = t := Function.update_self .. 
  have hh : ∀ j ∈ insert i J, s j ∈ ts j := by
    intro j h
    rcases mem_insert.mp h with rfl|hx
    · rwa [hs]
    · rw [he j hx]
      exact hsel j hx
  have hz := h _ (insert_subset_insert i hj) s hh
  have h₁ : ∀ x, (∏ j ∈ J, X j (s j) x) = ∏ j ∈ J, X j (sel j) x := by
    intro x
    exact prod_congr rfl (fun j hj => by rw [he j hj])
  have h₂ : (∏ j ∈ J, price j (s j)) = ∏ j ∈ J, price j (sel j) :=
    prod_congr rfl (fun j hj => by rw [he j hj])
  have hno : i ∉ J := fun hx => hi (hj hx)
  simpa only [prod_insert hno,h₁,h₂,hs,mul_assoc] using hz

theorem Joint.expand [Nonempty β] (h : Joint μ f c I ts X price) :
    μ.E (fun x => f x * ∏ i ∈ I, (1 + ∑ t ∈ ts i, X i t x)) ≤
      c * ∏ i ∈ I, (1 + ∑ t ∈ ts i, price i t) := by
  induction I using Finset.induction_on generalizing f c with
  | empty =>
    obtain ⟨b⟩ := ‹Nonempty β›
    simpa using h ∅ Subset.rfl (fun _ => b) (by simp)
  | @insert i I hi ih =>
    let F := fun x => ∏ j ∈ I, (1 + ∑ t ∈ ts j, X j t x)
    let C := ∏ j ∈ I, (1 + ∑ t ∈ ts j, price j t)
    have h₀ : μ.E (fun x => f x * F x) ≤ c * C := ih (h.mono (subset_insert i I))
    have h₁ : ∀ t ∈ ts i, μ.E (fun x => (f x * X i t x) * F x) ≤
        (c * price i t) * C := fun _ ht => ih (h.extend hi ht)
    have he : (fun x => f x * ∏ j ∈ insert i I, (1 + ∑ t ∈ ts j, X j t x)) =
        fun x => f x * F x + ∑ t ∈ ts i, (f x * X i t x) * F x := by
      funext x
      rw [prod_insert hi,← sum_mul,← mul_sum]
      change f x * ((1+_) * F x) = _
      ring
    rw [he,Law.E_add,μ.E_sum (ts i) (fun t x => f x * X i t x * F x)]
    refine (add_le_add h₀ (sum_le_sum h₁)).trans_eq ?_
    rw [prod_insert hi,← sum_mul,← mul_sum]
    change c * C + _ = c * ((1+_) * C)
    ring

end
end Erdos1183.Near
