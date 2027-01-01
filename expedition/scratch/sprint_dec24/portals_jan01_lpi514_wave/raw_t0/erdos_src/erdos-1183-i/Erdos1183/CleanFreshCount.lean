import Erdos1183.CleanFew

/-!
The fresh contribution is summed over all activity classes with
no payment for their cardinality. Specifying the slow word may
also fix the location of the anchor and the branch index.
-/
namespace Erdos1183.Fast.Channel
open Finset Row
open scoped Classical
noncomputable section

variable {α β : Type*} {T : Finset α} {z : α → ℕ × ℕ} {f : α → β}
  {C : Channel} {k : C.Class} {s q : ℕ}

def inClass (C : Channel) (z : α → ℕ × ℕ) (T : Finset α) (k : C.Class) :=
  T.filter fun x => C.index (z x).2 = k

def OneAnchor (C : Channel) (s : ℕ) (z : α → ℕ × ℕ) (T : Finset α) :=
  (∃ i : Fin s, Fixed T (fun x => C.literal s (z x) i)) ∧
    Set.InjOn (fun x => C.literal s (z x)) ↑T

theorem Valid.one_anchor (h : C.Valid) (ha : C.OneAnchor s z T)
    (hs : ∀ x ∈ T, C.index (z x).2 = k) :
    (T.card:ℝ) ≤ C.anchorLoss s * C.A k := by
  obtain ⟨⟨i,hi⟩,he⟩ := ha
  have hh : C.Anchored i (T.image z) := by
    intro _ hx _ hy
    obtain ⟨x,hmx,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hmy,rfl⟩ := mem_image.mp hy
    exact hi x hmx y hmy
  have hk : ∀ u ∈ T.image z, C.index u.2 = k := by
    intro _ hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact hs x hx
  have hc := h.anchored k i _ hk hh
  rw [image_image] at hc
  change Set.InjOn (C.literal s ∘ z) ↑T at he
  rw [card_image_of_injOn he] at hc
  exact hc

theorem Valid.fresh_sum {γ : C.Class → Type*} {slow : ∀ k, α → γ k} (h : C.Valid) (hr : 16*C.batches ≤ C.primes)
    (hq : 64*q ≤ C.primes) (hq₀ : 0 < q)
    (D : C.Class → ℝ) (s B : C.Class → ℕ) (m : C.Class → ℝ) (w : α → ℝ)
    (budget : ∀ k, D k * C.U k ≤ (2:ℝ)^(s k) * 2^(q+1))
    (hn : ∀ k, 0 ≤ m k)
    (small : ∀ k, (B k:ℝ) * m k * C.anchorLoss (s k) ≤ (2:ℝ)^(3*q) * D k)
    (hf : ∀ k, Few (C.inClass z T k) (slow k) (B k))
    (ha : ∀ k, ∀ S ⊆ C.inClass z T k, Fixed S (slow k) → S.Nonempty → C.OneAnchor (s k) z S)
    (hw : ∀ k, ∀ x ∈ C.inClass z T k, w x ≤ m k * (1/2:ℝ)^(s k)) :
    ∑ x ∈ T, w x ≤ (1/2:ℝ)^(3*q) := by
  let cost := fun k => ∑ x ∈ C.inClass z T k, w x
  have hc : ∑ k, cost k = ∑ x ∈ T, w x :=
    sum_fiberwise_of_maps_to (fun x _ => mem_univ (C.index (z x).2)) w
  rw [← hc]
  apply h.collect hr hq hq₀ D s cost budget
  intro k
  have hm : 0 ≤ m k * (1/2:ℝ)^(s k) := mul_nonneg (hn _) (by positivity)
  have hs : 0 ≤ (C.anchorLoss (s k):ℝ) * C.A k := mul_nonneg (by positivity) (h.A_nn _)
  have he : cost k ≤ (B k:ℝ) * (C.anchorLoss (s k)*C.A k*(m k * (1/2:ℝ)^(s k))) := by
    refine (hf k).charged_sum w (mul_nonneg hs hm) ?_
    intro S hS hfix
    rcases S.eq_empty_or_nonempty with rfl|hpos
    · simpa using mul_nonneg hs hm
    have hc' := h.one_anchor (k := k) (ha k S hS hfix hpos)
      (fun _ hx => (mem_filter.mp (hS hx)).2)
    refine (sum_le_sum (fun x hx => hw k x (hS hx))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc' hm
  refine he.trans ?_
  calc
    _ = (B k:ℝ) * m k * C.anchorLoss (s k) * (C.A k * (1/2:ℝ)^(s k)) := by ring
    _ ≤ (2:ℝ)^(3*q)*D k * (C.A k * (1/2:ℝ)^(s k)) :=
      mul_le_mul_of_nonneg_right (small k) (mul_nonneg (h.A_nn _) (by positivity))
    _ = _ := by ring

end
end Erdos1183.Fast.Channel
