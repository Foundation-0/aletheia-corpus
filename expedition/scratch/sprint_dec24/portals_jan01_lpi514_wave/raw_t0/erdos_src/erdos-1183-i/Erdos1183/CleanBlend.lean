import Erdos1183.CleanSlabAnchor

/-!
Two families on the same product may use different mechanisms to
certify loads. The anchor-shortage family pays per whole slab.
The witness family pays only for the individual thinning entries.
-/
namespace Erdos1183.Near.Stage
open Finset Law
open scoped Classical
noncomputable section

variable {τ σ ι : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (κ i)] {δ : ℝ}

def blend (r : Stage τ ι κ) (w : Stage σ ι κ) : Stage (τ ⊕ σ) ι κ where
  law := r.law
  scope := Sum.elim r.scope w.scope
  bad := Sum.elim r.bad w.bad
  reads j := by cases j with
    | inl j => exact r.reads j
    | inr j => exact w.reads j

variable [Fintype τ] [Fintype σ] {r : Stage τ ι κ} {w : Stage σ ι κ}

theorem blend_load (he : r.law = w.law)
    (h₁ : Load univ r.scope r.price (δ/8))
    (h₂ : Load univ w.scope w.price (δ/8)) :
    Load univ (r.blend w).scope (r.blend w).price (δ/4) := by
  intro i
  have hu := h₁ i
  have hv := h₂ i
  rw [sum_filter] at hu hv
  rw [sum_filter,Fintype.sum_sum_type]
  have hw (j : σ) : (r.blend w).price (.inr j) = w.price j := by
    change (product r.law).P (w.bad j) = (product w.law).P (w.bad j)
    rw [he]
  simp only [hw]
  exact (add_le_add hu hv).trans_eq (by ring)

theorem blend_within (he : r.law = w.law)
    (hr : ∀ j, (r.scope j).Nonempty ∧ δ*(r.scope j).card ≤ 1/2)
    (hw : ∀ j, (w.scope j).Nonempty ∧ δ*(w.scope j).card ≤ 1/2)
    (h₁ : Load univ r.scope r.price (δ/8))
    (h₂ : Load univ w.scope w.price (δ/8)) :
    (r.blend w).within δ := by
  refine ⟨?_,blend_load he h₁ h₂⟩
  rintro (j|j)
  · exact hr _
  exact hw _

end
end Erdos1183.Near.Stage
