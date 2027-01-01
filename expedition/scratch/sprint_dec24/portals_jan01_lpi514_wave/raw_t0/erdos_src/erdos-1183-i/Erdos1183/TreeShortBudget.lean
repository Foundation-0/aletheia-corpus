import Erdos1183.TreeCompressed
import Erdos1183.TreeMixed

/-! The compressed list budget uses the original catalogue only
for separation. Its numerical tariff is measured on short names. -/

namespace Erdos1183.Tree.Catalogue
open Finset Address Defect Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {β γ κ Ω ι : Type} {B N : ℕ} {R : ℝ}
    {cat : Catalogue β κ Ω ι} {F : Profile B} {q : β → γ}
    {p : γ → ℝ} {cheap : Address → Finset γ}

def short (cat : Catalogue β κ Ω ι) (q : β → γ) : Catalogue γ Unit Ω Unit where
  tests r := (cat.tests r).image q
  kind := fun _ => ()
  types := fun _ => {()}
  grows := fun _ _ _ => Subset.refl _
  sites := fun _ => ∅
  reads := fun _ => ∅
  event := fun _ => ∅
  inside := fun _ _ _ => empty_subset _
  listed := fun _ _ _ => mem_singleton_self _

theorem short_menu (cat : Catalogue β κ Ω ι) (F : Profile B) (q : β → γ) :
    ((cat.short q).system F).toMenu = (cat.system F).toMenu.encode q := by
  have hd :
      (fun v => (children F v).biUnion (fun u => (cat.tests u).image q)) =
      (fun v => ((children F v).biUnion cat.tests).image q) := by
    funext v
    ext t
    constructor
    · intro h
      obtain ⟨u,hu,ht⟩ := mem_biUnion.mp h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨x,mem_biUnion.mpr ⟨u,hu,hx⟩,rfl⟩
    intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨u,hu,mem_image_of_mem _ hx⟩
  unfold system short Words.Menu.encode
  simp only [hd]

variable [Fintype Ω] {μ : Law Ω}

structure Priced (cat : Catalogue β κ Ω ι) (F : Profile B) (N : ℕ) (μ : Law Ω)
    (q : β → γ) (p : γ → ℝ) (cheap : Address → Finset γ) (R : ℝ) : Prop where
  funded : (cat.short q).Funded F p cheap
  lists : (cat.system F).Encoded μ q p
  roots : ∀ x ≤ N, ∀ n, 0 < n → n ≤ N+1 →
    (∑ b ∈ (cat.tests (root x n)).image q, p b) * n^(exponent B+4) ≤ R

theorem Priced.fixed (h : cat.Priced F N μ q p cheap R) :
    Fixed μ (rootCharge (cat.system F) (N+1) (exponent B) root) N (2*(R+1)) := by
  have hc := h.funded.costs
  rw [short_menu] at hc
  apply Budget.penalties
  intro θ x hx n hn hN
  refine le_trans (mul_le_mul_of_nonneg_right (h.lists.failure hc (N+1) (root x n)) ?_) ?_
  · positivity
  rw [add_mul]
  exact add_le_add (h.roots x hx n hn hN) (root_bill _ _ _ F.exponent_le)

end
end Erdos1183.Tree.Catalogue
