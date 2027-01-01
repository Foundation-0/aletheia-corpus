import Erdos1183.Track
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-! A finite counting calculus for successively conditioned observations. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} {s r : Finset α} {k l : ℕ} {F : α → β} {G : α → γ}


def Fixed (s : Finset α) (F : α → β) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, F x = F y

def Few (s : Finset α) (F : α → β) (k : ℕ) : Prop :=
  ∃ t : Finset β, t.card ≤ k ∧ ∀ x ∈ s, F x ∈ t

theorem few_iff [DecidableEq β] : Few s F k ↔ (s.image F).card ≤ k := by
  constructor
  · rintro ⟨t,ht,h⟩
    exact (card_le_card (image_subset_iff.mpr h)).trans ht
  · intro h
    exact ⟨_,h,fun _ hx => mem_image_of_mem _ hx⟩

theorem Few.card [DecidableEq β] (h : Few s F k) : (s.image F).card ≤ k := few_iff.mp h

theorem Few.mono (h : Few s F k) (hk : k ≤ l) : Few s F l := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨t,ht.trans hk,h⟩

theorem Few.restrict (h : Few s F k) (hr : r ⊆ s) : Few r F k := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨t,ht,fun x hx => h x (hr hx)⟩

theorem Fixed.restrict (h : Fixed s F) (hr : r ⊆ s) : Fixed r F :=
  fun x hx y hy => h x (hr hx) y (hr hy)

theorem Fixed.few (h : Fixed s F) : Few s F 1 := by
  rcases s.eq_empty_or_nonempty with hs|⟨x,hx⟩
  · exact ⟨∅,by simp,by simp [hs]⟩
  exact ⟨{F x},by simp,fun y hy => mem_singleton.mpr (h y hy x hx)⟩

theorem Few.pair (hf : Few s F k) (hg : Few s G l) :
    Few s (fun x => (F x,G x)) (k*l) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  exact ⟨a ×ˢ b,(card_product _ _).le.trans (Nat.mul_le_mul ha hb),
    fun x hx => mem_product.mpr ⟨hf x hx,hg x hx⟩⟩

theorem Few.of_fibers (h : Few s F k)
    (hu : ∀ x ∈ s, ∀ y ∈ s, F x = F y → G x = G y) : Few s G k := by
  have he : ∀ y : s.image G, ∃ x ∈ s, G x = y.val := fun y => mem_image.mp y.property
  choose g hg using he
  have hi : Function.Injective (fun y : s.image G => (⟨F (g y),
    mem_image_of_mem F (hg y).1⟩ : s.image F)) := by
    intro x y hxy
    exact Subtype.ext ((hg x).2.symm.trans
      ((hu _ (hg x).1 _ (hg y).1 (congrArg Subtype.val hxy)).trans (hg y).2))
  apply few_iff.mpr
  exact le_trans (by simpa using Fintype.card_le_of_injective _ hi : (s.image G).card ≤
    (s.image F).card) h.card

theorem few_pi {ι : Type*} [Fintype ι] {δ : ι → Type*}
    (H : ∀ i, α → δ i) (u : ι → ℕ) (h : ∀ i, Few s (H i) (u i)) :
    Few s (fun x i => H i x) (∏ i, u i) := by
  unfold Few at h
  choose t ht hf using h
  refine ⟨Fintype.piFinset t,?_,fun x hx => Fintype.mem_piFinset.mpr (fun i => hf i x hx)⟩
  rw [Fintype.card_piFinset]
  exact prod_le_prod (fun i _ => ht i)

theorem Few.after (h : Few s F k)
    (hg : ∀ r ⊆ s, Fixed r F → Few r G l) : Few s G (k*l) := by
  let U (b : β) := s.filter (fun x => F x = b)
  have hc (b : β) : Few (U b) G l := by
    refine hg (U b) (filter_subset _ _) ?_
    exact fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  refine ⟨(s.image F).biUnion (fun b => (U b).image G),?_,?_⟩
  · apply le_trans _ (Nat.mul_le_mul_right l h.card)
    apply card_biUnion_le_card_mul
    exact fun b _ => (hc b).card
  · intro x hx
    exact mem_biUnion.mpr ⟨F x,mem_image_of_mem _ hx,mem_image_of_mem _ (mem_filter.mpr ⟨hx,rfl⟩)⟩

end
end Erdos1183.Row
