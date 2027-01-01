import Erdos1183.Observed

/-! Union over a finite menu of witnesses, allowing several per sample. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} {s r : Finset α} {k l : ℕ} {F : α → β} {G : α → γ}


theorem few_cases (T : Finset γ) (p : α → γ → Prop)
    (hw : ∀ x ∈ s, ∃ y ∈ T, p x y)
    (hf : ∀ y ∈ T, ∀ r ⊆ s, (∀ x ∈ r, p x y) → Few r F k) : Few s F (T.card*k) := by
  let q := fun y => s.filter (fun x => p x y)
  refine ⟨T.biUnion (fun y => (q y).image F),?_,?_⟩
  · apply card_biUnion_le_card_mul
    exact fun y hy => (hf y hy _ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)).card
  · intro x hx
    obtain ⟨y,hy,h⟩ := hw x hx
    exact mem_biUnion.mpr ⟨y,hy,mem_image_of_mem F (mem_filter.mpr ⟨hx,h⟩)⟩

variable {ι : Type*} [Fintype ι]

theorem few_menu (T : Finset γ) (p : α → ι → γ → Prop)
    (hw : ∀ x ∈ s, ∀ i, ∃ z ∈ T, p x i z)
    (hf : ∀ z : ι → γ, ∀ r ⊆ s, (∀ x ∈ r, ∀ i, p x i (z i)) → Few r F k) :
    Few s F (T.card^Fintype.card ι*k) := by
  have hh (x : α) (hx : x ∈ s) :
      ∃ y ∈ Fintype.piFinset (fun _ : ι => T), ∀ i, p x i (y i) := by
    choose y hy h using hw x hx
    exact ⟨y,Fintype.mem_piFinset.mpr hy,h⟩
  have h := few_cases (Fintype.piFinset (fun _ : ι => T)) (fun x y => ∀ i, p x i (y i))
    hh (fun y _ => hf y)
  simpa only [Fintype.card_piFinset,prod_const,card_univ] using h

end
end Erdos1183.Row
