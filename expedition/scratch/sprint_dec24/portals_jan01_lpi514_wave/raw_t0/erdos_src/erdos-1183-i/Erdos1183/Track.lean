import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An ordered list of labels on which a nondecreasing integer code is
constant only within equal labels. Simultaneous code lengths add. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} [LinearOrder α] {s : Finset α} {k l : ℕ}


def Track (s : Finset α) (F : α → β) (k : ℕ) : Prop :=
  ∃ f : α → ℕ, (∀ x ∈ s, f x ≤ k) ∧ MonotoneOn f (s : Set α) ∧
    ∀ x ∈ s, ∀ y ∈ s, f x = f y → F x = F y

variable {F : α → β} {G : α → γ}

theorem Track.of_fibers (h : Track s F k)
    (hg : ∀ x ∈ s, ∀ y ∈ s, F x = F y → G x = G y) : Track s G k := by
  obtain ⟨f,hk,hm,hf⟩ := h
  exact ⟨f,hk,hm,fun x hx y hy he => hg x hx y hy (hf x hx y hy he)⟩

theorem Track.mono (h : Track s F k) (hk : k ≤ l) : Track s F l := by
  obtain ⟨f,ht,hm,hf⟩ := h
  exact ⟨f,fun x hx => (ht x hx).trans hk,hm,hf⟩

theorem Track.restrict {t : Finset α} (h : Track s F k) (ht : t ⊆ s) : Track t F k := by
  obtain ⟨f,hk,hm,hf⟩ := h
  exact ⟨f,fun x hx => hk x (ht hx),hm.mono (Finset.coe_subset.mpr ht),
    fun x hx y hy => hf x (ht hx) y (ht hy)⟩

theorem track_const (h : ∀ x ∈ s, ∀ y ∈ s, F x = F y) : Track s F 0 :=
  ⟨fun _ => 0, fun _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, fun _ hx _ hy _ => h _ hx _ hy⟩

theorem Track.card [DecidableEq β] (h : Track s F k) :
    (s.image F).card ≤ k+1 := by
  obtain ⟨f,hk,_,hf⟩ := h
  have he : ∀ y : s.image F, ∃ x ∈ s, F x = y.val := fun y => mem_image.mp y.property
  choose g hg using he
  have hi : Function.Injective (fun y : s.image F => (⟨f (g y),
    Nat.lt_succ_of_le (hk _ (hg y).1)⟩ : Fin (k+1))) := by
    intro x y hxy
    exact Subtype.ext ((hg x).2.symm.trans
      ((hf _ (hg x).1 _ (hg y).1 (congrArg Fin.val hxy)).trans (hg y).2))
  simpa using Fintype.card_le_of_injective _ hi

theorem Track.pair (h : Track s F k) (h' : Track s G l) :
    Track s (fun x => (F x,G x)) (k+l) := by
  obtain ⟨f,hk,hm,hf⟩ := h
  obtain ⟨g,hl,hn,hg⟩ := h'
  refine ⟨fun x => f x + g x, fun x hx => Nat.add_le_add (hk x hx) (hl x hx),
    fun _ hx _ hy he => Nat.add_le_add (hm hx hy he) (hn hx hy he),?_⟩
  intro x hx y hy he
  dsimp only at he
  apply Prod.ext
  · apply hf _ hx _ hy
    rcases le_total x y with h|h
    · have := hm hx hy h; have := hn hx hy h; omega
    · have := hm hy hx h; have := hn hy hx h; omega
  · apply hg _ hx _ hy
    rcases le_total x y with h|h
    · have := hm hx hy h; have := hn hx hy h; omega
    · have := hm hy hx h; have := hn hy hx h; omega

theorem track_pi {ι : Type*} [Fintype ι] {δ : ι → Type*}
    (H : ∀ i, α → δ i) (u : ι → ℕ) (h : ∀ i, Track s (H i) (u i)) :
    Track s (fun x i => H i x) (∑ i, u i) := by
  unfold Track at h
  choose f hf hm he using h
  refine ⟨fun x => ∑ i, f i x,fun x hx => sum_le_sum (fun i _ => hf i x hx),
    fun _ hx _ hy h => sum_le_sum (fun i _ => hm i hx hy h),?_⟩
  intro x hx y hy eq
  funext i
  apply he i x hx y hy
  rcases le_total x y with hxy | hyx
  · exact (sum_eq_sum_iff_of_le (s := univ)
      (fun j _ => hm j hx hy hxy)).mp eq i (mem_univ _)
  · exact ((sum_eq_sum_iff_of_le (s := univ)
      (fun j _ => hm j hy hx hyx)).mp eq.symm i (mem_univ _)).symm

end
end Erdos1183.Row
