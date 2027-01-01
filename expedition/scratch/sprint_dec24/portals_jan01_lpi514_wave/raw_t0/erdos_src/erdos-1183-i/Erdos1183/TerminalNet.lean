import Erdos1183.TerminalPacking
import Erdos1183.TerminalFrame
import Erdos1183.TerminalIndependent

/-! One side of any independent product lies in boundedly many
sparse translates. The two sides can have different sizes. -/

namespace Erdos1183.Terminal.Neighbourhood

open Finset
open scoped Classical

variable {D : Neighbourhood} {X Y U V S : Finset ℕ} {k P a : ℕ}

def Net (D : Neighbourhood) (X : Finset ℕ) (P : ℕ) : Prop :=
  ∃ C : Finset ℕ, C.card ≤ P ∧ ∀ x ∈ X, ∃ c ∈ C, (x : ℤ)-c ∈ D.sets 2

theorem Net.card (h : D.Net X P) : X.card ≤ P*(D.sets 2).card := by
  obtain ⟨C,hc,h⟩ := h
  choose! f hf hm using h
  have hu : X.card ≤ (C ×ˢ D.sets 2).card := by
    apply card_le_card_of_injOn (fun x => (f x,(x : ℤ)-f x))
    · exact fun x hx => mem_product.mpr ⟨hf x hx,hm x hx⟩
    intro x _ y _ he
    have h1 : f x = f y := congrArg Prod.fst he
    have h2 : (x : ℤ)-f x = (y : ℤ)-f y := congrArg Prod.snd he
    omega
  rw [card_product] at hu
  exact hu.trans (Nat.mul_le_mul_right _ hc)

theorem packing_or_net (D : Neighbourhood) (X : Finset ℕ) (P : ℕ) :
    (∃ U ⊆ X, D.Packing U ∧ P ≤ U.card) ∨ D.Net X P := by
  let L := X.powerset.filter D.Packing
  have hne : L.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun _ hm => (notMem_empty _ hm).elim⟩⟩
  obtain ⟨U,hu,hm⟩ := exists_max_image L Finset.card hne
  obtain ⟨hu,hp⟩ := mem_filter.mp hu
  have hux := mem_powerset.mp hu
  by_cases hc : P ≤ U.card
  · exact Or.inl ⟨U,hux,hp,hc⟩
  right
  refine ⟨U,by omega,?_⟩
  intro x hx
  by_contra! hf
  have hn : x ∉ U := fun hm => hf _ hm (by simpa using D.zero 2)
  have hi : D.Packing (insert x U) := by
    intro y hy z hz hh
    rcases mem_insert.mp hy with rfl | hy <;> rcases mem_insert.mp hz with h | hz
    · exact h.symm
    · exact (hf _ hz hh).elim
    · subst z
      exact (hf _ hy (by rw [← neg_sub]; exact D.neg hh)).elim
    · exact hp _ hy _ hz hh
  have := hm (insert x U) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hux),hi⟩)
  rw [card_insert_of_notMem hn] at this
  omega

theorem Guard.net (h : D.Guard S k) (hk : 0 < k)
    (hs : ∀ x ∈ X, ∀ y ∈ Y, a+x+y ∈ S) : D.Net X (k*k*k) ∨ D.Net Y (k*k*k) := by
  rcases packing_or_net D X (k*k*k) with ⟨U,hu,hU,hc⟩ | h1
  · rcases packing_or_net D Y (k*k*k) with ⟨V,hv,hV,hd⟩ | h2
    · exact (h.no_product hk hU hV hc hd (a := a)
        (fun _ hx _ hy => hs _ (hu hx) _ (hv hy))).elim
    · exact Or.inr h2
  · exact Or.inl h1

variable {α : Type*} [PartialOrder α] [DecidableEq α]
variable {wt : α → ℕ} {I J : Finset α}

def errorSize (D : Neighbourhood) (k : ℕ) := k*k*k*(D.sets 2).card

theorem Guard.difference (h : D.Guard S k) (hk : 0 < k)
    (hw : ∀ x, 0 < wt x) (hs : ∀ X, IsIdeal X → a+weight wt X ∈ S)
    (hi : IsIdeal I) (hj : IsIdeal J) (hle : I.card ≤ J.card) :
    (I \ J).card ≤ D.errorSize k := by
  by_contra! hge
  let B := I ∩ J
  have h1 : I \ B = I \ J := by ext; simp [B]
  have h2 : J \ B = J \ I := by ext; simp [B]
  have hci := card_sdiff_add_card_eq_card (show B ⊆ I from inter_subset_left)
  have hcj := card_sdiff_add_card_eq_card (show B ⊆ J from inter_subset_right)
  rw [← h1] at hge
  obtain ⟨U,hU⟩ := factor_exists hw (hi.inter hj) hi (Nat.le_of_lt hge)
  obtain ⟨V,hV⟩ := factor_exists hw (hi.inter hj) hj
    (show D.errorSize k ≤ (J \ B).card by omega)
  have hd : Disjoint (I \ B) (J \ B) := by
    rw [h1,h2]
    exact sdiff_disjoint.mono_right sdiff_subset
  rcases h.net hk (hU.square hV hd hs) with h | h
  · have hh : U.card ≤ D.errorSize k := h.card
    rw [hU.size] at hh
    omega
  · have hh : V.card ≤ D.errorSize k := h.card
    rw [hV.size] at hh
    omega

variable [Fintype α]

noncomputable def ranks (wt : α → ℕ) (X : Finset α) :=
  (Tree.traces X).image (weight wt)

theorem Guard.endpoint_net (h : D.Guard S k) (hk : 0 < k)
    (hs : ∀ X, IsIdeal X → a+weight wt X ∈ S)
    (hi : IsIdeal I) (hj : IsIdeal J) :
    D.Net (ranks wt (I \ J)) (k*k*k) ∨ D.Net (ranks wt (J \ I)) (k*k*k) := by
  have hconv : ∀ {I J : Finset α}, IsIdeal I → IsIdeal J → ConvexPart (I \ J) := by
    intro I J hi hj x y z hx hz hxy hyz
    exact mem_sdiff.mpr ⟨hi hyz (mem_sdiff.mp hz).1,fun hy => (mem_sdiff.mp hx).2 (hj hxy hy)⟩
  have ha : Apart (J \ I) (I \ J) := by
    intro x y hx hy hxy
    rcases hxy with l | l
    · exact (mem_sdiff.mp hx).2 (hi l (mem_sdiff.mp hy).1)
    · exact (mem_sdiff.mp hy).2 (hj l (mem_sdiff.mp hx).1)
  apply h.net hk (a := a+weight wt (fixedBottom ((J \ I) ∪ (I \ J))))
  intro x hx y hy
  obtain ⟨X,hXt,rfl⟩ := mem_image.mp hx
  obtain ⟨Y,hYt,rfl⟩ := mem_image.mp hy
  exact (hconv hj hi).product_support (hconv hi hj) ha hs hXt hYt

end Erdos1183.Terminal.Neighbourhood
