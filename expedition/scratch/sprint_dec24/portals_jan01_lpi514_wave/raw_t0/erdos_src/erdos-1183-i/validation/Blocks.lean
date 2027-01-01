import Erdos1183.Explicit
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

/-!
# Exactness of the weighted-poset reduction
The forward representation is in Erdos1183.Representation. This file gives
the converse with the same offset, positive weights, ranks and multiplicities.
It needs only the elementary rank reduction. It imports no construction of
a colouring and puts no condition on the word.
-/
namespace BlockReview
open Finset Erdos1183
open scoped Classical

variable {α : Type*} (wt : α → ℕ) (a : ℕ)

/-- The left summand occurs in every set. Each element on the right has
its own block, with as many points as its weight. -/
abbrev Ground := Fin a ⊕ (Σ x : α, Fin (wt x))

def coords (I : Finset α) : Finset (Ground wt a) :=
  (univ : Finset (Fin a)).disjSum (I.sigma fun x => (univ : Finset (Fin (wt x))))

theorem card_coords (I : Finset α) : (coords wt a I).card = a + weight wt I := by
  simp [coords, Finset.card_sigma, weight]

theorem coords_injective (hp : ∀ x, 0 < wt x) :
    Function.Injective (coords wt a) := by
  intro I J h
  ext x
  let y : Ground wt a := Sum.inr ⟨x,⟨0,hp x⟩⟩
  have eq : y ∈ coords wt a I ↔ y ∈ coords wt a J := by rw [h]
  simpa [y,coords] using eq

theorem coords_union (I J : Finset α) :
    coords wt a (I ∪ J) = coords wt a I ∪ coords wt a J := by
  apply Finset.ext
  rintro (i|⟨x,i⟩) <;> simp [coords]

theorem coords_inter (I J : Finset α) :
    coords wt a (I ∩ J) = coords wt a I ∩ coords wt a J := by
  apply Finset.ext
  rintro (i|⟨x,i⟩) <;> simp [coords]

variable [Fintype α] {n : ℕ}

/-- The same map preserves both operations on all subsets, including
the empty set. Extra points above the total capacity never occur. -/
theorem embedding (hp : ∀ x, 0 < wt x) (ha : a + weight wt univ ≤ n) :
    ∃ e : Finset α ↪ Finset (Fin n),
      (∀ I, (e I).card = a + weight wt I) ∧
      (∀ I J, e (I ∪ J) = e I ∪ e J) ∧
      (∀ I J, e (I ∩ J) = e I ∩ e J) := by
  have ht : Fintype.card (Ground wt a) ≤ Fintype.card (Fin n) := by
    simpa [Ground, Fintype.card_sigma, weight] using ha
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ht
  let e : Finset α ↪ Finset (Fin n) :=
    ⟨fun I => (coords wt a I).map f, (Finset.map_injective f).comp (coords_injective wt a hp)⟩
  refine ⟨e,fun I => (card_map _).trans (card_coords wt a I),?_,?_⟩
  · intro I J
    change (coords wt a (I ∪ J)).map f = _
    rw [coords_union,map_union]
    rfl
  · intro I J
    change (coords wt a (I ∩ J)).map f = _
    rw [coords_inter,map_inter]
    rfl

variable [PartialOrder α]

/-- The ideals give a concrete sublattice, with one distinct member per
ideal and with every translated ideal weight realized as its rank. -/
theorem realize (hp : ∀ x, 0 < wt x) (ha : a + weight wt univ ≤ n) :
    ∃ L : Finset (Finset (Fin n)), L.card = (ideals α).card ∧ Explicit.closed L ∧
      ∃ e : Finset α ↪ Finset (Fin n), L = (ideals α).map e ∧
        ∀ I, (e I).card = a + weight wt I := by
  obtain ⟨e,he,hu,hi⟩ := embedding wt a hp ha
  refine ⟨(ideals α).map e,card_map _,?_,e,rfl,he⟩
  intro A hA B hB
  obtain ⟨I,hI,rfl⟩ := mem_map.mp hA
  obtain ⟨J,hJ,rfl⟩ := mem_map.mp hB
  have u := mem_ideals.mp hI
  have v := mem_ideals.mp hJ
  exact ⟨mem_map.mpr ⟨I ∪ J,mem_ideals.mpr (u.union v),hu I J⟩,
    mem_map.mpr ⟨I ∩ J,mem_ideals.mpr (u.inter v),hi I J⟩⟩

/-- The weighted model is exact at every dimension and bound. -/
theorem rank_iff_word (n : ℕ) (w : ℕ → Bool) (k : ℕ) :
    RankBound n w k ↔ WordBound n w k := by
  refine ⟨?_,WordBound.rank⟩
  intro hr P ord fin u r b hu hc hw
  obtain ⟨L,hl,cl,e,rfl,he⟩ := realize u r hu hc
  rw [← hl]
  refine hr _ ⟨b,?_⟩ ((Explicit.closed_iff _).mp cl)
  intro A hA
  obtain ⟨I,hI,rfl⟩ := mem_map.mp hA
  change w (e I).card = b
  rw [he]
  exact hw I (mem_ideals.mp hI)

#print axioms embedding
#print axioms realize
#print axioms rank_iff_word

end BlockReview
