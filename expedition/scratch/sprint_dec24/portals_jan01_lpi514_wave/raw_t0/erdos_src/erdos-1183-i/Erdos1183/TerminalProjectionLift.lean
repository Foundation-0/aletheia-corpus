import Erdos1183.TerminalBoundary
import Erdos1183.TerminalFrame

/-! Projection to the heavy convex block with a fixed light trace.
The boundary count is the only additional loss when lifting an
arbitrary projected family. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {F B Y Z I J : Finset α} {V G : Finset ↥F}
variable {wt : α → ℕ} {E H : Finset (Finset α)}
variable {P : Finset ↥F → Prop} {e p : ℕ}

def inducedWeight (wt : α → ℕ) (F : Finset α) (x : ↥F) : ℕ := wt x.1

def project (E : Finset (Finset α)) (F : Finset α) :=
  E.image (Tree.restrict F)

omit [PartialOrder α] [Fintype α] in
theorem extend_card (V : Finset ↥F) : (Tree.extend V).card = V.card :=
  card_image_of_injective _ Subtype.val_injective

omit [Fintype α] in
theorem Flat.extend (h : Flat (inducedWeight wt F) e G) : Flat wt e (Tree.extend G) := by
  constructor
  · intro x hx
    obtain ⟨y,hm,rfl⟩ := mem_image.mp hx
    exact h.equal _ hm
  · intro x y hx hy hxy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact congrArg Subtype.val (h.anti ha hb hxy)

omit [PartialOrder α] [Fintype α] in
theorem Varies.fibre (hv : Varies E ((F ∪ B) ∪ Y)) (Z : Finset α) :
    Varies (Terminal.fibre E Y Z) (F ∪ B) := by
  intro I hi J hj x hx hn
  obtain ⟨hi,hi'⟩ := mem_fibre.mp hi
  obtain ⟨hj,hj'⟩ := mem_fibre.mp hj
  rcases mem_union.mp (hv _ hi _ hj hx hn) with h | h
  · exact h
  · have hmem : x ∈ Y ∩ I := mem_inter.mpr ⟨h,hx⟩
    rw [hi',← hj'] at hmem
    exact (hn (mem_inter.mp hmem).2).elim

omit [PartialOrder α] [Fintype α] in
theorem CommonMovers.lift (hp : CommonMovers P V) (hv : Varies E (F ∪ B))
    (he : ∀ I ∈ E, P (Tree.restrict F I)) : Varies E (Tree.extend V ∪ B) := by
  intro I hi J hj x hx hn
  rcases mem_union.mp (hv I hi J hj hx hn) with h | h
  · let y : ↥F := ⟨x,h⟩
    have hy : y ∈ V := by
      by_contra hnot
      have hh := hp _ (he _ hi) _ (he _ hj) y hnot
      exact hn (Tree.mem_restrict.mp (hh.mp (Tree.mem_restrict.mpr hx)))
    exact mem_union_left _ (Tree.mem_extend.mpr hy)
  · exact mem_union_right _ h

omit [PartialOrder α] [Fintype α] in
theorem Varies.projection_count (hv : Varies H (F ∪ B)) (he : H ⊆ E)
    (hb : (traces E B).card ≤ 2^p) {W : Finset (Finset ↥F)}
    (hw : ∀ I ∈ H, Tree.restrict F I ∈ W) : H.card ≤ W.card*2^p := by
  have hu : H.card ≤ (W ×ˢ traces E B).card := by
    apply card_le_card_of_injOn (fun I => (Tree.restrict F I,B ∩ I))
    · exact fun I hi => mem_product.mpr ⟨hw I hi,mem_image_of_mem _ (he hi)⟩
    intro I hi J hj heq
    have hF : Tree.restrict F I = Tree.restrict F J := congrArg Prod.fst heq
    have hB : B ∩ I = B ∩ J := congrArg Prod.snd heq
    have hs : ∀ I ∈ H, ∀ J ∈ H, Tree.restrict F I = Tree.restrict F J → B ∩ I = B ∩ J →
        I ⊆ J := by
      intro I hi J hj hf hb x hx
      by_contra hn
      rcases mem_union.mp (hv _ hi _ hj hx hn) with h | h
      · have hy : (⟨x,h⟩ : ↥F) ∈ Tree.restrict F I := Tree.mem_restrict.mpr hx
        rw [hf] at hy
        exact hn (Tree.mem_restrict.mp hy)
      · have hy : x ∈ B ∩ I := mem_inter.mpr ⟨h,hx⟩
        rw [hb] at hy
        exact hn (mem_inter.mp hy).2
    exact Subset.antisymm (hs _ hi _ hj hF hB) (hs _ hj _ hi hF.symm hB.symm)
  rw [card_product] at hu
  exact hu.trans (Nat.mul_le_mul_left _ hb)

omit [PartialOrder α] [Fintype α] in
theorem Varies.fixed_projection_count (hv : Varies E ((F ∪ B) ∪ Y)) (Z : Finset α)
    (hb : (traces E B).card ≤ 2^p) : (Terminal.fibre E Y Z).card ≤ (project E F).card*2^p :=
  (hv.fibre Z).projection_count (filter_subset _ _) hb
    (fun _ hi => mem_image_of_mem _ (mem_fibre.mp hi).1)

end Erdos1183.Terminal
