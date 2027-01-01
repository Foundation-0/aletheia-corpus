import Erdos1183.TerminalMovers

/-! At a fixed light projection, a large count of lifts requires
an ambiguous boundary item with few neighbours on the representative
antichain. Collisions at items with many neighbours force many bits. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]
variable {E F : Finset (Finset α)} {B V G I J : Finset α}
variable {A p g : ℕ} {x : α}

theorem Varies.product_count (hv : Varies E (V ∪ B)) :
    E.card ≤ (traces E B).card * 2^V.card := by
  rw [← card_powerset,← card_product]
  refine card_le_card_of_injOn (fun I => (B ∩ I,V ∩ I)) ?_ ?_
  · exact fun _ hi => mem_product.mpr ⟨mem_image_of_mem _ hi,mem_powerset.mpr inter_subset_left⟩
  · intro I hi J hj he
    have heB : B ∩ I = B ∩ J := congrArg Prod.fst he
    have heV : V ∩ I = V ∩ J := congrArg Prod.snd he
    have hs : ∀ I ∈ E, ∀ J ∈ E, B ∩ I = B ∩ J → V ∩ I = V ∩ J → I ⊆ J := by
      intro I hi J hj hb hu x hx
      by_contra hn
      rcases mem_union.mp (hv _ hi _ hj hx hn) with h | h
      · have hm : x ∈ V ∩ J := hu ▸ mem_inter.mpr ⟨h,hx⟩
        exact hn (mem_inter.mp hm).2
      · have hm : x ∈ B ∩ J := hb ▸ mem_inter.mpr ⟨h,hx⟩
        exact hn (mem_inter.mp hm).2
    exact Subset.antisymm (hs _ hi _ hj heB heV) (hs _ hj _ hi heB.symm heV.symm)

theorem Varies.with_trace (hv : Varies F (V ∪ B)) (hf : F ⊆ E)
    (hb : (traces E B).card ≤ 2^p) (hsize : V.card ≤ A) : F.card ≤ 2^(p+A) := by
  rw [Nat.pow_add]
  exact hv.product_count.trans (Nat.mul_le_mul
    ((card_le_card (image_mono _ hf)).trans hb) (Nat.pow_le_pow_right (by decide) hsize))

noncomputable def collisions (E : Finset (Finset α)) (V : Finset α) (x : α) :=
  E.filter fun I => x ∈ I ∧ ∃ J ∈ E, V ∩ I = V ∩ J ∧ x ∉ J

@[simp] theorem mem_collisions :
    I ∈ collisions E V x ↔ I ∈ E ∧ x ∈ I ∧ ∃ J ∈ E, V ∩ I = V ∩ J ∧ x ∉ J := mem_filter

variable [PartialOrder α]

theorem collision_forces (hi : I ∈ collisions E V x)
    (he : ∀ I ∈ E, IsIdeal I) (hG : G ⊆ V) {y : α} (hy : y ∈ neighbors G x) :
    y ∈ I ↔ y ≤ x := by
  obtain ⟨hI,hx,J,hJ,heq,hn⟩ := mem_collisions.mp hi
  refine ⟨?_,fun h => he _ hI h hx⟩
  intro h
  obtain ⟨hm,hcmp⟩ := mem_neighbors.mp hy
  apply hcmp.resolve_right
  intro hxy
  have hmem : y ∈ V ∩ J := heq ▸ mem_inter.mpr ⟨hG hm,h⟩
  exact hn (he _ hJ hxy (mem_inter.mp hmem).2)

theorem collision_varies (hv : Varies E (V ∪ B))
    (he : ∀ I ∈ E, IsIdeal I) (hG : G ⊆ V) (x : α) :
    Varies (collisions E V x) ((V \ neighbors G x) ∪ B) := by
  intro I hi J hj y hy hn
  rcases mem_union.mp (hv _ (mem_collisions.mp hi).1 _ (mem_collisions.mp hj).1 hy hn) with h | h
  · refine mem_union_left _ (mem_sdiff.mpr ⟨h,?_⟩)
    intro hm
    exact hn ((collision_forces hj he hG hm).mpr ((collision_forces hi he hG hm).mp hy))
  · exact mem_union_right _ h

omit [PartialOrder α] in
theorem safe_lift_count (hv : Varies E (V ∪ B)) :
    (E \ B.biUnion (collisions E V)).card ≤ 2^V.card := by
  let X := E \ B.biUnion (collisions E V)
  have hs : ∀ I ∈ X, ∀ J ∈ X, V ∩ I = V ∩ J → I ⊆ J := by
    intro I hi J hj heq x hx
    by_contra hn
    obtain ⟨hm,hno⟩ := mem_sdiff.mp hi
    have hj' := (mem_sdiff.mp hj).1
    rcases mem_union.mp (hv _ hm _ hj' hx hn) with h | h
    · have hw : x ∈ V ∩ J := heq ▸ mem_inter.mpr ⟨h,hx⟩
      exact hn (mem_inter.mp hw).2
    · exact hno (mem_biUnion.mpr ⟨x,h,mem_collisions.mpr ⟨hm,hx,J,hj',heq,hn⟩⟩)
  rw [← card_powerset]
  exact card_le_card_of_injOn (fun I => V ∩ I) (fun _ _ => mem_powerset.mpr inter_subset_left)
    (fun _ hi _ hj he => Subset.antisymm (hs _ hi _ hj he) (hs _ hj _ hi he.symm))

theorem sparse_boundary (hv : Varies E (V ∪ B))
    (he : ∀ I ∈ E, IsIdeal I) (hG : G ⊆ V) (hsize : V.card ≤ A)
    (hg : B.card ≤ 2^g) (hb : (traces E B).card ≤ 2^p)
    (hbig : 2*2^A < E.card) :
    ∃ x ∈ B, (neighbors G x).card < p+g ∧ ∃ I ∈ E, ∃ J ∈ E, x ∈ I ∧ x ∉ J := by
  by_contra! hno
  let R := B.biUnion (collisions E V)
  have hR : R.card ≤ 2^A := by
    by_cases hne : R.Nonempty
    · obtain ⟨I,hi⟩ := hne
      obtain ⟨x,hx,hi'⟩ := mem_biUnion.mp hi
      have hlarge : ∀ x ∈ B, ∀ I ∈ collisions E V x, p+g ≤ (neighbors G x).card := by
        intro y hy J hj
        obtain ⟨hm,hY,T,hT,-,hn⟩ := mem_collisions.mp hj
        exact le_of_not_gt fun h => hn (hno y hy h J hm T hT hY)
      have hga : g ≤ A :=
        (Nat.le_add_left _ p).trans ((hlarge x hx I hi').trans
          ((card_le_card ((filter_subset _ _).trans hG)).trans hsize))
      have hcount : ∀ y ∈ B, (collisions E V y).card ≤ 2^(A-g) := by
        intro y hy
        by_cases h : (collisions E V y).Nonempty
        · obtain ⟨J,hj⟩ := h
          have hneigh := hlarge y hy J hj
          have hsub : neighbors G y ⊆ V := (filter_subset _ _).trans hG
          have hh := (collision_varies hv he hG y).with_trace
            (filter_subset _ _) hb (le_refl _)
          apply hh.trans
          apply Nat.pow_le_pow_right (by decide)
          have := card_sdiff_add_card_eq_card hsub
          omega
        · simp [not_nonempty_iff_eq_empty.mp h]
      calc
        R.card ≤ B.card * 2^(A-g) := card_biUnion_le_card_mul _ _ _ hcount
        _ ≤ 2^g * 2^(A-g) := Nat.mul_le_mul_right _ hg
        _ = 2^A := by rw [← Nat.pow_add,Nat.add_sub_of_le hga]
    · simp [not_nonempty_iff_eq_empty.mp hne]
  have hs := (safe_lift_count hv).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hsize)
  have hle := card_le_card_sdiff_add_card (s := E) (t := R)
  change (E \ R).card ≤ 2^A at hs
  omega

end Erdos1183.Terminal
