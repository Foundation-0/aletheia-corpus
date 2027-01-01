import Erdos1183.Statement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators

/-!
Represent a nonempty sublattice by the ideals of a partial order on its
nonconstant membership columns. Implication is reversed inclusion. A
column's weight is its multiplicity. The rank offset counts coordinates
belonging to every member. No assumption about the bottom or top is needed.
-/
namespace Erdos1183
namespace Representation
open Finset

variable {n : ℕ} (𝓕 : Finset (Finset (Fin n)))

def col (x : Fin n) := 𝓕.filter (fun A => x ∈ A)

@[simp] theorem mem_col {x : Fin n} {A : Finset (Fin n)} :
    A ∈ col 𝓕 x ↔ A ∈ 𝓕 ∧ x ∈ A := mem_filter

def patterns : Finset (Finset (Finset (Fin n))) :=
  (univ.image (col 𝓕)).filter (fun p => p ≠ ∅ ∧ p ≠ 𝓕)

abbrev Block := (↥(patterns 𝓕))ᵒᵈ

def rows (p : Block 𝓕) : Finset (Finset (Fin n)) := (OrderDual.ofDual p).val

theorem rows_inj : Function.Injective (rows 𝓕) := by
  intro p q hp
  exact Subtype.ext hp

theorem le_iff {p q : Block 𝓕} : p ≤ q ↔ rows 𝓕 q ⊆ rows 𝓕 p := Iff.rfl

theorem props (p : Block 𝓕) :
    (∃ x, col 𝓕 x = rows 𝓕 p) ∧ rows 𝓕 p ≠ ∅ ∧ rows 𝓕 p ≠ 𝓕 := by
  have hp : rows 𝓕 p ∈ patterns 𝓕 := (OrderDual.ofDual p).property
  simpa [patterns] using hp

theorem of_col {x : Fin n} (ha : col 𝓕 x ≠ ∅) (hb : col 𝓕 x ≠ 𝓕) :
    ∃ p : Block 𝓕, rows 𝓕 p = col 𝓕 x := by
  have hp : col 𝓕 x ∈ patterns 𝓕 :=
    mem_filter.mpr ⟨mem_image.mpr ⟨x, mem_univ x, rfl⟩, ha, hb⟩
  exact ⟨OrderDual.toDual ⟨col 𝓕 x, hp⟩, rfl⟩

def support (p : Block 𝓕) : Finset (Fin n) := univ.filter (fun x => col 𝓕 x = rows 𝓕 p)
def wt (p : Block 𝓕) : ℕ := (support 𝓕 p).card
def common : Finset (Fin n) := univ.filter (fun x => col 𝓕 x = 𝓕)
def trace (A : Finset (Fin n)) : Finset (Block 𝓕) := univ.filter (fun p => A ∈ rows 𝓕 p)

@[simp] theorem mem_trace {A : Finset (Fin n)} {p : Block 𝓕} :
    p ∈ trace 𝓕 A ↔ A ∈ rows 𝓕 p := by simp [trace]

theorem wt_pos (p : Block 𝓕) : 0 < wt 𝓕 p := by
  obtain ⟨x, hx⟩ := (props 𝓕 p).1
  exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩

theorem trace_ideal (A : Finset (Fin n)) : IsIdeal (trace 𝓕 A) := by
  intro x y h hy
  exact (mem_trace 𝓕).mpr ((le_iff 𝓕).mp h ((mem_trace 𝓕).mp hy))

def decode (I : Finset (Block 𝓕)) : Finset (Fin n) :=
  common 𝓕 ∪ I.biUnion (support 𝓕)

theorem decode_trace {A : Finset (Fin n)} (hA : A ∈ 𝓕) :
    decode 𝓕 (trace 𝓕 A) = A := by
  ext x
  rw [decode, mem_union, mem_biUnion]
  constructor
  · rintro (hx|⟨p, hp, hx⟩)
    · have h : col 𝓕 x = 𝓕 := (mem_filter.mp hx).2
      exact ((mem_col 𝓕).mp (h.symm ▸ hA : A ∈ col 𝓕 x)).2
    · have h : col 𝓕 x = rows 𝓕 p := (mem_filter.mp hx).2
      exact ((mem_col 𝓕).mp (by rw [h]; exact (mem_trace 𝓕).mp hp : A ∈ col 𝓕 x)).2
  · intro hx
    have hc := (mem_col 𝓕).mpr ⟨hA,hx⟩
    by_cases h : col 𝓕 x = 𝓕
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩)
    · obtain ⟨p, hp⟩ := of_col 𝓕 (nonempty_iff_ne_empty.mp ⟨A,hc⟩) h
      exact Or.inr ⟨p, (mem_trace 𝓕).mpr (hp.symm ▸ hc),
        mem_filter.mpr ⟨mem_univ _,hp.symm⟩⟩

theorem card_decode (I : Finset (Block 𝓕)) :
    (decode 𝓕 I).card = (common 𝓕).card + weight (wt 𝓕) I := by
  have hd : Disjoint (common 𝓕) (I.biUnion (support 𝓕)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨p, _, hp⟩ := mem_biUnion.mp hy
    exact (props 𝓕 p).2.2 (((mem_filter.mp hp).2).symm.trans (mem_filter.mp hx).2)
  have hp : (↑I : Set (Block 𝓕)).PairwiseDisjoint (support 𝓕) := by
    intro p _ q _ hpq
    rw [Function.onFun, disjoint_left]
    intro x hx hy
    exact hpq (rows_inj 𝓕 (((mem_filter.mp hx).2).symm.trans (mem_filter.mp hy).2))
  rw [decode, card_union_of_disjoint hd, card_biUnion hp]
  rfl

theorem capacity :
    (common 𝓕).card + weight (wt 𝓕) univ ≤ n := by
  rw [← card_decode]
  simpa using (decode 𝓕 univ).card_le_univ

theorem trace_inj : Set.InjOn (trace 𝓕) (𝓕 : Set (Finset (Fin n))) := by
  intro A hA B hB h
  exact (decode_trace 𝓕 hA).symm.trans ((congrArg (decode 𝓕) h).trans (decode_trace 𝓕 hB))

theorem rows_subset (p : Block 𝓕) : rows 𝓕 p ⊆ 𝓕 := by
  obtain ⟨x,hx⟩ := (props 𝓕 p).1
  rw [← hx]
  exact filter_subset _ _

theorem mem_rows_union {A B : Finset (Fin n)} (hA : A ∈ 𝓕) (hB : B ∈ 𝓕)
    (hu : A ∪ B ∈ 𝓕) (q : Block 𝓕) :
    A ∪ B ∈ rows 𝓕 q ↔ A ∈ rows 𝓕 q ∨ B ∈ rows 𝓕 q := by
  obtain ⟨x,hx⟩ := (props 𝓕 q).1
  rw [← hx]
  simp [hu,hA,hB]

variable {𝓕} (closed : IsSublattice (𝓕 : Set (Finset (Fin n))))

include closed in
theorem least_row {𝓢 : Finset (Finset (Fin n))} (ne : 𝓢.Nonempty)
    (sub : 𝓢 ⊆ 𝓕) (infmem : ∀ A ∈ 𝓢, ∀ B ∈ 𝓢, A ∩ B ∈ 𝓕 → A ∩ B ∈ 𝓢) :
    ∃ A ∈ 𝓢, ∀ B ∈ 𝓢, A ⊆ B := by
  obtain ⟨A,hA,hmin⟩ := exists_min_image 𝓢 Finset.card ne
  refine ⟨A,hA,?_⟩
  intro B hB
  have hi := infmem A hA B hB (closed.infClosed (sub hA) (sub hB))
  have h := eq_of_subset_of_card_le inter_subset_left (hmin _ hi)
  exact h ▸ (inter_subset_right (s₁ := A) (s₂ := B))

include closed in
theorem principal (p : Block 𝓕) :
    ∃ A ∈ 𝓕, ∀ q : Block 𝓕, A ∈ rows 𝓕 q ↔ q ≤ p := by
  obtain ⟨⟨x,hx⟩,ne,_⟩ := props 𝓕 p
  have hi : ∀ A ∈ rows 𝓕 p, ∀ B ∈ rows 𝓕 p, A ∩ B ∈ 𝓕 → A ∩ B ∈ rows 𝓕 p := by
    rw [← hx]
    intro A hA B hB h
    exact (mem_col 𝓕).mpr ⟨h,mem_inter.mpr ⟨((mem_col 𝓕).mp hA).2,
      ((mem_col 𝓕).mp hB).2⟩⟩
  obtain ⟨A,hA,hmin⟩ := least_row closed (nonempty_iff_ne_empty.mpr ne) (rows_subset 𝓕 p) hi
  refine ⟨A,rows_subset 𝓕 p hA,fun q => ⟨?_,fun h => (le_iff 𝓕).mp h hA⟩⟩
  intro h
  apply (le_iff 𝓕).mpr
  intro B hB
  obtain ⟨y,hy⟩ := (props 𝓕 q).1
  rw [← hy] at h ⊢
  exact (mem_col 𝓕).mpr ⟨rows_subset 𝓕 p hB,hmin B hB ((mem_col 𝓕).mp h).2⟩

include closed in
theorem generate (ne : 𝓕.Nonempty) (I : Finset (Block 𝓕)) :
    ∃ A ∈ 𝓕, ∀ q : Block 𝓕, A ∈ rows 𝓕 q ↔ ∃ p ∈ I, q ≤ p := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨A,hA,hmin⟩ := least_row closed ne (Subset.refl 𝓕) (fun _ _ _ _ h => h)
    refine ⟨A,hA,fun q => ?_⟩
    simp only [notMem_empty, false_and, exists_false, iff_false]
    intro h
    obtain ⟨⟨x,hx⟩,_,proper⟩ := props 𝓕 q
    apply proper
    refine Subset.antisymm (rows_subset 𝓕 q) ?_
    rw [← hx] at h ⊢
    intro B hB
    exact (mem_col 𝓕).mpr ⟨hB,hmin B hB ((mem_col 𝓕).mp h).2⟩
  | insert p I _ ih =>
    obtain ⟨A,hA,hp⟩ := principal closed p
    obtain ⟨B,hB,hI⟩ := ih
    have hu : A ∪ B ∈ 𝓕 := closed.supClosed hA hB
    refine ⟨_, hu, fun q => ?_⟩
    rw [mem_rows_union 𝓕 hA hB hu q, hp q, hI q]
    simp

include closed in
theorem realize (ne : 𝓕.Nonempty) {I : Finset (Block 𝓕)} (hi : IsIdeal I) :
    ∃ A ∈ 𝓕, trace 𝓕 A = I := by
  obtain ⟨A,hA,h⟩ := generate closed ne I
  refine ⟨A,hA,?_⟩
  ext q
  rw [mem_trace, h]
  exact ⟨fun ⟨_, hp, hle⟩ => hi hle hp, fun hq => ⟨q,hq,le_rfl⟩⟩

include closed in
theorem card_ideals (ne : 𝓕.Nonempty) :
    (ideals (Block 𝓕)).card = 𝓕.card := by
  have eq : 𝓕.image (trace 𝓕) = ideals (Block 𝓕) := by
    ext I
    rw [mem_image, mem_ideals]
    constructor
    · rintro ⟨A,_,rfl⟩
      exact trace_ideal 𝓕 A
    · exact realize closed ne
  rw [← eq]
  exact card_image_iff.mpr (trace_inj 𝓕)

end Representation
end Erdos1183
