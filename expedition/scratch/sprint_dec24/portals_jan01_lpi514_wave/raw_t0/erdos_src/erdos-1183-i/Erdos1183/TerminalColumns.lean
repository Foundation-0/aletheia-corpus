import Erdos1183.TerminalHull
import Mathlib.Data.Finset.Max

/-! The incidence-column poset of a family of ideals. We use absence
columns so that inclusion preserves the original order. Constant
columns are handled through the fixed base or discarded. -/

namespace Erdos1183.Terminal.Columns

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {E : Finset (Finset α)} {I : Finset α} {x : α}
variable {A B : Finset (Finset α)} {wt : α → ℕ}

def miss (E : Finset (Finset α)) (x : α) := E.filter fun I => x ∉ I

def active (E : Finset (Finset α)) :=
  ((univ : Finset α).image (miss E)).filter fun A => A ≠ ∅ ∧ A ≠ E

def block (E : Finset (Finset α)) (A : Finset (Finset α)) :=
  (univ : Finset α).filter fun x => miss E x = A

def colWeight (wt : α → ℕ) (E : Finset (Finset α)) (p : ↥(active E)) :=
  weight wt (block E p.val)

def Accept (U : Finset ↥(active E)) (A : Finset (Finset α)) : Prop :=
  A = ∅ ∨ ∃ p ∈ U, A ⊆ p.val

noncomputable def expand (U : Finset ↥(active E)) :=
  (univ : Finset α).filter fun x => Accept U (miss E x)

def realize (E : Finset (Finset α)) (I : Finset α) :=
  (univ : Finset ↥(active E)).filter fun p => I ∉ p.val

variable {U : Finset ↥(active E)} {p : ↥(active E)}

omit [Fintype α] in
@[simp] theorem mem_miss : I ∈ miss E x ↔ I ∈ E ∧ x ∉ I := mem_filter

omit [Fintype α] in
theorem miss_sub (E : Finset (Finset α)) (x : α) : miss E x ⊆ E := filter_subset _ _

@[simp] theorem mem_block : x ∈ block E A ↔ miss E x = A := by simp [block]

@[simp] theorem mem_expand : x ∈ expand U ↔ Accept U (miss E x) := by simp [expand]

@[simp] theorem mem_realize : p ∈ realize E I ↔ I ∉ p.val := by simp [realize]

theorem accept_empty (U : Finset ↥(active E)) : Accept U ∅ := Or.inl rfl

theorem Accept.down (ha : Accept U A) (hb : B ⊆ A) : Accept U B := by
  rcases ha with rfl | ⟨p,hp,h⟩
  · exact Or.inl (Subset.antisymm hb (empty_subset _))
  · exact Or.inr ⟨p,hp,hb.trans h⟩

theorem not_accept_full (hE : E.Nonempty) (U : Finset ↥(active E)) : ¬ Accept U E := by
  rintro (h | ⟨p,_,h⟩)
  · exact hE.ne_empty h
  · obtain ⟨hp,_,hne⟩ := mem_filter.mp p.property
    obtain ⟨x,_,he⟩ := mem_image.mp hp
    exact hne (Subset.antisymm (he ▸ miss_sub E x) h)

theorem Accept.mem (ha : Accept U p.val) (hi : IsIdeal U) : p ∈ U := by
  rcases ha with h | ⟨q,hq,h⟩
  · exact ((mem_filter.mp p.property).2.1 h).elim
  · exact hi (show p ≤ q from h) hq

theorem block_nonempty (p : ↥(active E)) : (block E p.val).Nonempty := by
  obtain ⟨x,_,he⟩ := mem_image.mp (mem_filter.mp p.property).1
  exact ⟨x,mem_block.mpr he⟩

theorem colWeight_pos (hw : ∀ x, 0 < wt x) (p : ↥(active E)) :
    0 < colWeight wt E p := by
  obtain ⟨x,hx⟩ := block_nonempty p
  have hd := weight_gain wt (empty_subset _) (notMem_empty x) hx
  exact (hw x).trans_le ((Nat.le_add_right _ _).trans hd)

theorem expand_ideal [PartialOrder α] (he : ∀ I ∈ E, IsIdeal I)
    (U : Finset ↥(active E)) : IsIdeal (expand U) := by
  intro x y hxy hy
  refine mem_expand.mpr ((mem_expand.mp hy).down ?_)
  intro I hi
  obtain ⟨hi,hn⟩ := mem_miss.mp hi
  exact mem_miss.mpr ⟨hi,fun hm => hn (he _ hi hxy hm)⟩

theorem realize_ideal (E : Finset (Finset α)) (I : Finset α) :
    IsIdeal (realize E I) := by
  intro p q hpq hq
  exact mem_realize.mpr fun h => (mem_realize.mp hq) ((show p.val ⊆ q.val from hpq) h)

theorem expand_realize (hi : I ∈ E) : expand (realize E I) = I := by
  ext x
  rw [mem_expand]
  constructor
  · intro ha
    by_contra hn
    have hm := mem_miss.mpr ⟨hi,hn⟩
    rcases ha with he | ⟨p,hp,h⟩
    · exact notMem_empty _ (he ▸ hm)
    · exact (mem_realize.mp hp) (h hm)
  intro hx
  have hn : I ∉ miss E x := fun hm => (mem_miss.mp hm).2 hx
  by_cases h0 : miss E x = ∅
  · exact Or.inl h0
  have h1 : miss E x ≠ E := fun he => hn (he.symm ▸ hi)
  have hp : miss E x ∈ active E :=
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ x),h0,h1⟩
  exact Or.inr ⟨⟨miss E x,hp⟩,mem_realize.mpr hn,Subset.rfl⟩

theorem expand_eq (hi : IsIdeal U) :
    expand U = block E ∅ ∪ U.biUnion (fun p => block E p.val) := by
  ext x
  rw [mem_expand,mem_union,mem_block,mem_biUnion]
  constructor
  · intro ha
    by_cases h0 : miss E x = ∅
    · exact Or.inl h0
    have h1 : miss E x ≠ E := by
      intro he
      have hn : E.Nonempty := nonempty_iff_ne_empty.mpr (he ▸ h0)
      rw [he] at ha
      exact not_accept_full hn U ha
    have hp : miss E x ∈ active E :=
      mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ x),h0,h1⟩
    let p : ↥(active E) := ⟨miss E x,hp⟩
    exact Or.inr ⟨p,Accept.mem (p := p) ha hi,mem_block.mpr rfl⟩
  · rintro (h | ⟨p,hp,hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p,hp,(mem_block.mp hx).le⟩

theorem expand_weight (wt : α → ℕ) (hi : IsIdeal U) :
    weight wt (expand U) = weight wt (block E ∅) + weight (colWeight wt E) U := by
  have hd : Disjoint (block E ∅) (U.biUnion fun p => block E p.val) := by
    refine disjoint_left.mpr ?_
    intro x hx h
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp h
    exact (mem_filter.mp p.property).2.1 ((mem_block.mp hp).symm.trans (mem_block.mp hx))
  have hd' : (U : Set ↥(active E)).PairwiseDisjoint (fun p => block E p.val) := by
    intro p _ q _ hn
    exact disjoint_left.mpr fun x hx hy =>
      hn (Subtype.ext ((mem_block.mp hx).symm.trans (mem_block.mp hy)))
  rw [expand_eq hi,weight,sum_union hd,sum_biUnion hd']
  rfl

end Erdos1183.Terminal.Columns
