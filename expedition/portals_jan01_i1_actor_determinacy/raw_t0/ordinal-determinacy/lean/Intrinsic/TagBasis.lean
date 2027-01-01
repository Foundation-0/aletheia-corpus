import Intrinsic.Basic

/-! The disjoint union and the joining bijection on countable traces.
Two arbitrary distinct tags allow the same base in either order. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
variable {D I J U V X Y A B F G H P Q E i t x y z l r s w : Z}


def TagLaw (D X Y H : Z) :=
  IsMeasure D (prod (CountableIn D X) (CountableIn D Y)) H ∧
  First D (CountableIn D X) (CountableIn D Y) H (quasi D X) ∧
  Second D (CountableIn D X) (CountableIn D Y) H (quasi D Y) ∧
  FirstDiag D (CountableIn D X) (CountableIn D Y) H X ∧
  JointDiag D (CountableIn D X) (CountableIn D Y) H Y

namespace Tag

def base (l r X Y : Z) := im X (pair l) ∪ im Y (pair r)

def part (l X w : Z) := X.sep (fun x => pair l x ∈ w)
def separate (l r X Y w : Z) := pair (part l X w) (part r Y w)

def merge (D l r X Y w : Z) :=
  (base l r X Y).sep (fun z => ∃ s ∈ CountableIn D X, ∃ t ∈ CountableIn D Y,
    w = pair s t ∧ ((∃ x ∈ s, pair l x = z) ∨ ∃ y ∈ t, pair r y = z))

theorem element : z ∈ base l r X Y ↔
    (∃ x ∈ X, pair l x = z) ∨ ∃ y ∈ Y, pair r y = z := by
  rw [base,mem_union,im_iff,im_iff]

theorem base_mem (m : ModelsZF D) (hl : l ∈ D) (hr : r ∈ D) (hx : X ∈ D) (hy : Y ∈ D) :
    base l r X Y ∈ D :=
  m.un (im_mem m hx (f := pair l) (by model)) (im_mem m hy (f := pair r) (by model))

theorem separate_fn (m : ModelsZF D) (hl : l ∈ D) (hr : r ∈ D) (hx : X ∈ D) (hy : Y ∈ D) :
    Fn D (separate l r X Y) := by
  unfold Fn separate part
  model

theorem merge_fn (m : ModelsZF D) (hl : l ∈ D) (hr : r ∈ D) (hx : X ∈ D) (hy : Y ∈ D) :
    Fn D (merge D l r X Y) := by
  have a := base_mem m hl hr hx hy
  have b := countable_in m hx
  have c := countable_in m hy
  unfold Fn merge
  model

theorem left (ne : l ≠ r) : pair l x ∈ base l r X Y ↔ x ∈ X := by
  rw [element]
  refine ⟨?_,fun h => .inl ⟨x,h,rfl⟩⟩
  rintro (⟨_,h,e⟩ | ⟨_,_,e⟩)
  · exact (pair_inj.mp e).2 ▸ h
  · exact (ne (pair_inj.mp e).1.symm).elim

theorem right (ne : l ≠ r) : pair r y ∈ base l r X Y ↔ y ∈ Y := by
  rw [element]
  refine ⟨?_,fun h => .inr ⟨y,h,rfl⟩⟩
  rintro (⟨_,_,e⟩ | ⟨_,h,e⟩)
  · exact (ne (pair_inj.mp e).1).elim
  · exact (pair_inj.mp e).2 ▸ h

theorem part_small (m : ModelsZF D) (hl : l ∈ D) (hx : X ∈ D)
    (hw : w ∈ CountableIn D A) : part l X w ∈ CountableIn D X := by
  let f : Z → Z := fun z => ⋃₀ (X.sep fun x => pair l x = z)
  have hf : Fn D f := by unfold f; model
  have b := (countable_parts hw).1
  have a : part l X w ∈ D := by unfold part; apply Rel.sep m hx; model
  refine subset_count m (im_count m hw hf) a ?_ sep_subset
  intro x h
  obtain ⟨k,v⟩ := mem_sep.mp h
  apply im_iff.mpr
  refine ⟨_,v,?_⟩
  have eq : (X.sep fun t => pair l t = pair l x) = ({x} : Z) := by
    ext t
    rw [mem_sep,mem_singleton]
    exact ⟨fun e => (pair_inj.mp e.2).2,fun e => e.symm ▸ ⟨k,rfl⟩⟩
  unfold f
  rw [eq,sUnion_singleton]

theorem separate_mem (m : ModelsZF D) (hl : l ∈ D) (hr : r ∈ D) (hx : X ∈ D) (hy : Y ∈ D)
    (hw : w ∈ CountableIn D (base l r X Y)) :
    separate l r X Y w ∈ prod (CountableIn D X) (CountableIn D Y) :=
  pair_mem_prod.mpr ⟨part_small m hl hx hw,part_small m hr hy hw⟩

theorem merge_at (hs : s ∈ CountableIn D X) (ht : t ∈ CountableIn D Y) :
    merge D l r X Y (pair s t) = base l r s t := by
  ext z
  rw [merge,mem_sep,element,element]
  constructor
  · rintro ⟨_,_,_,_,_,e,p⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact p
  · intro p
    refine ⟨?_,_,hs,_,ht,rfl,p⟩
    rcases p with ⟨x,h,e⟩|⟨y,h,e⟩
    · exact .inl ⟨x,(countable_parts hs).2 h,e⟩
    · exact .inr ⟨y,(countable_parts ht).2 h,e⟩

theorem merge_mem (m : ModelsZF D) (dc : DC D) (hl : l ∈ D) (hr : r ∈ D)
    (hx : X ∈ D) (hy : Y ∈ D) (h : w ∈ prod (CountableIn D X) (CountableIn D Y)) :
    merge D l r X Y w ∈ CountableIn D (base l r X Y) := by
  obtain ⟨s,hs,t,ht,rfl⟩ := mem_prod.mp h
  rw [merge_at hs ht]
  apply combine_small m dc (base_mem m hl hr hx hy)
  · apply small_mono (im_count m hs (f := pair l) (by model))
    rintro z e
    obtain ⟨x,k,d⟩ := im_iff.mp e
    exact element.mpr (.inl ⟨_,(countable_parts hs).2 k,d⟩)
  · apply small_mono (im_count m ht (f := pair r) (by model))
    rintro z e
    obtain ⟨y,k,d⟩ := im_iff.mp e
    exact element.mpr (.inr ⟨_,(countable_parts ht).2 k,d⟩)

theorem separate_merge (ne : l ≠ r) (h : w ∈ prod (CountableIn D X) (CountableIn D Y)) :
    separate l r X Y (merge D l r X Y w) = w := by
  obtain ⟨s,hs,t,ht,rfl⟩ := mem_prod.mp h
  rw [merge_at hs ht]
  apply pair_inj.mpr
  constructor
  · ext x
    rw [part,mem_sep,left ne,and_iff_right_of_imp]
    exact fun h => (countable_parts hs).2 h
  · ext y
    rw [part,mem_sep,right ne,and_iff_right_of_imp]
    exact fun h => (countable_parts ht).2 h

theorem merge_separate (m : ModelsZF D) (hl : l ∈ D) (hr : r ∈ D) (hx : X ∈ D)
    (hy : Y ∈ D) (hw : w ∈ CountableIn D (base l r X Y)) :
    merge D l r X Y (separate l r X Y w) = w := by
  rw [separate,merge_at (part_small m hl hx hw) (part_small m hr hy hw)]
  ext z
  rw [element]
  constructor
  · rintro (⟨_,h,rfl⟩|⟨_,h,rfl⟩) <;> exact (mem_sep.mp h).2
  · intro k
    rcases element.mp ((countable_parts hw).2 k) with ⟨x,h,rfl⟩|⟨y,h,rfl⟩
    · exact .inl ⟨x,mem_sep.mpr ⟨h,k⟩,rfl⟩
    · exact .inr ⟨y,mem_sep.mpr ⟨h,k⟩,rfl⟩

end Tag

end
end UniversalDet.Intrinsic
