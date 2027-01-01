import Foundations.OrdinalTest

/-! The bounded first-order predicate detects independence of the image
of a set of ordinals, without assuming preservation between heights. -/
namespace UniversalDet.Foundations.GHCode
noncomputable section
open ZFSet Search.Code Search.Code.Small Search.Code.Listing Successor Forcing Iteration Order
variable {M S Y : Z} {δ α : Ord} (s : OrdinaryTower M δ)

theorem image_ordinal (m : ModelsZF M) (hs : OrdSet M S) (k : s.Index)
    {x : Z} (hx : x ∈ (s.images k).map S) : x.IsOrdinal := by
  have c : Expressible (fun _ (v : Fin 1 → Z) => ∀ z ∈ v 0, OrdinalTest z) := by
    unfold OrdinalTest
    firstOrder
  let j := s.images k
  have u := (c.transfer j.elem m.trans j.trans ![S] (by intro i; fin_cases i; exact hs.1)).mp
    (fun z h => ordinal_iff.mpr (hs.2 z h))
  exact ordinal_iff.mp (u x hx)

theorem bound_for (m : ModelsZF M) (reps : RepresentsAll s) (i : s.Index)
    (ha : α.toZFSet ∈ M) :
    ∃ Y ∈ M, Y.IsOrdinal ∧ Y.Nonempty ∧ ∀ k, α.toZFSet ∈ (s.images k).map Y := by
  obtain ⟨X,hx,η,_,e,_,_,τ,hτ,g,hg,fn,rep⟩ := reps _ ha
  have lt : ∀ k, α.toZFSet ∈ (s.images k).map τ.toZFSet := by
    intro k
    let j := s.images k
    have c : Expressible (fun _ (v : Fin 3 → Z) => IsFunc (v 0) (v 1) (v 2)) := by firstOrder
    have l := (c.transfer j.elem m.trans j.trans ![CountableIn M X,τ.toZFSet,g]
      (by intro u; fin_cases u; exact countable_in m hx; exact hτ; exact hg)).mp fn
    exact (pair_mem_prod.mp (l.1 (rep k))).2
  refine ⟨_,hτ,isOrdinal_toZFSet _,?_,lt⟩
  have c : Expressible (fun _ (v : Fin 1 → Z) => ∃ z ∈ v 0, z = z) := by firstOrder
  let j := s.images i
  obtain ⟨z,hz,_⟩ := (c.transfer j.elem m.trans j.trans ![τ.toZFSet]
    (by intro u; fin_cases u; exact hτ)).mpr ⟨_,lt i,rfl⟩
  exact ⟨z,hz⟩

variable (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
  (lim : IsSuccLimit δ) (hd : δ.toZFSet ∈ M) (reps : RepresentsAll s)

def board (hy : Y ∈ M) (o : Y.IsOrdinal) (ne : Y.Nonempty) : Board M Y δ M :=
  ⟨m.1,m,cnt,fun _ h => h,fun _ _ _ h => h,lim,hy,o,ne,s⟩

include m cnt lim hd reps in
theorem fixed_of_height (hs : OrdSet M S) (test : AtHeight M δ.toZFSet S) : Fixed s S := by
  suffices sub : ∀ k l, (s.images k).map S ⊆ (s.images l).map S from
    fun k l => ZFSet.ext (fun _ => ⟨fun h => sub k l h,fun h => sub l k h⟩)
  intro k l x hx
  have ord := image_ordinal s m.1 hs k hx
  rw [← ord.toZFSet_rank_eq] at hx ⊢
  have ha := old_ordinal s.base (s.target k
    ((s.images k).trans _ ((s.images k).elem.maps hs.1) hx))
  obtain ⟨Y,hy,o,ne,lt⟩ := bound_for s m.1 reps k ha
  let b := board s m cnt lim hy o ne
  obtain ⟨f,hf,c⟩ := represent b hd reps ha lt
  have v := (height_iff m.1 hd).mp test _ hy o ne
  rcases (bounded_iff b hd reps).mp v _ hf ⟨_,c⟩ with yes|no
  · have h : (b.score f l).toZFSet ∈ (s.images l).map S := (b.tests_iff true hf hs.1).mp yes l
    rwa [c l] at h
  have h : (b.score f k).toZFSet ∉ (s.images k).map S := (b.tests_iff false hf hs.1).mp no k
  rw [c k] at h
  exact (h hx).elim

include m cnt lim hd reps in
theorem height_of_fixed (hs : S ∈ M) (fixed : Fixed s S) : AtHeight M δ.toZFSet S := by
  apply (height_iff m.1 hd).mpr
  intro Y hy o ne
  let b := board s m cnt lim hy o ne
  apply (bounded_iff b hd reps).mpr
  rintro f hf ⟨α,c⟩
  obtain ⟨k⟩ := b.some_index
  by_cases h : α.toZFSet ∈ (s.images k).map S
  · left
    apply (b.tests_iff true hf hs).mpr
    intro l
    change (b.score f l).toZFSet ∈ (s.images l).map S
    rwa [c l,fixed l k]
  right
  apply (b.tests_iff false hf hs).mpr
  intro l
  change (b.score f l).toZFSet ∉ (s.images l).map S
  rwa [c l,fixed l k]

include m cnt lim hd reps in
theorem fixed_iff (hs : OrdSet M S) : AtHeight M δ.toZFSet S ↔ Fixed s S :=
  ⟨fixed_of_height s m cnt lim hd reps hs,height_of_fixed s m cnt lim hd reps hs.1⟩

end
end UniversalDet.Foundations.GHCode
