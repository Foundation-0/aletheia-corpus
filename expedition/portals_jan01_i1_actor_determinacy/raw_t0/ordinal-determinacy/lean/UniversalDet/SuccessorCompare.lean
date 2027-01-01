import UniversalDet.SuccessorProbe

/-!
# Actual Galvin–Hajnal comparisons at one height

The joint support is the union. Its seed restricts to the two original
seeds, and the relation on old arguments is a set in every model that
contains both graphs. Both strict and weak comparison are needed.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Iteration
variable {M D X U Y : Z} {δ : Ord}

def Restricts (U a x : Z) :=
  (∀ z ∈ x, z ∈ U ∧ z ∈ a) ∧ ∀ z ∈ a, z ∈ U → z ∈ x

theorem Restricts.unique {x y a : Z} (l : Restricts U a x) (r : Restricts U a y) : x = y := by
  ext z
  exact ⟨fun k => r.2 _ (l.1 _ k).2 (l.1 _ k).1,fun k => l.2 _ (r.1 _ k).2 (r.1 _ k).1⟩

theorem restrict_seed (m : ModelsZF M) (j : Image M) (hx : X ∈ M)
    (hu : U ∈ M) (sub : X ⊆ U) :
    Restricts (j.map X) (imageSupport j.map U) (imageSupport j.map X) := by
  constructor
  · intro z hz
    obtain ⟨x,rfl⟩ := mem_range.mp hz
    exact ⟨(j.elem.mem (m.trans _ hx x.property) hx).mp x.property,
      mem_range.mpr ⟨⟨x.val,sub x.property⟩,rfl⟩⟩
  intro z hz k
  obtain ⟨x,rfl⟩ := mem_range.mp hz
  exact mem_range.mpr ⟨⟨x.val,(j.elem.mem (m.trans _ hu x.property) hx).mpr k⟩,rfl⟩

def rel (strict : Bool) (r s : Z) := if strict then r ∈ s else r ∈ s ∨ r = s
def compares (strict : Bool) (α β : Ord) := if strict then α < β else α ≤ β

theorem rel_ord (strict : Bool) (α β : Ord) :
    rel strict α.toZFSet β.toZFSet ↔ compares strict α β := by
  cases strict
  · simp only [rel,compares,Bool.false_eq_true,↓reduceIte,Ordinal.toZFSet_mem_toZFSet_iff,
      Ordinal.toZFSet_injective.eq_iff]
    exact le_iff_lt_or_eq.symm
  · exact Ordinal.toZFSet_mem_toZFSet_iff

def CompareAt (strict : Bool) (X V f U W g Y a : Z) :=
  ∃ x ∈ V, ∃ y ∈ W, Restricts X a x ∧ Restricts U a y ∧
    ∃ r ∈ Y, ∃ t ∈ Y, pair x r ∈ f ∧ pair y t ∈ g ∧ rel strict r t

def comparison (strict : Bool) (f g : Probe D Y δ) :=
  (CountableIn D (f.support ∪ g.support)).sep (CompareAt strict
    f.support (CountableIn D f.support) f.graph
    g.support (CountableIn D g.support) g.graph Y)

def GH (strict : Bool) (M : Z) (f g : Probe D Y δ) :=
  OnClub M (f.support ∪ g.support) (comparison strict f g)

namespace Board
variable (b : Board D Y δ M) {f g : Probe D Y δ} (strict : Bool)
include b

theorem comparison_in (hf : f.Visible M) (hg : g.Visible M) :
    comparison strict f g ∈ M := by
  have code : Expressible (fun _ (v : Option (Fin 7) → Z) =>
      CompareAt strict (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3))
        (v (some 4)) (v (some 5)) (v (some 6)) (v none)) := by
    cases strict <;> simp only [CompareAt,Restricts,rel,Bool.false_eq_true,↓reduceIte] <;> firstOrder
  have d := b.ground
  exact code.sep b.model.1 (b.sub (countable_in d (d.un f.inside g.inside)))
    ![f.support,CountableIn D f.support,f.graph,g.support,CountableIn D g.support,g.graph,Y] (by
      intro i; fin_cases i
      · exact b.sub f.inside
      · exact b.sub (countable_in d f.inside)
      · exact hf
      · exact b.sub g.inside
      · exact b.sub (countable_in d g.inside)
      · exact hg
      · exact b.sub b.bound)

theorem cmp_seed (hf : f.Visible M) (hg : g.Visible M) (k : b.tower.Index) :
    imageSupport (b.tower.images k).map (f.support ∪ g.support) ∈
      (b.tower.images k).map (comparison strict f g) ↔
      compares strict (b.score f k) (b.score g k) := by
  let j := b.tower.images k
  let A := f.support ∪ g.support
  have hm := b.ground.un f.inside g.inside
  have lt : A.rank < δ := by
    unfold A
    rw [rank_union]
    exact max_lt f.small g.small
  have code : Expressible (fun _ (v : Fin 9 → Z) =>
      ∀ a ∈ v 7, a ∈ v 8 ↔ CompareAt strict (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) a) := by
    cases strict <;> simp only [CompareAt,Restricts,rel,Bool.false_eq_true,↓reduceIte] <;> firstOrder
  have hv : InModel M ![f.support,CountableIn D f.support,f.graph,g.support,
      CountableIn D g.support,g.graph,Y,CountableIn D A,comparison strict f g] := by
    intro i; fin_cases i
    · exact b.sub f.inside
    · exact b.sub (countable_in b.ground f.inside)
    · exact hf
    · exact b.sub g.inside
    · exact b.sub (countable_in b.ground g.inside)
    · exact hg
    · exact b.sub b.bound
    · exact b.sub (countable_in b.ground hm)
    · exact b.comparison_in strict hf hg
  have test : ∀ a ∈ CountableIn D A, a ∈ comparison strict f g ↔ CompareAt strict
      f.support (CountableIn D f.support) f.graph g.support (CountableIn D g.support)
        g.graph Y a := fun _ h => mem_sep.trans (and_iff_right h)
  have seed : imageSupport j.map A ∈ j.map (CountableIn D A) := by
    rw [← b.same hm]
    exact b.tower.domain A (b.sub hm) lt k
  refine ((code.transfer j.elem b.model.1.trans j.trans _ hv).mp test _ seed).trans ?_
  have l := restrict_seed b.model.1 j (b.sub f.inside) (b.sub hm)
    (fun _ h => mem_union.mpr (.inl h))
  have r := restrict_seed b.model.1 j (b.sub g.inside) (b.sub hm)
    (fun _ h => mem_union.mpr (.inr h))
  rw [← rel_ord]
  constructor
  · rintro ⟨x,_,y,_,lx,ry,u,_,v,_,fu,gv,lt'⟩
    obtain rfl := l.unique lx
    obtain rfl := r.unique ry
    obtain rfl := ((b.lifted hf k).2 _ (b.domain f k)).unique (b.score_entry hf k) fu
    obtain rfl := ((b.lifted hg k).2 _ (b.domain g k)).unique (b.score_entry hg k) gv
    exact lt'
  exact fun h => ⟨_,b.domain f k,_,b.domain g k,l,r,_,b.score_lt hf k,_,b.score_lt hg k,
    b.score_entry hf k,b.score_entry hg k,h⟩

theorem gh_iff (hf : f.Visible M) (hg : g.Visible M) :
    GH strict M f g ↔ ∀ k, compares strict (b.score f k) (b.score g k) := by
  have hm := b.ground.un f.inside g.inside
  have lt : (f.support ∪ g.support).rank < δ :=
    (rank_union _ _).trans_lt (max_lt f.small g.small)
  have sub : comparison strict f g ⊆ CountableIn M (f.support ∪ g.support) := by
    rw [b.same hm]
    exact sep_subset
  exact (seed_iff b.model (b.sub hm) b.limit lt b.tower
    (b.comparison_in strict hf hg) sub).trans (forall_congr' (b.cmp_seed strict hf hg))

end Board
end
end UniversalDet.Successor
