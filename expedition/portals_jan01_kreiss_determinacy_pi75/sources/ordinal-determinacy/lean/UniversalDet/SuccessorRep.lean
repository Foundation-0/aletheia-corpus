import UniversalDet.SuccessorSide

/-!
# Representing values in the opposite base

A value in a stage already belongs to the base as an ordinal. By
preservation of canonical images of ordinals, it lies in the image
of the same range bound for every base tower outcome.
-/
namespace UniversalDet.Successor.Side
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Iteration
variable {s : Presentation} {D U G H P R Y S : Z} {δ α : Ord} {N : Z → Expanded} {L : Language}
    (a : Side s U D P R G H Y δ N L) {f : Probe D Y δ}

include a in
theorem cap (h : α.toZFSet ∈ extension D G)
    (lt : ∀ k, α.toZFSet ∈ (a.base.tower.images k).map Y) :
    ∃ f : Probe D Y δ, f.Visible (extension D G) ∧ a.base.RepresentsAt f α := by
  obtain ⟨X,hx,η,small,e,he,onto,τ,hτ,g,hg,fn,rep⟩ := a.facts.reps _ h
  have m := a.base.model.1
  have top := (a.tag.large a.joint.left.generic).2.1.1
  have hi := m.trans _ top (Ordinal.toZFSet_mem_toZFSet_iff.mpr small)
  have hd := a.joint.left.ordinals hi
  obtain ⟨y,hy⟩ := a.base.inhabited
  let v := CountableIn (extension D G) η.toZFSet
  let w := CountableIn (extension D G) X
  let F := reindex v X w Y e g y
  have lt' : η.toZFSet.rank < δ := by rwa [Ordinal.rank_toZFSet]
  have shape : IsFunc (CountableIn D η.toZFSet) Y F := by
    rw [← a.base.same hd]
    exact reindex_fn _ _ fn hy
  let q : Probe D Y δ := ⟨_,F,hd,lt',shape⟩
  have vis : q.Visible (extension D G) :=
    reindex_in m (countable_in m hi) hx (countable_in m hx) (a.base.sub a.base.bound) he hg hy
  exact ⟨q,vis,(a.base.rep_iff vis).mpr
    (reindex_rep a.base.tower hi lt' hx he onto hg fn hτ (a.base.sub a.base.bound) hy rep lt)⟩

theorem persist (i : LocalIndex s D P R δ)
    (hf : f.Visible (extension D G)) (c : a.base.RepresentsAt f α) :
    (a.view i).RepresentsAt f α := by
  obtain ⟨k⟩ := a.base.some_index
  have old : α.toZFSet ∈ extension D G := (c k) ▸ a.base.score_old hf k
  have fn : IsFunc (CountableIn (extension D G) f.support) Y f.graph := by
    rw [a.base.same f.inside]
    exact f.fn
  exact ((a.view i).rep_iff (a.joint.sub i.val hf)).mpr
    ((a.preservation i).rep _ (a.base.sub f.inside) f.small _ (a.base.sub a.base.bound)
      a.base.ordinal a.small _ hf fn α old ((a.base.rep_iff hf).mp c))

theorem recover (i : LocalIndex s D P R δ) (hf : f.Visible (i.val.stage G H))
    (k : (a.view i).tower.Index) :
    ∃ g : Probe D Y δ, g.Visible (extension D G) ∧
      a.base.RepresentsAt g ((a.view i).score f k) := by
  have old := old_ordinal (a.joint.base i.val) ((a.view i).score_old hf k)
  apply a.cap old
  intro l
  have ord := a.base.ordinal
  have mem := a.inner.ordinals _ (a.base.sub a.base.bound) ord
  have eq := (a.preservation i).image _ ⟨mem,fun _ h => ord.mem h⟩ k l
  rw [← eq]
  exact (a.view i).score_lt hf k

theorem images (i : LocalIndex s D P R δ) (hs : OrdSet (N (extension D G)).carrier S) :
    Fixed (a.view i).tower S := by
  obtain ⟨u⟩ := a.base.some_index
  intro k l
  exact ((a.preservation i).image _ hs k u).trans ((a.preservation i).image _ hs l u).symm

theorem old_of_fixed (i : LocalIndex s D P R δ) (hs : OrdSet (i.val.stage G H) S)
    (h : Fixed (a.view i).tower S) : S ∈ extension D G :=
  (a.preservation i).descent _ hs
    ((a.view i).tower.common_old (a.view i).count hs.1 hs.2 h)

end
end UniversalDet.Successor.Side
