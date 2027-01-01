import Foundations.Predecessor
import Foundations.ProbeOrder
import UniversalDet.SuccessorExchange

/-! At one height, ordinal representation suffices to compute the
Galvin–Hajnal rank as the least possible generic value. -/
namespace UniversalDet.Foundations.GHCode
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration
variable {M B Y R : Z} {δ α : Ord} {f g : Probe M Y δ}
  (b : Board M Y δ M)

include b in
theorem represent (hd : δ.toZFSet ∈ M) (reps : RepresentsAll b.tower)
    (h : α.toZFSet ∈ M) (lt : ∀ k, α.toZFSet ∈ (b.tower.images k).map Y) :
    ∃ f : Probe M Y δ, f.Visible M ∧ b.RepresentsAt f α := by
  obtain ⟨X,hx,η,small,e,he,onto,τ,hτ,g,hg,fn,rep⟩ := reps _ h
  have m := b.ground
  have hi := m.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr small)
  obtain ⟨y,hy⟩ := b.inhabited
  let F := reindex (CountableIn M η.toZFSet) X (CountableIn M X) Y e g y
  have lt' : η.toZFSet.rank < δ := by rwa [Ordinal.rank_toZFSet]
  let q : Probe M Y δ := ⟨_,F,hi,lt',reindex_fn _ _ fn hy⟩
  have vis : q.Visible M :=
    reindex_in m (countable_in m hi) hx (countable_in m hx) b.bound he hg hy
  exact ⟨q,vis,(b.rep_iff vis).mpr
    (reindex_rep b.tower hi lt' hx he onto hg fn hτ b.bound hy rep lt)⟩

variable (hb : B ∈ M) (space : Space M omegaZ (rankIn M δ) Y B)
  (hr : R ∈ M) (edges : Edges M omegaZ Y B R)

include b hb space edges in
theorem edge (hf : f.Visible M) (hg : g.Visible M) :
    pair (label f) (label g) ∈ R ↔ ∀ k, b.score g k < b.score f k :=
  (edges _ (visible b.ground hb space hf) _ (visible b.ground hb space hg)).trans
    ((cmp_iff true b.ground hg hf).trans (b.gh_iff true hg hf))

include b hb space hr edges in
theorem upper (k : b.tower.Index) (hf : f.Visible M) (ha : α.toZFSet ∈ M)
    (le : b.score f k ≤ α) : Arena.Mark M B R ∅ ∅ (label f) α.toZFSet := by
  induction α using WellFoundedLT.induction generalizing f with
  | ind α ih =>
    apply Arena.ascend b.ground hb hr (visible b.ground hb space hf) ha (isOrdinal_toZFSet _)
    intro p hp e
    obtain ⟨g,hg,rfl⟩ := (space.mem b.ground hb).mp hp
    have lt := ((edge b hb space edges hf hg).mp e k).trans_le le
    exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr lt,ih _ lt hg (b.score_old hg k) le_rfl⟩

include b hb space edges in
theorem lower (hd : δ.toZFSet ∈ M) (reps : RepresentsAll b.tower)
    (hf : f.Visible M) (ha : α.toZFSet ∈ M)
    (h : Arena.Mark M B R ∅ ∅ (label f) α.toZFSet) : ∃ k, b.score f k ≤ α := by
  induction α using WellFoundedLT.induction generalizing f with
  | ind α ih =>
    by_contra! lt
    have bound : ∀ k, α.toZFSet ∈ (b.tower.images k).map Y := by
      intro k
      let j := b.tower.images k
      have o := maps_ordinal j.elem b.ground.trans j.trans b.bound b.ordinal
      exact o.isTransitive _ (b.score_lt hf k) (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt k))
    obtain ⟨g,hg,c⟩ := represent b hd reps ha bound
    have e := (edge b hb space edges hf hg).mpr (fun k => by rw [c k]; exact lt k)
    obtain ⟨t,ht,v⟩ := Arena.descend (visible b.ground hb space hf) ha h _
      (visible b.ground hb space hg) e
    have tm := b.ground.trans _ ha ht
    have eq := ((isOrdinal_toZFSet _).mem ht).toZFSet_rank_eq
    rw [← eq] at ht tm v
    have less := Ordinal.toZFSet_mem_toZFSet_iff.mp ht
    obtain ⟨k,u⟩ := ih _ less hg tm v
    exact (not_lt_of_ge u) ((c k).symm ▸ less)

end
end UniversalDet.Foundations.GHCode
