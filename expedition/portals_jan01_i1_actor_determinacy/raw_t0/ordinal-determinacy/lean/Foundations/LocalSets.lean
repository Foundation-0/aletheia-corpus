import Foundations.TestBound

/-! Upward and downward transfer for subsets of the chosen bound.
For the downward direction first descend to one intermediate model
containing the given set, then to the original model. -/
namespace UniversalDet.Foundations.Sealing
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Berkeley
variable {D M V W X A S B C Y P R t g : Z} {δ κ η α : Ord}
variable {s : OrdinaryTower D δ} {u : OrdinaryTower V δ}
variable (b : Board D Y δ D) (c : Board D Y δ V) (w : Board D Y δ W)

theorem up (hd : δ.toZFSet ∈ D) (r : RepresentsAll b.tower) (scores : SameScores b c)
    (hx : X ∈ D) (o : X.IsOrdinal) (xy : X ∈ Y) (fix : Fixed b.tower X)
    (fy : Fixed b.tower Y) (hs : S ∈ D) (sx : S ⊆ X) (fs : Fixed b.tower S) :
    Fixed c.tower S := by
  apply fixed_by_bits b c hd r fy
  · intro k j z hz
    have a := Persist.map_subset c.model.1 (c.tower.images k) (c.sub hs) (c.sub hx) sx hz
    have t := upper_image b c hd r scores hx o xy fix j k a
    let i := b.tower.images j
    exact (maps_ordinal i.elem b.ground.trans i.trans b.bound b.ordinal).isTransitive _
      ((i.elem.mem hx b.bound).mp xy) t
  intro f hf α e k l
  obtain ⟨j⟩ := b.some_index
  exact (up_bit b c scores hf e hs fs j k).trans (up_bit b c scores hf e hs fs j l).symm

theorem down (hd : δ.toZFSet ∈ D) (r : RepresentsAll b.tower) (scores : SameScores b c)
    (fy : Fixed b.tower Y) (scores' : SameScores b w)
    (sub : W ⊆ V) (stat : StationaryBelow W V δ)
    (eq : ∀ k j, (w.tower.images k).map Y = (b.tower.images j).map Y)
    (hs : S ∈ W) (sy : S ⊆ Y) (fs : Fixed c.tower S) : Fixed w.tower S := by
  apply fixed_by_bits b w hd r fy
  · intro k j
    rw [← eq k j]
    exact Persist.map_subset w.model.1 (w.tower.images k) hs (w.sub b.bound) sy
  intro f hf α e k l
  obtain ⟨j⟩ := c.some_index
  exact (down_bit b c w scores scores' sub stat hf e hs fs j k).trans
    (down_bit b c w scores scores' sub stat hf e hs fs j l).symm

theorem local_descent (hd : δ.toZFSet ∈ D) (r : RepresentsAll b.tower) (scores : SameScores b c)
    (fy : Fixed b.tower Y) (stat : StationaryBelow D V δ) (loc : Local b.tower V)
    (low : Y.rank < δ) (hs : S ∈ V) (sy : S ⊆ Y) (fs : Fixed c.tower S) :
    S ∈ D ∧ Fixed b.tower S := by
  obtain ⟨W,sub,_,sw,hw,u,l⟩ := loc S hs ((rank_mono sy).trans_lt low)
  let a : Board D Y δ W := ⟨b.ground,l.model,l.count,l.sub,l.old,b.limit,b.bound,
    b.ordinal,b.inhabited,u⟩
  have f := down b c a hd r scores fy (bridge_scores b a l) sub sw
    (l.image Y b.bound b.ordinal) hw sy fs
  have h := l.descend _ ⟨hw,fun _ x => b.ordinal.mem (sy x)⟩ f
  exact ⟨h,down b c b hd r scores fy (fun _ _ _ k => k) c.sub stat fy h sy fs⟩

end
end UniversalDet.Foundations.Sealing
