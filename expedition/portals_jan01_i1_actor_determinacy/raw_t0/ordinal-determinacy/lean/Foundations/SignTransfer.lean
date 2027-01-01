import Foundations.LocalBridge

/-! Read a bit in either model through an old representative.
There is no bound assumption on the ambient image in this step. -/
namespace UniversalDet.Foundations.Sealing
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Berkeley
variable {D M V W X A S B C Y P R t g : Z} {δ κ η α : Ord}
variable {s : OrdinaryTower D δ} {u : OrdinaryTower V δ}
variable (b : Board D Y δ D) (c : Board D Y δ V) (w : Board D Y δ W)

def SameScores (b : Board D Y δ D) (c : Board D Y δ V) :=
  ∀ (f : Probe D Y δ), f.Visible D → ∀ α, b.RepresentsAt f α → c.RepresentsAt f α

theorem bridge_scores (l : Bridge D W δ b.tower w.tower) : SameScores b w := by
  intro f hf α h
  obtain ⟨j⟩ := b.some_index
  exact (w.rep_iff (f := f) (w.sub hf)).mpr
    (l.stable _ b.bound b.ordinal b.inhabited f hf α ((h j) ▸ b.score_old hf j) ((b.rep_iff hf).mp h))

theorem bit (f : Probe D Y δ) (hf : f.Visible V) (e : c.RepresentsAt f α)
    (hs : S ∈ V) (fix : Fixed c.tower S) (k : c.tower.Index) (yes : Bool) :
    sign yes α.toZFSet ((c.tower.images k).map S) → Tests yes V f S := by
  intro t
  apply (c.tests_iff yes hf hs).mpr
  intro j
  rwa [e j,fix j k]

theorem up_bit (scores : SameScores b c) {f : Probe D Y δ} (hf : f.Visible D)
    (h : b.RepresentsAt f α) (hs : S ∈ D) (fix : Fixed b.tower S)
    (j : b.tower.Index) (k : c.tower.Index) :
    α.toZFSet ∈ (c.tower.images k).map S ↔ α.toZFSet ∈ (b.tower.images j).map S := by
  have p (yes : Bool) (x : sign yes α.toZFSet ((b.tower.images j).map S)) :=
    Persist.transfer_sign b c hf hs yes (bit b f hf h hs fix j yes x)
      ((c.rep_iff (f := f) (c.sub hf)).mp (scores f hf α h)) k
  exact ⟨fun z => Classical.byContradiction (fun n => (show α.toZFSet ∉ (c.tower.images k).map S
    from p false n) z),p true⟩

theorem down_bit (scores : SameScores b c) (scores' : SameScores b w)
    (sub : W ⊆ V) (stat : StationaryBelow W V δ)
    {f : Probe D Y δ} (hf : f.Visible D) (h : b.RepresentsAt f α)
    (hs : S ∈ W) (fix : Fixed c.tower S) (j : c.tower.Index) (k : w.tower.Index) :
    α.toZFSet ∈ (w.tower.images k).map S ↔ α.toZFSet ∈ (c.tower.images j).map S := by
  have p (yes : Bool) (x : sign yes α.toZFSet ((c.tower.images j).map S)) :
      sign yes α.toZFSet ((w.tower.images k).map S) := by
    have e := bit c f (c.sub hf) (scores f hf α h) (sub hs) fix j yes x
    have a := stat _ (w.sub f.inside) f.small _
      (w.preimage_in yes (f := f) (w.sub hf) hs) (by rw [w.same f.inside]; exact sep_subset) e
    have z := (w.tests_iff yes (f := f) (w.sub hf) hs).mp a k
    rwa [scores' f hf α h k] at z
  exact ⟨fun z => Classical.byContradiction (fun n => (show α.toZFSet ∉ (w.tower.images k).map S
    from p false n) z),p true⟩

end
end UniversalDet.Foundations.Sealing
