import Foundations.SignTransfer

/-! A probe with the next ordinal as codomain also tests the endpoint
of the original bound. A negative answer there rules out any increase
of the image bound, without testing functions of arbitrary rank. -/
namespace UniversalDet.Foundations.Sealing
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Berkeley
variable {D M V W X A S B C Y P R t g : Z} {δ κ η α : Ord}
variable {s : OrdinaryTower D δ} {u : OrdinaryTower V δ}
variable (b : Board D Y δ D) (c : Board D Y δ V) (w : Board D Y δ W)

theorem upper_image (hd : δ.toZFSet ∈ D) (r : RepresentsAll b.tower) (scores : SameScores b c)
    (hx : X ∈ D) (o : X.IsOrdinal) (xy : X ∈ Y) (fix : Fixed b.tower X)
    (j : b.tower.Index) (k : c.tower.Index) :
    (c.tower.images k).map X ⊆ (b.tower.images j).map X := by
  let i := b.tower.images j
  let u := c.tower.images k
  have oi := maps_ordinal i.elem b.ground.trans i.trans hx o
  have ou := maps_ordinal u.elem c.model.1.trans u.trans (c.sub hx) o
  have ha := old_ordinal b.tower.base (b.tower.target j
    (show (i.map X).rank.toZFSet ∈ i.target by rw [oi.toZFSet_rank_eq]; exact i.elem.maps hx))
  have p (t : b.tower.Index) : (i.map X).rank.toZFSet ∈ (b.tower.images t).map Y := by
    rw [oi.toZFSet_rank_eq,show i.map X = (b.tower.images t).map X from fix j t]
    exact ((b.tower.images t).elem.mem hx b.bound).mp xy
  obtain ⟨f,hf,e⟩ := GHCode.represent b hd r ha p
  have no : (i.map X).rank.toZFSet ∉ u.map X := by
    rw [show u.map X = (c.tower.images k).map X from rfl,up_bit b c scores hf e hx fix j k,
      oi.toZFSet_rank_eq]
    exact mem_irrefl _
  have le : (u.map X).rank ≤ (i.map X).rank := by
    apply le_of_not_gt
    intro lt
    have z := Ordinal.toZFSet_mem_toZFSet_iff.mpr lt
    rw [ou.toZFSet_rank_eq] at z
    exact no z
  have z := Limit.Packing.sub le
  rwa [ou.toZFSet_rank_eq,oi.toZFSet_rank_eq] at z

theorem fixed_by_bits (hd : δ.toZFSet ∈ D) (r : RepresentsAll b.tower)
    (fix : Fixed b.tower Y)
    (bound : ∀ k j, (c.tower.images k).map S ⊆ (b.tower.images j).map Y)
    (test : ∀ (f : Probe D Y δ), f.Visible D → ∀ α, b.RepresentsAt f α →
      ∀ k l, α.toZFSet ∈ (c.tower.images k).map S ↔ α.toZFSet ∈ (c.tower.images l).map S) :
    Fixed c.tower S := by
  have inc (k l : c.tower.Index) : (c.tower.images k).map S ⊆ (c.tower.images l).map S := by
    intro z hz
    obtain ⟨j⟩ := b.some_index
    have p := bound k j hz
    have o := b.tower.image_ordinals j b.bound (fun _ a => b.ordinal.mem a) z p
    rw [← o.toZFSet_rank_eq] at hz p ⊢
    have a := image_member_old b.tower ⟨b.bound,fun _ h => b.ordinal.mem h⟩ j p
    obtain ⟨f,hf,e⟩ := GHCode.represent b hd r a (fun i => by rwa [fix i j])
    exact (test f hf _ e k l).mp hz
  exact fun k l => ZFSet.ext fun _ => ⟨fun x => inc k l x,fun x => inc l k x⟩

end
end UniversalDet.Foundations.Sealing
