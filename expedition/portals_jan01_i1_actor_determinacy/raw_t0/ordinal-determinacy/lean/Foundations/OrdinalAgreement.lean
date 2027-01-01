import Foundations.ExactScores

/-! The two tower families have the same ordinal image bound,
including when that bound lies far above the tower height. -/
namespace UniversalDet.Foundations.Agreement
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {D M V X Y S A : Z} {δ θ α : Ord}

theorem same_image (b : Board D Y δ D) (c : Board D Y δ M) (h : ClosedUnderSubsets D M)
    (r : RepresentsAll b.tower) (t : RepresentsAll c.tower)
    (hd : δ.toZFSet ∈ D) (small : ∀ X ∈ M, X.rank < δ → X ∈ D)
    (x : Fixed b.tower Y) (y : Fixed c.tower Y) (j : b.tower.Index) (k : c.tower.Index) :
    (b.tower.images j).map Y = (c.tower.images k).map Y := by
  ext z
  constructor
  · intro hz
    have o := (maps_ordinal (b.tower.images j).elem b.ground.trans
      (b.tower.images j).trans b.bound b.ordinal).mem hz
    rw [← o.toZFSet_rank_eq] at hz ⊢
    have a := Berkeley.image_member_old b.tower ⟨b.bound,fun _ u => b.ordinal.mem u⟩ j hz
    obtain ⟨f,hf,l⟩ := GHCode.represent b hd r a (fun i => by rwa [x i j])
    have e := (exact_score b c h r t hd small hf).mp l
    have u := c.score_lt (f := f) (c.sub hf) k
    rwa [e k] at u
  · intro hz
    have o := (maps_ordinal (c.tower.images k).elem c.model.1.trans
      (c.tower.images k).trans (c.sub c.bound) c.ordinal).mem hz
    rw [← o.toZFSet_rank_eq] at hz ⊢
    have a := Berkeley.image_member_old c.tower ⟨c.sub c.bound,fun _ u => c.ordinal.mem u⟩ k hz
    obtain ⟨f,hf,l⟩ := full c (c.sub hd) t small _ a (fun i => by rwa [y i k])
    have d := seen b.ground h b.bound f hf
    have e := (exact_score b c h r t hd small d).mpr l
    have u := b.score_lt d j
    rwa [e j] at u

end
end UniversalDet.Foundations.Agreement
