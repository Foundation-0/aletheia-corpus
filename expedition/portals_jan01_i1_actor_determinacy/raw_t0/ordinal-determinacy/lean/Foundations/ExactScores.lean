import Foundations.ActionReduction

/-! On a subset-closed cut, constant scores agree as ordinals.
Reuse the persistence induction with the direct least-upper-bound
argument available when every visible probe is old. -/
namespace UniversalDet.Foundations.Agreement
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {D M V X Y S A : Z} {δ θ α : Ord}
variable (b : Board D Y δ D) (c : Board D Y δ M) (h : ClosedUnderSubsets D M)
  (r : RepresentsAll b.tower) (t : RepresentsAll c.tower)
  (hd : δ.toZFSet ∈ D) (small : ∀ X ∈ M, X.rank < δ → X ∈ D)
include b c h r hd

theorem least : Persist.LeastUpper (M := M) b := by
  rintro f hf ⟨γ,e⟩ g hg ub
  have v := seen b.ground h b.bound g hg
  apply (club_iff b.ground c.sub h (b.ground.un f.inside g.inside)).mp
  apply (b.gh_iff false hf v).mpr
  intro k
  change b.score f k ≤ b.score g k
  rw [e k]
  by_contra! lt
  have bound (j) : (b.score g k).toZFSet ∈ (b.tower.images j).map Y := by
    have m := b.score_lt hf j
    rw [e j] at m
    let a := b.tower.images j
    exact (maps_ordinal a.elem b.ground.trans a.trans b.bound b.ordinal).isTransitive _ m
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  obtain ⟨p,hp,l⟩ := GHCode.represent b hd r (b.score_old v k) bound
  have a : GH true D p f := (b.gh_iff true hp hf).mpr (fun i => by
    change b.score p i < b.score f i
    rwa [l i,e i])
  have now := ub p hp ⟨_,l⟩ a
  have bad : b.score p k < b.score g k :=
    (b.gh_iff true hp v).mp ((club_iff b.ground c.sub h (b.ground.un p.inside g.inside)).mpr now) k
  exact (ne_of_lt bad) (l k)

include t small

theorem exact_score {f : Probe D Y δ} (hf : f.Visible D) :
    b.RepresentsAt f α ↔ c.RepresentsAt f α := by
  have go {γ : Ord} (e : b.RepresentsAt f γ) : c.RepresentsAt f γ := by
    obtain ⟨j⟩ := b.some_index
    exact Persist.preserve b c hd r t (least b c h r hd) hf ((e j) ▸ b.score_old hf j) e
  refine ⟨go,fun e => ?_⟩
  obtain ⟨γ,k⟩ := (constants b c h (full b hd r (fun _ w _ => w))
    (full c (c.sub hd) t small) hf).mpr ⟨α,e⟩
  obtain ⟨j⟩ := c.some_index
  exact ((go k j).symm.trans (e j)) ▸ k

end
end UniversalDet.Foundations.Agreement
