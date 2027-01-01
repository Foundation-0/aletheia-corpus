import UniversalDet.SuccessorRep

/-!
# Transferring comparisons and tests

Both sides are at the same height with the same ordinal bound, and
the corresponding graphs are visible in the two stages under review.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing
variable {s : Presentation} {D U G H P R Y Z' : Z} {δ : Ord} {N : Z → Expanded} {L : Language}

theorem Board.minimum {M : Z} (v : Board D Y δ M) (f : Probe D Y δ) :
    ∃ k, ∀ l, v.score f k ≤ v.score f l := by
  obtain ⟨u⟩ := v.some_index
  suffices ∀ α : Ord, (∃ i, v.score f i = α) →
      ∃ k, ∀ l, v.score f k ≤ v.score f l from this _ ⟨u,rfl⟩
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rintro ⟨i,rfl⟩
    by_cases h : ∀ l, v.score f i ≤ v.score f l
    · exact ⟨i,h⟩
    obtain ⟨l,k⟩ := not_forall.mp h
    exact ih _ (lt_of_not_ge k) ⟨l,rfl⟩

namespace Side
variable (a : Side s U D P R G H Y δ N L) (b : Side s U D P R H G Y δ N L)
    (i j : LocalIndex s D P R δ) {f g : Probe D Y δ}
include a b

theorem compare (strict : Bool)
    (fi : f.Visible (i.val.stage G H)) (gi : g.Visible (i.val.stage G H))
    (fj : f.Visible (j.val.stage H G)) (gj : g.Visible (j.val.stage H G)) :
    (∀ k, compares strict ((a.view i).score f k) ((a.view i).score g k)) ↔
    (∀ k, compares strict ((b.view j).score f k) ((b.view j).score g k)) :=
  ((a.view i).gh_iff strict fi gi).symm.trans
    ((a.joint.club_iff i.val j.val a.splices (a.high i.val) (b.high j.val)
      (a.base.ground.un f.inside g.inside) ((a.view i).comparison_in strict fi gi)
      ((b.view j).comparison_in strict fj gj) sep_subset).trans
        ((b.view j).gh_iff strict fj gj))

theorem test (yes : Bool)
    (fi : f.Visible (i.val.stage G H)) (si : Z' ∈ i.val.stage G H)
    (fj : f.Visible (j.val.stage H G)) (sj : Z' ∈ j.val.stage H G) :
    Tests yes (i.val.stage G H) f Z' ↔ Tests yes (j.val.stage H G) f Z' :=
  a.joint.club_iff i.val j.val a.splices (a.high i.val) (b.high j.val)
    f.inside ((a.view i).preimage_in yes fi si) ((b.view j).preimage_in yes fj sj) sep_subset

theorem shift {α : Ord} (hf : f.Visible (extension D H))
    (rep : b.base.RepresentsAt f α)
    (fi : f.Visible (i.val.stage G H)) (fail : ¬(a.view i).Constant f) :
    ∃ (g : Probe D Y δ) (β : Ord), g.Visible (extension D G) ∧
      a.base.RepresentsAt g β ∧ (∀ l, β ≤ (a.view i).score f l) ∧
      ∃ j : LocalIndex s D P R δ, g.Visible (j.val.stage H G) ∧
        ¬(b.view j).Constant g ∧ ∃ k, (b.view j).score g k < α := by
  obtain ⟨k,least⟩ := (a.view i).minimum f
  obtain ⟨g,hg,r⟩ := a.recover i fi k
  obtain ⟨j,gj⟩ := b.appears hg
  have gi : g.Visible (i.val.stage G H) := a.joint.sub i.val hg
  have fj : f.Visible (j.val.stage H G) := b.joint.sub j.val hf
  have fixG := a.persist i hg r
  have fixF := b.persist j hf rep
  have close : ¬ ∀ l, (b.view j).score g l < (b.view j).score f l := by
    intro h
    have strict : (a.view i).score g k < (a.view i).score f k :=
      (a.compare b i j true gi fi gj fj).mpr h k
    exact (fixG k).not_lt strict
  have diff : ¬ ∀ l, (b.view j).score f l ≤ (b.view j).score g l := by
    intro h
    have h' : ∀ l, (a.view i).score f l ≤ (a.view i).score g l :=
      (a.compare b i j false fi gi fj gj).mpr h
    exact fail ⟨_,fun l => le_antisymm ((h' l).trans_eq (fixG l)) (least l)⟩
  obtain ⟨l,hl⟩ := not_forall.mp diff
  have lt := (lt_of_not_ge hl).trans_eq (fixF l)
  have bad : ¬(b.view j).Constant g := by
    rintro ⟨γ,h⟩
    apply close
    intro z
    rw [h z,fixF z,← h l]
    exact lt
  exact ⟨g,_,hg,r,least,j,gj,bad,l,lt⟩

end Side
end
end UniversalDet.Successor
