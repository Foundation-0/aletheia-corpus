import Continuum.MixedTowers
namespace CanonicalContinuum.Long
noncomputable section
open ZFSet UniversalDet UniversalDet.Search.Code UniversalDet.Search.Code.Small
open UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Successor
variable {s₀ s₁ : Presentation} {U D G H P R Q T X A Y S : Z} {δ α β η : UniversalDet.Ord}
open UniversalDet.Foundations UniversalDet.Foundations.Berkeley
namespace Mixed
variable (a : Mixed s₀ s₁ U D G P R H Q T Y δ) (b : Mixed s₁ s₀ U D H Q T G P R Y δ)
variable {f g : Probe D Y δ} {Z' : Z}

include a in
theorem cap (h : α.toZFSet ∈ extension D G)
    (lt : ∀ k, α.toZFSet ∈ (a.base.tower.images k).map Y) :
    ∃ f : Probe D Y δ, f.Visible (extension D G) ∧ a.base.RepresentsAt f α := by
  obtain ⟨X,hx,η,small,e,he,onto,τ,hτ,g,hg,fn,rep⟩ := a.reps _ h
  have m := a.base.model.1
  have top := (a.tag.large a.joint.left.present.generic).2.1.1
  have hi := m.trans _ top (Ordinal.toZFSet_mem_toZFSet_iff.mpr small)
  have hd := a.joint.left.present.ordinals hi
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

theorem persist (i : LocalIndex s₁ D Q T δ)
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

theorem recover (i : LocalIndex s₁ D Q T δ) (hf : f.Visible (i.val.stage G H))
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

theorem images (i : LocalIndex s₁ D Q T δ) (hs : OrdSet (N (extension D G)).carrier S) :
    Fixed (a.view i).tower S := by
  obtain ⟨u⟩ := a.base.some_index
  intro k l
  exact ((a.preservation i).image _ hs k u).trans ((a.preservation i).image _ hs l u).symm

variable (i : LocalIndex s₁ D Q T δ) (j : LocalIndex s₀ D P R δ)
include a b

theorem compare (strict : Bool)
    (fi : f.Visible (i.val.stage G H)) (gi : g.Visible (i.val.stage G H))
    (fj : f.Visible (j.val.stage H G)) (gj : g.Visible (j.val.stage H G)) :
    (∀ k, compares strict ((a.view i).score f k) ((a.view i).score g k)) ↔
    (∀ k, compares strict ((b.view j).score f k) ((b.view j).score g k)) :=
  ((a.view i).gh_iff strict fi gi).symm.trans
    ((a.joint.club_iff i.val j.val (a.high i.val) (b.high j.val)
      (a.base.ground.un f.inside g.inside) ((a.view i).comparison_in strict fi gi)
      ((b.view j).comparison_in strict fj gj) sep_subset).trans
        ((b.view j).gh_iff strict fj gj))

theorem test (yes : Bool)
    (fi : f.Visible (i.val.stage G H)) (si : Z' ∈ i.val.stage G H)
    (fj : f.Visible (j.val.stage H G)) (sj : Z' ∈ j.val.stage H G) :
    Tests yes (i.val.stage G H) f Z' ↔ Tests yes (j.val.stage H G) f Z' :=
  a.joint.club_iff i.val j.val (a.high i.val) (b.high j.val)
    f.inside ((a.view i).preimage_in yes fi si) ((b.view j).preimage_in yes fj sj) sep_subset

theorem shift {α : UniversalDet.Ord} (hf : f.Visible (extension D H))
    (rep : b.base.RepresentsAt f α)
    (fi : f.Visible (i.val.stage G H)) (fail : ¬(a.view i).Constant f) :
    ∃ (g : Probe D Y δ) (β : UniversalDet.Ord), g.Visible (extension D G) ∧
      a.base.RepresentsAt g β ∧ (∀ l, β ≤ (a.view i).score f l) ∧
      ∃ j : LocalIndex s₀ D P R δ, g.Visible (j.val.stage H G) ∧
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

end Mixed
end
end CanonicalContinuum.Long
