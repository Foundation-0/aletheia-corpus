import Erdos1183.CleanLidSeals
import Erdos1183.CleanLidContinue

/-!
All historical cutoffs are retained. This lets a terminal test on
one band stop its corrections at the last protected epoch while
using the final sign prefix. Expired groups need no further draws.
-/
namespace Erdos1183.World
open Finset Law Near Near.Schedule Near.Remote Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S T L : Finset ℕ} {J D C t u i : ℕ}
    {R Q : Record} {K : Type}

theorem Record.before_shorter (R : Record) (D : ℕ) (hu : u ≤ t) :
    (R.before D t).before D u = R.before D u := by
  have hs : ((R.before D t).before D u).super = (R.before D u).super := by
    funext j x
    by_cases hj : j < u
    · simp only [before,ite_eq_left hj,ite_eq_left (hj.trans_le hu)]
    simp only [before,ite_eq_right hj]
  have ht : ((R.before D t).before D u).trial = (R.before D u).trial := by
    funext j l x
    by_cases hj : j < u
    · simp only [before,ite_eq_left hj,ite_eq_left (hj.trans_le hu)]
    simp only [before,ite_eq_right hj]
  have hd : ((R.before D t).before D u).signBit = (R.before D u).signBit := by
    simp [before]
  exact (congrArg (fun d => Record.mk R.base d ((R.before D t).before D u).super
    ((R.before D t).before D u).trial) hd).trans
    (congrArg₂ (Record.mk R.base (R.before D u).signBit) hs ht)

namespace Lid

def Past (P : World) (S : Finset ℕ) (C t : ℕ) (R : Record) :=
  ∀ u, epoch P.B u = u → u ≤ t → Patrol P S C u R

theorem oldSigns_here (P : World) (t : ℕ) : OldSigns P (assign t) t :=
  fun U _ hu => assign_mono ((Nat.le_add_right U _).trans hu)

namespace Past

theorem initial (P : World) (S : Finset ℕ) (C : ℕ) (R : Record) : Past P S C (P.B+1) R := by
  intro u he hu
  have hh : P.B < u := he ▸ epoch_gt P.B u
  have he' : u = P.B+1 := by omega
  rw [he']
  exact Patrol.initial ..

theorem current (h : Past P S C t R) (ht : epoch P.B t = t) : Patrol P S C t R :=
  h _ ht le_rfl

theorem transfer (h : Past P S C t R) (hd : OldSigns P D t)
    (he : Record.view S (R.before D t) = Record.view S (Q.before D t)) : Past P S C t Q := by
  intro u hu ht
  refine (h _ hu ht).transfer (D := D) (fun i hi hh => hd i hi (hh.trans ht)) ?_
  rw [← R.before_shorter D ht,← Q.before_shorter D ht]
  exact Record.view_iff.mpr fun x hx => Record.Same.restrict_before
    (Record.view_iff.mp he x hx) _ _

theorem sign_step (h : Past P S C t R) (hd : OldSigns P D t)
    (hi : D ≤ i) (z : P.Signs S i → Bool) : Past P S C t (P.addSign S i R z) :=
  h.transfer hd (congrArg (Record.view S) (addSign_before hi).symm)

theorem advance (h : Past P S C J R) (hj : epoch P.B J = J)
    (he : Q.before (assign J) J = R.before (assign J) J)
    (hc : Patrol P S C (nextEpoch J) Q) : Past P S C (nextEpoch J) Q := by
  intro u hu ht
  rcases ht.eq_or_lt with rfl|ht
  · exact hc
  exact h.transfer (oldSigns_here P J) (congrArg (Record.view S) he.symm)
    u hu (earlier_of_lt hj hu ht)

theorem stitch (a : P.Partition S (slab J) K)
    {f : K → Record} (h : ∀ k, Past P (a.part k) C (nextEpoch J) (f k)) :
    Past P S C (nextEpoch J) (a.stitch f) := by
  intro u hu ht
  have hv : first P.B (indexAt P.B u) = u := hu
  cases he : indexAt P.B u with
  | zero =>
    rw [he,first] at hv
    rw [← hv]
    exact Patrol.initial ..
  | succ n =>
    rw [he,first] at hv
    have hj : first P.B n ≤ J := by
      have hh := hv.le.trans ht
      unfold nextEpoch at hh
      omega
    refine hv ▸ Patrol.merge (epoch_first P.B n) ?_
    intro x hx
    have hw : Patrol P (a.part (a.atSite x)) C (nextEpoch (first P.B n)) (f (a.atSite x)) :=
      h _ _ (epoch_first P.B (n+1)) (hv.le.trans ht)
    have hq := hw.same (Q := a.stitch f) (Record.view_iff.mpr fun _ hy => (a.site hy).symm)
    refine ⟨a.part (a.atSite x),?_,hq⟩
    intro y hy
    obtain ⟨hy,z,hz,hz'⟩ := mem_filter.mp (around_more hj x hy)
    rw [mem_singleton.mp hz] at hz'
    exact mem_filter.mpr ⟨hy,(a.eq _ hy _ hx).mpr hz'⟩

end Past
end Lid
end
end Erdos1183.World
