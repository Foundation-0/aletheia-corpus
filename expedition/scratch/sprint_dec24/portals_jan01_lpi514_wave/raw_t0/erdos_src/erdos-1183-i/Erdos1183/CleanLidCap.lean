import Erdos1183.CleanLidUpgrade
import Erdos1183.CleanLidIssues
import Erdos1183.CleanLidRecall

/-!
From the old literal cap list to current slab tests. The witness
for the incidence at the new level is an actual row site and
hence suffices also for the archive query at the earlier level.
-/
namespace Erdos1183.World.Lid
open Finset Near Near.Schedule Growth Growth.Time Growth.Design
open Word Erdos1183.Row
open scoped Classical
noncomputable section

variable {P : World} {S : Finset ℕ} {A U J i m h t n : ℕ}
    {r : Ray}

theorem raw_at (P : World) (J : ℕ) (r : Ray) (ht : t ≤ pad i) :
    raw P (P.phase.exacted J) i r t = P.phase.slow J (r.point t) := by
  rw [raw,Layout.line,min_eq_left ht,← Ray.at_eq]
  rfl

namespace Recall
variable (a : Recall P S A U) {w : P.phase.Alphabet S J 0}

def pool (i m h : ℕ) : Pool P S where
  height := i
  amount := h
  rows := a.rows i m h
  times r := range r.n
  band _ hr := (a.spec _ _ _ _ hr).1
  fits _ hr := (a.spec _ _ _ _ hr).2.2.1
  within _ _ := Subset.rfl

theorem room (hr : r ∈ a.rows i m h) : m ≤ pad i := by
  obtain ⟨hi,hm,hf,_⟩ := a.spec _ _ _ _ hr
  rw [← hm,← hi]
  exact hf.bound

theorem before (hj : U ≤ J) (i m h : ℕ) (w : P.phase.Alphabet S J 0) :
    Few ((a.pool i m h).hitBy w) (word P U m) (2^priorBits i h) := by
  obtain ⟨x,hx,he⟩ := mem_image.mp w.property
  refine (a.through i m h _ hx).restrict ?_
  intro r hr
  obtain ⟨hr,j,ht,hw⟩ := mem_filter.mp hr
  have hv : r.n = m := (a.spec i m h r hr).2.1
  have hu := ht.trans_eq hv
  have hh : raw P (P.phase.exacted J) i r j = P.phase.slow J x :=
    hw.trans (congrArg Prod.fst he.symm)
  rw [raw_at P J r (hu.le.trans (a.room hr))] at hh
  exact mem_filter.mpr ⟨hr,j,hu,Layout.w_eq.mpr
    ((Layout.w_eq.mp hh).mono le_rfl le_rfl (P.phase.monotone hj))⟩

theorem lifted (hj : U ≤ J) (hp : paid P i) (m h : ℕ) (w : P.phase.Alphabet S J 0) :
    Few ((a.pool i m h).hitBy w) (word P J m) (2^(priorBits i h+extraBits i)) := by
  let d := a.pool i m h
  refine (d.anchored w).upgrade hp (a.before hj _ _ _ _) ?_
  intro x hx y _ he hr
  funext j
  have ht := j.isLt.le.trans (a.room (i := i) (h := h) (mem_filter.mp hx).1)
  have hn := congrFun he j
  unfold word at hn ⊢
  rw [← raw_at P U x ht,← raw_at P U y ht] at hn
  rw [← raw_at P J x ht,← raw_at P J y ht]
  exact hr _ (Layout.w_eq.mpr ((Layout.w_eq.mp hn).mono le_rfl le_rfl (Nat.zero_le _)))

variable {X : Set (P.phase.Alphabet S J 0)}
    {Q : Finset (Slip (P.phase.Alphabet S J 0))} {T : Finset Q}

theorem incidence (hj : U ≤ J) (hp : paid P i)
    (ht : ∀ u ∈ T, u.val ∈ (a.pool i m h).issues J X ∧ w ∈ (u.val.test n).test.scope) :
    T.card ≤ 2^(priorBits i h+extraBits i) := by
  let d := a.pool i m h
  refine d.through (a.lifted hj hp m h w) ?_ ht
  intro x hx y hy he
  have h₁ := (a.spec i m h x hx).2.1
  have h₂ := (a.spec i m h y hy).2.1
  refine ⟨congrArg range (h₁.trans h₂.symm),?_⟩
  intro j hj
  have hv := (mem_range.mp hj).trans_eq h₁
  have hu := hv.le.trans (a.room hx)
  have hh := congrFun he ⟨j,hv⟩
  exact (raw_at P J x hu).trans (hh.trans (raw_at P J y hu).symm)

end Recall
end
end Erdos1183.World.Lid
