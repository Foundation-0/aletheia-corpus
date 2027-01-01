import Erdos1183.CleanLidRegister

/-! Read each physical side test directly on the old ray. Empty
sides have zero damage and need no test in the inventory. -/
namespace Erdos1183.World.Lid.Recall
open Finset Near Near.Schedule Growth Growth.Time Growth.Design
open scoped Classical
noncomputable section

variable {P : World} {S : Finset ℕ} {A U J n i m h : ℕ} {r : Ray}
    (a : Recall P S A U) {X : Set (P.phase.Alphabet S J 0)}
    {f : P.phase.Alphabet S J 0 → Bool}

def Safe (J n : ℕ) (X : Set (P.phase.Alphabet S J 0)) (f : P.phase.Alphabet S J 0 → Bool) :=
  ∀ j, (a.tests J n X j).keeps f

namespace Safe
variable {a} (v : a.Safe J n X f)
include v

theorem apply {t : Tag} (ht : t ∈ tags A) (hm : r ∈ (a.plan t).rows)
    (hb : 0 ≤ (a.plan t).amount) :
    ((((a.plan t).fits r hm).piece J ((a.plan t).times r) X).filter fun j =>
      f (((a.plan t).fits r hm).name J j)).card ≤ Remote.quota (a.plan t).amount n := by
  let d := a.plan t
  let p := d.fits r hm
  rcases (p.piece J (d.times r) X).eq_empty_or_nonempty with he|hn
  · have he' : ((a.plan t).fits r hm).piece J ((a.plan t).times r) X = ∅ := he
    rw [he',filter_empty,card_empty,Nat.cast_zero]
    exact Remote.quota_nn hb n
  let u := p.slip J (d.times r) d.amount X
  have hu : u ∈ a.inventory J X :=
    mem_biUnion.mpr ⟨t,ht,d.mem.mpr ⟨r,hm,hn,rfl⟩⟩
  exact (p.keeps (I := d.times r) (b := d.amount) (X := X) (n := n) f).mp (v ⟨u,hu⟩)

theorem witness (ha : A ≤ r.i) (hi : r.i < 2*A) (hr : r.Fits P S) (hd : r.Deficient P) :
    (((hr.piece J (r.witness P) X).filter fun j => f (hr.name J j)).card:ℝ) ≤
      Remote.quota (Remote.witnessBudget r.i) n :=
  v.apply (aux_tag ha hi) (heavy_mem rfl hr hd)
    (show 0 ≤ Remote.witnessBudget r.i by unfold Remote.witnessBudget; positivity)

theorem cap (hm : r ∈ a.rows i m h) :
    ((((a.spec i m h r hm).2.2.1.piece J (range r.n) X).filter fun j =>
      f ((a.spec i m h r hm).2.2.1.name J j)).card:ℝ) ≤ Remote.quota h n := by
  obtain ⟨_,_,_,ha,hi,hh,_⟩ := a.spec i m h r hm
  exact v.apply (cap_tag ha hi (a.room hm) hh) hm (Nat.cast_nonneg h)

end Safe
end
end Erdos1183.World.Lid.Recall
