import Erdos1183.CleanLidLedger

/-!
Each remote slab index is a distinct time-key graph with its
budget. The class label is used for accounting only. Restricting
to the slab never enlarges a class or duplicates a supported row.
-/
namespace Erdos1183.World.Lid.Recall
open Finset Near Near.Schedule Growth Growth.Time Growth.Design
open scoped Classical
noncomputable section

variable {P : World} {S : Finset ℕ} {A U J n : ℕ}
    (a : Recall P S A U) {X : Set (P.phase.Alphabet S J 0)}
    {u : Slip (P.phase.Alphabet S J 0)} {t : Tag}

def plan : Tag → Pool P S
  | (i,none) => heavy P S i
  | (i,some (m,h)) => a.pool i m h

theorem height (t : Tag) : (a.plan t).height = t.1 := by
  rcases t with ⟨i,_|⟨m,h⟩⟩ <;> rfl

def inventory (J : ℕ) (X : Set (P.phase.Alphabet S J 0)) :=
  (tags A).biUnion fun t => (a.plan t).issues J X

abbrev Index (J : ℕ) (X : Set (P.phase.Alphabet S J 0)) := ↥(a.inventory J X)

def tests (J n : ℕ) (X : Set (P.phase.Alphabet S J 0)) (j : a.Index J X) :=
  j.val.test n

def classAt (J : ℕ) (X : Set (P.phase.Alphabet S J 0)) (t : Tag) :=
  univ.filter fun j : a.Index J X => j.val ∈ (a.plan t).issues J X

theorem class_mem {j : a.Index J X} :
    j ∈ a.classAt J X t ↔ j.val ∈ (a.plan t).issues J X := by
  simp only [classAt,mem_filter,mem_univ,true_and]

theorem cover (j : a.Index J X) : ∃ t ∈ tags A, j ∈ a.classAt J X t := by
  obtain ⟨t,ht,hj⟩ := mem_biUnion.mp j.property
  exact ⟨t,ht,a.class_mem.mpr hj⟩

theorem live (hu : u ∈ (a.plan t).issues J X) :
    P.B < t.1 ∧ u.height = t.1 ∧ u.amount = (a.plan t).amount := by
  obtain ⟨he,hb,_⟩ := (a.plan t).specs hu 0
  obtain ⟨r,hr,_⟩ := (a.plan t).mem.mp hu
  exact ⟨((a.plan t).fits r hr).active.trans_eq (((a.plan t).band _ hr).trans (a.height t)),
    he.trans (a.height t),hb⟩

theorem floor (hu : u ∈ (a.plan t).issues J X) :
    (budget u.height:ℝ) ≤ 1048576*u.height*u.amount := by
  obtain ⟨hr,he,hb⟩ := a.live hu
  rw [he,hb]
  rcases t with ⟨i,_|⟨m,h⟩⟩
  · exact Remote.witness_floor (Nat.zero_lt_of_lt hr)
  obtain ⟨r,hm,_⟩ := (a.pool i m h).mem.mp hu
  change (budget i:ℝ) ≤ 1048576*i*h
  exact_mod_cast (a.spec i m h r hm).2.2.2.2.2.2

structure Valid (A n : ℕ) (u : Slip (P.phase.Alphabet S J 0)) : Prop where
  low : A ≤ u.height
  high : u.height < 2*A
  budgeted : (budget u.height:ℝ) ≤ 1048576*u.height*u.amount
  positive : 0 < (u.test n).length
  short : (u.test n).length ≤ 2^(u.height+10)
  double : Double (u.test n).key

theorem valid (n : ℕ) (j : a.Index J X) : Valid A n j.val := by
  obtain ⟨t,ht,hj⟩ := mem_biUnion.mp j.property
  obtain ⟨hl,hh⟩ := mem_Ico.mp (mem_product.mp ht).1
  obtain ⟨he,_,hp,hd,r,hr,hs⟩ := (a.plan t).specs hj n
  have hu := he.trans (a.height t)
  refine ⟨hl.trans_eq hu.symm,hu.trans_lt hh,a.floor hj,hp,?_,hd⟩
  have hk := card_le_card ((a.plan t).within _ hr)
  rw [card_range] at hk
  rw [he,← (a.plan t).band _ hr]
  exact (hs.trans hk).trans ((length_bits ((a.plan t).fits _ hr).bound).mono (by omega))

end
end Erdos1183.World.Lid.Recall
