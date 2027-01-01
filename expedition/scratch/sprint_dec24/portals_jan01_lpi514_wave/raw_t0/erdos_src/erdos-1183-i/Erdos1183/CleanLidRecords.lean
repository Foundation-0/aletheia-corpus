import Erdos1183.CleanLidRegister

/-!
Discharge the full numerical invoice for every slate of old cap
rows and late witness restrictions confined to one remote slab.
-/
namespace Erdos1183.World.Lid.Recall
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design
open scoped Classical
noncomputable section

variable {P : World} {S : Finset ℕ} {A U J n : ℕ}
    (a : Recall P S A U) {X : Set (P.phase.Alphabet S J 0)} {t : Tag}

theorem list_price (hf : Funded P) (ht : t ∈ tags A)
    (j : a.Index J X) (hj : j ∈ a.classAt J X t) :
    (Lid.cost t:ℝ) + tagBits A ≤ Remote.allowance j.val.height j.val.amount := by
  obtain ⟨hi,he,hb⟩ := a.live (a.class_mem.mp hj)
  have ha := (mem_Ico.mp (mem_product.mp ht).1).1
  rw [he,hb]
  rcases t with ⟨i,_|⟨m,h⟩⟩
  · exact hf.witness hi ha
  exact hf.cap hi ha h

theorem class_size (hf : Funded P) (hu : U ≤ J) (X : Set (P.phase.Alphabet S J 0))
    (n : ℕ) (t : Tag) (w : P.phase.Alphabet S J 0) :
    (Remote.incident (a.tests J n X) (a.classAt J X t) w).card ≤ 2^(Lid.cost t) := by
  let T := Remote.incident (a.tests J n X) (a.classAt J X t) w
  change T.card ≤ _
  rcases T.eq_empty_or_nonempty with he|⟨j,hj⟩
  · simp [he]
  have hq (x : a.Index J X) (hx : x ∈ T) :
      x.val ∈ (a.plan t).issues J X ∧ w ∈ (x.val.test n).test.scope :=
    ⟨a.class_mem.mp (touch hx).1,(touch hx).2⟩
  have hi := (a.live (hq _ hj).1).1
  have hp := hf.detail _ hi
  rcases t with ⟨i,_|⟨m,h⟩⟩
  · exact late_through (w := w) (X := X) (n := n) hi (hf.early.price _ hi) hp hq
  exact a.incidence (m := m) (h := h) (w := w) (X := X) (n := n) hu hp hq

def records (hf : Funded P) (hu : U ≤ J) (ha : Remote.Active A J n)
    (X : Set (P.phase.Alphabet S J 0)) : Remote.Records (a.tests J n X) A J n Tag where
  active := ha
  height j := j.val.height
  amount j := j.val.amount
  floor j := (a.valid n j).budgeted
  lo j := (a.valid n j).low
  hi j := (a.valid n j).high.le
  positive j := (a.valid n j).positive
  short j := (a.valid n j).short
  double j := (a.valid n j).double
  cap _ := rfl
  classes := tags A
  rows := a.classAt J X
  cost := Lid.cost
  tags := tagBits A
  cover := a.cover
  headers := labels A
  through t _ := a.class_size hf hu X n t
  price _ ht := a.list_price hf ht

end
end Erdos1183.World.Lid.Recall
