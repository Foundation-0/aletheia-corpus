import SuslinSelect.Bound

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
open Stronger.Cone Companion Boundary.ChoiceGame
open Game CodesAD

theorem simple (d : Bound D K) (j : ℕ) :
    Represented D K fun x y => col D (natZ 0) x = natZ 0 ∧ y = col D (natZ j) x := by
  let m := d.zf
  let p := fun x y (_ : Z) => col D (natZ 0) x = natZ 0 ∧ y = col D (natZ j) x
  have ex : Explicit D p := by
    have a := natZ_mem m 0
    have b := natZ_mem m j
    have w := m.omega_mem
    have r := table_mem m
    unfold Explicit Pred p col num left right
    model
  have st : Stable D K p := by
    intro x y t f v u a b z X Y Z' A
    exact ⟨(X.column m 0).eq (col_mem m 0 a) (tag_real m 0) (.fixed _) (A.map fun _ e => e.2.2.2.1),
      Y.eq b (col_mem m j a) (X.column m j) (A.map fun _ e => e.2.2.2.2)⟩
  apply represented d ex st
  intro _ _ _ _
  obtain ⟨_,h⟩ := d.empty
  exact ⟨fun e => ⟨_,h,e⟩,fun ⟨_,_,e⟩ => e⟩

theorem terminal (d : Bound D K) : Represented D K fun x y => y ∈ Sparse.stop D x := by
  apply (simple d 2).congr
  intro x _ y _
  unfold Sparse.stop
  split <;> simp [*]

def runSet (D : Z) (r : Seat) (t : Z) :=
  Run D r (left t) (left (right t)) (right (right t))

theorem run_pred (m : ModelsZF D) (r : Seat) : Pred D (runSet D r) := by
  have t := table_fn m
  have o := m.omega_mem
  have q := sequences_in m o
  have g := Weak.Device.rounds_mem m r
  have k := table_mem m
  unfold Pred runSet Run Describes num left right
  generalize table D = T at t ⊢
  model

theorem rewire (D : Z) (r : Seat) :
    Run D r = fun s p w => runSet D r (pair s (pair p w)) := by
  funext s p w
  simp only [runSet,left_pair,right_pair]

theorem fromFirst (d : Bound D K) :
    Represented D K fun x y => col D (natZ 0) x = natZ 1 ∧
      ∃ p ∈ responses D .first (col D (natZ 1) x), side .first p = y := by
  let m := d.zf
  let p := fun x y t => col D (natZ 0) x = natZ 1 ∧
    Run D .first (col D (natZ 1) x) (fst D t) (snd D t) ∧ side .first (fst D t) = y
  have ex : Explicit D p := by
    have a := natZ_mem m 0
    have b := natZ_mem m 1
    have w := m.omega_mem
    have r := table_mem m
    have q := run_pred m .first
    have v := side_fn m .first
    unfold Explicit Pred p col fst snd extract num left right
    rw [rewire]
    generalize runSet D Seat.first = L at q ⊢
    generalize side Seat.first = f at v ⊢
    model
  have st : Stable D K p := by
    intro x y t f v u a b z X Y Z' A
    refine ⟨(X.column m 0).eq (col_mem m _ a) (tag_real m 1) (.fixed _)
      (A.map fun _ e => e.2.2.2.1),run_closed m .first (d.one z) (d.two z)
        (X.column m 1) (Z'.one m) (Z'.two m) (A.map fun _ e => e.2.2.2.2.1),?_⟩
    exact ((Z'.one m).player .first).eq (side_real m _ (stream.mp (d.one z)).1) b Y
      (A.map fun _ e => e.2.2.2.2.2)
  apply represented d ex st
  intro x a y b
  constructor
  · rintro ⟨h,u,g,z⟩
    obtain ⟨w,v⟩ := (runs m .first (col_mem m 1 a)).mp g
    obtain ⟨t,k,j,l⟩ := bundled m d.label (d.lift v.1) (d.lift v.2.1)
    exact ⟨_,k,by unfold p; rw [j,l]; exact ⟨h,v,z⟩⟩
  rintro ⟨_,_,h,v,z⟩
  exact ⟨h,_,(runs m .first (col_mem m 1 a)).mpr ⟨_,v⟩,z⟩

end
end VerificationMaster.SuslinSelect
