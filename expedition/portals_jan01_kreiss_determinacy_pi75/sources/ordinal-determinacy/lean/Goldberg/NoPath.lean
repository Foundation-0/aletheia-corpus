import Goldberg.Edges

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game CodesAD
variable {n l σ τ : Z}

theorem infinite_walk (m : ModelsZF D) (f : ∀ i ∈ omegaZ, OnRun D P c S q i (ev F i))
    (u : ∀ i ∈ omegaZ, a ∈ live D P (ev q i)) (v : IsFunc omegaZ (Cantor D) Q)
    (t : ∀ i : ℕ, ev Q (natZ i) = ev (ev F (natZ i)) (ev Q (natZ (i+1))))
    {k : ℕ} (l : natZ k = moment D (ev q (natZ 0))) :
    Follow D P (ev Q (natZ 0)) (natZ k)
      (ev c (ev (context D S (ev q (natZ 0))) (ev Q (natZ 0)))) a Q := by
  let r (i : ℕ) := ev q (natZ i)
  let y (i : ℕ) := ev Q (natZ i)
  let z (i : ℕ) := ev (context D S (r i)) (y i)
  have e (i : ℕ) : moment D (r (i+1)) = insert (moment D (r i)) (moment D (r i)) ∧
      z i = z (i+1) ∧ kid D (y i) (moment D (r i) ∈ ev c (z (i+1))) = y (i+1) ∧
      (moment D (r i) ∈ ev c (z (i+1)) ↔ a ∈ ev P (root D (y i))) := by
    have j := f _ (natZ_in_omega i)
    unfold OnRun at j
    rw [← natZ_step] at j
    obtain ⟨g,b,p⟩ := j.2.2.2 _ (value v (natZ_in_omega (i+1)))
    rw [← t] at g b p
    exact ⟨j.1,g,b,p _ (u _ (natZ_in_omega _))⟩

  have a' (i : ℕ) : natZ (k+i) = moment D (r i) ∧ z 0 = z i := by
    induction i with
    | zero => exact ⟨l,rfl⟩
    | succ i ih =>
      rw [Nat.add_succ,natZ_step,ih.1,← (e i).1]
      exact ⟨rfl,ih.2.trans (e i).2.1⟩
  refine ⟨fun _ j => value v j,rfl,?_⟩
  intro i j
  obtain ⟨i,rfl⟩ := omegaZ_cases j
  rw [← natZ_step,bit_nat m]
  change y (i+1) = kid D (y i) (natZ (k+i) ∈ ev c (z 0)) ∧
    (natZ (k+i) ∈ ev c (z 0) ↔ a ∈ ev P (root D (y i)))
  rw [(a' i).1,(a' (i+1)).2]
  exact ⟨(e i).2.2.1.symm,(e i).2.2.2⟩

theorem no_path (m : ModelsZF D) (dc : DC D)
    (p : P ∈ D) (d : c ∈ D) (s : S ∈ D) (h : q ∈ D)
    (u : ∀ i ∈ omegaZ, Remains D I P c S (ev q i) a)
    (t : ∀ i ∈ omegaZ, MovesTo D I P c S (ev q i) (ev q (insert i i))) : False := by
  have o := cantor_mem m
  obtain ⟨F,b,_,f⟩ := choices m dc (Fusion.maps_old m o o) (run_pred m p d s h) (by
    intro i j
    obtain ⟨H,k,l⟩ := t _ j (u _ j).1
    exact ⟨_,Fusion.maps_iff.mpr ⟨k,l.2.1.1⟩,l⟩)
  obtain ⟨Q,e,v,w⟩ := cascade m b (by
    intro i j
    exact ⟨(f _ j).2.1,.inl (f _ j).2.2.1⟩)
  obtain ⟨l,y⟩ := u _ (natZ_in_omega 0)
  obtain ⟨k,r⟩ := omegaZ_cases l.1
  apply l.2.2.2 _ (value v (natZ_in_omega 0)) _ y
  rw [← r]
  exact ⟨_,e,infinite_walk m f (fun _ j => (u _ j).2) v w r⟩

end
end VerificationMaster.Goldberg
