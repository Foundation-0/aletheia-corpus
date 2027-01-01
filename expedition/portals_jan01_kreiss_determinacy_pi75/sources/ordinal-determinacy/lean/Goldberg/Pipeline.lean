import Goldberg.Approximate

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l : Z}

def Script (D H z X i F : Z) :=
  ∃ j ∈ omegaZ, Succ i j ∧ Answer D H i z (ev X j) (ev X i) F

theorem script_pred (m : ModelsZF D) (h : H ∈ D) (t : z ∈ Cantor D) (e : X ∈ D) :
    Pred₂ D (Script D H z X) := by
  have c := cantor_mem m
  have r := (mem_powers.mp t).1
  have w := m.omega_mem
  have l := m.empty
  unfold Script Succ Answer Lip Locked Prefix Earlier SameTo
  uniform

def Flow (D A H x z X Y : Z) :=
  X ∈ D ∧ Y ∈ D ∧ IsFunc omegaZ A X ∧ IsFunc omegaZ (Cantor D) Y ∧
  (∀ i ∈ omegaZ, Prefix x (ev X i) i ∧ Prefix (ev Y i) z i) ∧
  ∀ i ∈ omegaZ, ∀ j ∈ omegaZ, Succ i j →
    ¬ Earlier i (ev H (pair (ev X i) (ev Y i))) (ev H (pair (ev X j) (ev Y j)))

theorem connect (m : ModelsZF D) (dc : DC D) (h : H ∈ D) (t : z ∈ Cantor D)
    (e : X ∈ D) (f : IsFunc omegaZ A X) (v : ∀ i ∈ omegaZ, Prefix x (ev X i) i)
    (r : ∀ i ∈ omegaZ, ∃ F ∈ D, Script D H z X i F) :
    ∃ Y, Flow D A H x z X Y := by
  have c := cantor_mem m
  obtain ⟨F,g,_,p⟩ := choices m dc (m.power _ (m.product c c)) (script_pred m h t e) (by
    intro i u
    obtain ⟨G,q,a⟩ := r _ u
    obtain ⟨j,b,d,l⟩ := a
    exact ⟨_,mem_powers.mpr ⟨q,l.1.1.1⟩,_,b,d,l⟩)
  have ans (i : ℕ) :
      Answer D H (natZ i) z (ev X (natZ (i+1))) (ev X (natZ i)) (ev F (natZ i)) := by
    obtain ⟨j,_,d,u⟩ := p _ (natZ_in_omega i)
    rw [← (succ_iff _ _).mp d] at u
    exact u
  obtain ⟨Y,y,b,w⟩ := cascade m g (by
    intro i u
    obtain ⟨i,rfl⟩ := omegaZ_cases u
    exact ⟨(ans i).1,.inr (ans i).2.1⟩)
  have a (i : ℕ) := (ans i).2.2 _ (value b (natZ_in_omega (i+1)))
  have j (i : ℕ) : Prefix (ev Y (natZ i)) z (natZ i) := by
    rw [w i]
    exact (a i).1
  refine ⟨_,e,y,f,b,?_,?_⟩
  · intro i u
    obtain ⟨i,rfl⟩ := omegaZ_cases u
    exact ⟨v _ u,j i⟩
  intro i u k _ q
  obtain ⟨i,rfl⟩ := omegaZ_cases u
  rw [← (succ_iff _ _).mp q,w i]
  apply (a i).2
  exact fun _ l => j (i+1) _ (by rw [natZ_step]; exact mem_insert_iff.mpr (.inr l))

end
end VerificationMaster.Goldberg
