import Literature.Coherence
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Cuts
open Pullback.CutTree
variable {S T E R' U' V' O : Z}
variable {n : ℕ}
open Game CodesAD
variable {n' m' : ℕ}


theorem trans_mem (m : ModelsZF D) : trans D ∈ D := by
  have a := natZ_mem m 0
  have b := natZ_mem m 1
  have y := m.empty
  have o := m.omega_mem
  have r := table_mem m
  have c := cantor_mem m
  have q : Fn D (roundsPlayed D) := by unfold roundsPlayed col num; uniform
  apply Rel.sep m (m.product c c)
  unfold Step
  generalize roundsPlayed D = u at q ⊢
  have l : Fn D left := by unfold left; model
  have w : Fn D right := by unfold right; model
  unfold row col num
  uniform

theorem valid_mem (m : ModelsZF D) (i : I ∈ D) (p : P ∈ D) (g : G ∈ D) : valid D I P G ∈ D := by
  have a := natZ_mem m 0
  have b := natZ_mem m 1
  have y := m.empty
  have o := m.omega_mem
  have r := table_mem m
  have c := cantor_mem m
  have q : Fn D (roundsPlayed D) := by unfold roundsPlayed col num; uniform
  apply Rel.sep m (m.product c i)
  unfold present Keeps answers
  generalize roundsPlayed D = u at q ⊢
  have l : Fn D left := by unfold left; model
  have w : Fn D right := by unfold right; model
  unfold row col num
  uniform

theorem choose (m : ModelsZF D) (i : I ∈ D) (p : P ∈ D)
    (e : powers D I ⊆ im (Cantor D) (ev P)) (w : ChooseWins D I P) : Available D I := by
  obtain ⟨G,g,k⟩ := w
  refine ⟨_,trans_mem m,_,valid_mem m i p g,?_,updates m e,?_⟩
  · obtain ⟨s,h,_⟩ := links m 0 (tag_real m 0) (tag_real m 0)
    refine ⟨_,s,fun _ a => (valid_iff s a).mpr ?_⟩
    intro z t
    rw [roundsPlayed,h,ite_self] at t
    simp [natZ] at t
  intro a b Q d q h
  have v (n : ℕ) := value q (natZ_in_omega n)
  have j (n : ℕ) := h _ (natZ_in_omega n) _ (natZ_in_omega (n+1)) ((succ_iff _ _).mpr rfl)
    _ (v n) _ (v (n+1)) (Fusion.pair_at q (natZ_in_omega _)) (Fusion.pair_at q (natZ_in_omega _))
  obtain ⟨L,l,t,u⟩ := outcome (a := a) (P := P) (G := G) m d q (fun n =>
    ⟨(step_iff (v n) (v (n+1))).mp (j n).1,(valid_iff (v n) b).mp (j n).2⟩)
  exact k _ l t _ b u

def Determined (D I P : Z) :=
  (∃ f, Fn D f ∧ (∀ n ∈ omegaZ, ∀ u ∈ powers D n, f (pair n u) ∈ Cantor D) ∧ ∀ x ∈ Cantor D, ∃ a ∈ I,
    ∀ i ∈ omegaZ, i ∈ x ↔ a ∈ ev P (f (pair i (x ∩ i)))) ∨ ChooseWins D I P

theorem of_determined (m : ModelsZF D) (ad : AD D) (i : I ∈ D) (o : I.IsOrdinal) (p : P ∈ D)
    (e : powers D I ⊆ im (Cantor D) (ev P)) (d : Determined D I P) : Available D I := by
  refine choose m i p e (d.resolve_left ?_)
  rintro ⟨f,h,_,t⟩
  exact losing m ad i o ⟨fun x => ev P (f x),by model,t⟩

end Cuts
end
end UniversalDet.Literature
