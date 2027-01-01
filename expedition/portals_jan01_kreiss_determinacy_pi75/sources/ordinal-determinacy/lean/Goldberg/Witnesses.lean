import Goldberg.Unfolding

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l : Z}

theorem internal_limit (m : ModelsZF D) (d : K ∈ D) {b : Z → Z} (f : Fn D b)
    (a : ∀ j ∈ omegaZ, ∃ u ∈ K, Soon (fun i => ev (b (natZ i)) j = u)) :
    ∃ t ∈ sequences D K, DataLim (fun i => b (natZ i)) t := by
  have o := m.omega_mem
  let g := fun j => graphOn omegaZ (fun i => ev (b i) j)
  let F := graphOn omegaZ g
  let X := graphOn omegaZ id
  have z : X ∈ D := graph_mem m o (by unfold id; model)
  have w : F ∈ D := graph_mem m o (by unfold g; repeat' first | apply f.use | modelStep)
  have e (j) (q : j ∈ omegaZ) (u) : Fusion.Labels.stable F X j u ↔
      Soon (fun i => ev (b (natZ i)) j = u) := by
    rw [Fusion.Labels.stable_iff]
    simp only [F,g,X,ev_graph q,ev_graph (natZ_in_omega _),id_eq,Soon]
  obtain ⟨t,s,p⟩ := Fusion.Labels.sequence m w z d (by
    intro j q
    obtain ⟨_,l,h⟩ := a _ q
    exact ⟨_,l,(e _ q _).mpr h⟩)
  exact ⟨_,s,fun _ q => (e _ q _).mp (p _ q)⟩

theorem realizes (m : ModelsZF D) (c : Closed D K T)
    (h : Assign D A K H) (p : ∀ x ∈ A, ∀ y ∈ Cantor D, SuslinSelect.At T x y (ev H (pair x y)))
    (a : x ∈ Cantor D) (b : z ∈ Cantor D) (u : A ⊆ Cantor D) (r : Flow D A H x z X Y) :
    Projection D K T x z := by
  have w := h.1
  obtain ⟨v,s,f,g,e,_⟩ := id r
  obtain ⟨t,l,d⟩ := internal_limit m c.labels (b := packet H X Y)
    (by unfold packet; model) (flow_steady c.ord h r)
  refine ⟨_,l,c.stable (f := fun i => ev X (natZ i)) (g := fun i => ev Y (natZ i)) a b l ?_ ?_ d ?_⟩
  · intro j q
    obtain ⟨i,rfl⟩ := omegaZ_cases q
    exact ⟨i+1,fun _ r' => ((e _ (natZ_in_omega _)).1 _ (natZ_lt.mpr r')).symm⟩
  · intro j q
    obtain ⟨i,rfl⟩ := omegaZ_cases q
    exact ⟨i+1,fun _ r' => (e _ (natZ_in_omega _)).2 _ (natZ_lt.mpr r')⟩
  apply Soon.all
  intro i
  have j := natZ_in_omega i
  have k := value f j
  have y := value g j
  exact ⟨u k,y,h.2 _ k _ y,p _ k _ y⟩

end
end VerificationMaster.Goldberg
