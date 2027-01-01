import Goldberg.Safety

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

theorem conservation (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (l : L ∈ D) (o : L.IsOrdinal) (r : R ∈ D) (c : ClosedEdges D L R) :
    ∃ K ∈ D, K.IsOrdinal ∧ ∃ E ∈ D, (∀ y ∈ survives D L R, ev E y ∈ sequences D K) ∧
      ∀ x ∈ sequences D L, ∀ t ∈ D, Clusters (survives D L R) E x t → x ∈ survives D L R := by
  let A := survives D L R
  have a := survives_old m l r
  obtain ⟨K,S,H,E,p⟩ := report m dc ad a r l o sep_subset survives_step
  have k := p.active.labels
  refine ⟨_,k.1,k.2.1,_,p.old,p.typed,?_⟩
  intro x b t j h
  apply survives_greatest (passing_old m l k.1 a p.old) sep_subset (p.preserve c)
  refine mem_sep.mpr ⟨b,graphOn omegaZ (ev t),stream.mpr
    ⟨graph_mem m m.omega_mem (by model),graph_fn ?_⟩,?_⟩
  · intro i u
    obtain ⟨i,rfl⟩ := omegaZ_cases u
    obtain ⟨y,v,_,w⟩ := h _ (natZ_in_omega (i+1))
    rw [w _ (natZ_lt.mpr (Nat.lt_succ_self i))]
    exact value (stream.mp (p.typed _ v)).2 u
  intro n u
  obtain ⟨_,v,w,e⟩ := h _ u
  exact ⟨_,v,w,fun _ i => (ev_graph ((natural_bound m).ord.mem_trans i u)).trans (e _ i)⟩

def Starts (D L : Z) (f : Z → Z) :=
  Fn D f ∧ (∀ x ∈ Cantor D, f x ∈ sequences D L) ∧
    ∀ x ∈ Cantor D, ∀ n ∈ omegaZ, ∃ l ∈ omegaZ,
      ∀ y ∈ Cantor D, Prefix x y l → SameTo n (f x) (f y)

end
end VerificationMaster.Goldberg
