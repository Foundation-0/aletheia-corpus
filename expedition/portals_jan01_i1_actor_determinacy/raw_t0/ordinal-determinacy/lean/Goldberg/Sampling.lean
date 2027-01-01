import Goldberg.Prefixes

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l : Z}

def Dense (D S : Z) := S ∈ D ∧ ∀ i ∈ omegaZ, Samples D i (ev S i)

theorem dense (m : ModelsZF D) (dc : DC D) : ∃ S, Dense D S := by
  have w := m.omega_mem
  have c := cantor_mem m
  have p : Pred₂ D (Samples D) := by unfold Samples Prefix; uniform
  obtain ⟨S,d,_,r⟩ := choices m dc (sequences_in m c) p (by
    intro i l
    obtain ⟨n,rfl⟩ := omegaZ_cases l
    obtain ⟨U,e,g⟩ := samples m n
    exact ⟨_,stream.mpr ⟨e,g.1⟩,g⟩)
  exact ⟨_,d,r⟩

def plug (n z x : Z) := (z ∩ n) ∪ (x \ n)

theorem plug_mem (m : ModelsZF D) (a : n ∈ omegaZ) (b : z ∈ Cantor D) (c : x ∈ Cantor D) :
    plug n z x ∈ Cantor D := by
  have r := m.trans _ m.omega_mem a
  obtain ⟨v,w⟩ := mem_powers.mp b
  obtain ⟨d,e⟩ := mem_powers.mp c
  refine mem_powers.mpr ⟨?_,?_⟩
  · exact (show Fn D (plug n z) by unfold plug; model).val d
  intro i h
  rcases mem_union.mp h with t|t
  · exact w (mem_inter.mp t).1
  exact e (mem_sdiff.mp t).1

theorem plug_bit (a : i ∈ n) : i ∈ plug n z x ↔ i ∈ z := by
  simp [plug,a]

theorem plug_identity (e : Prefix x z n) : plug n z x = x := by
  ext i
  by_cases h : i ∈ n
  · exact (plug_bit h).trans (e _ h).symm
  simp [plug,h]

theorem plug_lip (h : Prefix x y i) : Prefix (plug n z x) (plug n z y) i := by
  intro j b
  simp only [plug,mem_union,mem_inter,mem_sdiff,h _ b]

def constrain (n z F u : Z) := plug n z (ev F (plug n z u))

theorem constrain_ok (m : ModelsZF D) (a : n ∈ omegaZ) (b : z ∈ Cantor D) (c : F ∈ D)
    (p : Lip D F) :
    ∃ H ∈ D, Lip D H ∧ Locked D n H ∧
      ∀ u ∈ Cantor D, ev H u = constrain n z F u ∧ Prefix (ev H u) z n := by
  have h := m.trans _ m.omega_mem a
  have t := (mem_powers.mp b).1
  have f : Fn D (constrain n z F) := by unfold constrain plug; model
  have v (x) (l : x ∈ Cantor D) : constrain n z F x ∈ Cantor D :=
    plug_mem m a b (value p.1 (plug_mem m a b l))
  refine ⟨_,graph_mem m (cantor_mem m) f,⟨graph_fn v,?_⟩,?_,?_⟩
  · intro x r y s i w e
    rw [ev_graph r,ev_graph s]
    exact plug_lip (p.2 _ (plug_mem m a b r) _ (plug_mem m a b s) _ w (plug_lip e))
  · intro x r y s i w
    rw [ev_graph r,ev_graph s]
    unfold constrain
    rw [plug_bit w,plug_bit w]
  · intro x r
    rw [ev_graph r]
    exact ⟨rfl,fun _ u => plug_bit u⟩

end
end VerificationMaster.Goldberg
