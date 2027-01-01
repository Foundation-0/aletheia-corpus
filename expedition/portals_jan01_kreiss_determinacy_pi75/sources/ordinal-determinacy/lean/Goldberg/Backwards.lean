import Goldberg.Lipschitz

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000


/-- All outputs agree up to the indicated length. -/
def Locked (D i F : Z) := ∀ x ∈ Cantor D, ∀ y ∈ Cantor D, Prefix (ev F x) (ev F y) i

def Cascade (D F : Z) := ∀ i ∈ omegaZ,
  Lip D (ev F i) ∧ (Delayed D (ev F i) ∨ Locked D i (ev F i))

def Approx (D F n q : Z) :=
  (∀ i ∈ omegaZ, ev q i ∈ Cantor D) ∧
  ∀ i ∈ n, ∀ j ∈ omegaZ, Search.Code.Succ i j → ev q i = ev (ev F i) (ev q j)

theorem empty_real (m : ModelsZF D) : (∅ : Z) ∈ Cantor D :=
  mem_powers.mpr ⟨m.empty,fun _ e => (notMem_empty _ e).elim⟩


theorem approximation (m : ModelsZF D) (h : Cascade D F) (n : ℕ) :
    ∃ q ∈ D, Approx D F (natZ n) q := by
  have arm (k : ℕ) (l : k ≤ n) : ∃ q ∈ D, (∀ i ∈ omegaZ, ev q i ∈ Cantor D) ∧
      ∀ i : ℕ, n-k ≤ i → i < n → ev q (natZ i) = ev (ev F (natZ i)) (ev q (natZ (i+1))) := by
    induction k with
    | zero =>
      have z := m.empty
      refine ⟨_,graph_mem m m.omega_mem (q := fun _ => ∅) (by model),fun i a => ?_,fun _ a b => ?_⟩
      · rw [ev_graph a]; exact empty_real m
      · omega
    | succ k ih =>
      obtain ⟨Q,r,g,t⟩ := ih (by omega)
      let i := n-(k+1)
      let B := ev (ev F (natZ i)) (ev Q (natZ (i+1)))
      have e : B ∈ Cantor D := value (h _ (natZ_in_omega i)).1.1 (g _ (natZ_in_omega _))
      have d := (mem_powers.mp e).1
      have b := natZ_mem m i
      let f := fun j => if j = natZ i then B else ev Q j
      have p : Fn D f := by unfold f; model
      refine ⟨_,graph_mem m m.omega_mem p,?_,?_⟩
      · intro j a
        rw [ev_graph a]
        unfold f
        split
        · exact e
        exact g _ a
      intro j u v
      rw [ev_graph (natZ_in_omega _),ev_graph (natZ_in_omega _)]
      have p' : i ≤ j := u
      have d' : j+1 ≠ i := by omega
      by_cases r' : j = i
      · subst j; simp [f,natZ_inj,B]
      · simpa only [f,natZ_inj,r',d',ite_false] using t j (by unfold i at *; omega) v
  obtain ⟨Q,r,g,t⟩ := arm n le_rfl
  refine ⟨_,r,g,?_⟩
  intro i a j b c
  obtain ⟨k,l,rfl⟩ := natZ_cases a
  obtain ⟨s,rfl⟩ := omegaZ_cases b
  obtain rfl := natZ_inj.mp ((succ_iff _ _).mp c)
  exact t _ (by omega) l

theorem step {n i : ℕ} (a : Approx D F (natZ n) q) (l : i < n) :
    ev q (natZ i) = ev (ev F (natZ i)) (ev q (natZ (i+1))) :=
  a.2 _ (natZ_lt.mpr l) _ (natZ_in_omega _) ((succ_iff _ _).mpr rfl)

end
end VerificationMaster.Goldberg
