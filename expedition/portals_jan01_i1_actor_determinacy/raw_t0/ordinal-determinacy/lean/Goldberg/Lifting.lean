import Goldberg.Fork

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game CodesAD
variable {n l σ τ : Z}

def Lifts (D c F n x H : Z) (r : Prop) :=
  H ∈ D ∧ Lip D H ∧ Delayed D H ∧ ∀ y ∈ Cantor D, root D (ev H y) = x ∧
    kid D (ev H y) r = y ∧ (n ∈ ev c (ev F (ev H y)) ↔ r)

theorem cut_answer (m : ModelsZF D) (ad : AD D) (d : c ∈ D) (f : F ∈ D)
    (t : n ∈ omegaZ) (u : x ∈ Cantor D) : ∃ r : Prop, ∃ H, Lifts D c F n x H r := by
  let E := fun y z => n ∉ ev c (ev F (CodesAD.triple D x y z))
  have a := (mem_powers.mp u).1
  have b := table_mem m
  have o := m.omega_mem
  have e := m.empty
  have v := natZ_mem m 1
  have w := natZ_mem m 0
  have l := m.trans _ o t
  have p : Pred₂ D E := by
    unfold E CodesAD.triple joinReal num
    uniform
  have lift (G : Z) (g : G ∈ D) (h : Lip D G) (r : Prop)
      (q : ∀ y ∈ Cantor D, n ∈ ev c (ev F (forked D x G r y)) ↔ r) :
      ∃ H, Lifts D c F n x H r := by
    obtain ⟨a',b'⟩ := fork_lip m u h r
    refine ⟨_,graph_mem m (cantor_mem m) (fork_fn m u g r),a',b',?_⟩
    intro y j
    rw [ev_graph j]
    exact ⟨(fork_valid m u h r j).2.1,(fork_valid m u h r j).2.2,q _ j⟩
  rcases dichotomy m ad p with ⟨G,g,h,_,q⟩|⟨G,g,h,q⟩
  · refine ⟨False,lift G g h False ?_⟩
    intro y j
    simp only [forked,ite_false,iff_false]
    exact q _ j
  refine ⟨True,lift G g h True ?_⟩
  intro y j
  simp only [forked,ite_true,iff_true]
  exact not_not.mp (q _ j)

def Safe (D P c B F n : Z) :=
  ∀ σ ∈ Cantor D, ∀ a ∈ B, ¬ Walk D P σ n (ev c (ev F σ)) a

def Transition (D P c F n A G H : Z) :=
  Lip D H ∧ Delayed D H ∧ ∀ y ∈ Cantor D, ev F (ev H y) = ev G y ∧
    kid D (ev H y) (n ∈ ev c (ev G y)) = y ∧
    ∀ a ∈ A, n ∈ ev c (ev G y) ↔ a ∈ ev P (root D (ev H y))

theorem next_safe (m : ModelsZF D) (t : n ∈ omegaZ) (w : Safe D P c B F n)
    (l : A ⊆ B) (r : Transition D P c F n A G H) : Safe D P c A G (insert n n) := by
  intro σ u a k q
  obtain ⟨j,rfl⟩ := omegaZ_cases t
  rw [← natZ_step] at q
  obtain ⟨e,b,g⟩ := r.2.2 _ u
  have h := value r.1.1 u
  apply w _ h _ (l k)
  rw [e]
  exact prepend_walk m h b (g _ k) q

end
end VerificationMaster.Goldberg
