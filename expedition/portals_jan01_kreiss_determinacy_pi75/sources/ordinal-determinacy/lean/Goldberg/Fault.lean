import Goldberg.Difference

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}

variable {h k : Z → Z}

def Fault (D P R σ b x q : Z) :=
  col D (natZ 0) q ≠ σ ∨ ∃ i ∈ omegaZ,
    col D (insert i i) q ≠ kid D (col D i q) (i ∈ b) ∨
    ¬ (i ∈ b ↔ ev R x ∈ ev P (root D (col D i q)))

theorem faults (m : ModelsZF D) (a : Positive D A₀)
    (r : Cross D fun x y => ev R x ∈ ev P y)
    (u : ContinuousAt D A₀ f) (v : ContinuousAt D A₀ g)
    (j : ContinuousAt D A₀ h) (l : ContinuousAt D A₀ k) :
    On D A₀ fun z => Fault D P R (f z) (g z) (h z) (k z) := by
  apply On.or m (unequal m a (l.col_k m 0) u)
  apply some_number m
  have b := nonzero_index m a
  have i := index_nat (A₀ := A₀) m
  have w := (l.up m).column m i
  have t := (l.up m).column m (i.succ m)
  exact On.or m (unequal m b t (w.kid m (v.up m) i))
    (wrong_bit m (read_digit m b (v.up m) i) (Cross.pull (p₂ := fun x y => ev R x ∈ ev P y) m r b (j.up m) (w.col_k m 0)))

theorem fails_iff {σ : Z} (m : ModelsZF D)
    (r : IsFunc (Cantor D) I R) (e : I ⊆ im (Cantor D) (ev R)) :
    Miss D I P σ b ↔ ∀ x ∈ Cantor D, ∀ q ∈ Cantor D, Fault D P R σ b x q := by
  constructor
  · intro h x j q u
    by_contra z
    unfold Fault at z
    simp only [not_or,not_not,not_exists,not_and] at z
    have w := m.omega_mem
    have y := table_mem m
    have a := (mem_powers.mp u).1
    let Q := graphOn omegaZ fun i => col D i q
    have d : Q ∈ D := graph_mem m m.omega_mem (by unfold col num; model)
    apply h
    refine ⟨_,value r j,Q,d,?_,?_,?_⟩
    · intro i k
      obtain ⟨n,rfl⟩ := omegaZ_cases k
      rw [ev_graph k]
      exact col_mem m n u
    · rw [ev_graph (natZ_in_omega _)]
      exact z.1
    intro i k
    obtain ⟨n,rfl⟩ := omegaZ_cases k
    rw [← natZ_step,ev_graph (natZ_in_omega _),ev_graph k,bit_nat m,Nat.zero_add,natZ_step]
    exact z.2 _ k
  intro h
  rintro ⟨a,k,Q,d,l⟩
  obtain ⟨x,j,rfl⟩ := im_iff.mp (e k)
  have q := h x j (joinReal D Q) (join_real m d)
  have y (i) (p : i ∈ omegaZ) : col D i (joinReal D Q) = ev Q i :=
    unjoin m p (l.1 _ p)
  rcases q with t|⟨i,p,t⟩
  · exact t ((y _ (natZ_in_omega _)).trans l.2.1)
  obtain ⟨n,rfl⟩ := omegaZ_cases p
  rw [← natZ_step,y _ p,y _ (natZ_in_omega _)] at t
  have z := follow_at m l n
  rw [Nat.zero_add] at z
  exact t.elim (fun v => v z.1) (fun v => v z.2)

end
end VerificationMaster.Goldberg
