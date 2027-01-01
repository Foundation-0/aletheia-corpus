import Goldberg.Approaching

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

def Registers (D A K S H E : Z) :=
  ∀ x ∈ A, ∀ i ∈ omegaZ, ev (ev E x) (tagMark D i) = mark D A K S H i x

theorem drift (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (d : K ∈ D) (k : K.IsOrdinal) (a : A ∈ D) (h : Assign D A K H)
    (s : Dense D S) (b : x ∈ D) (t' : t ∈ D)
    (u : A ⊆ sequences D L) (e : E ∈ D) (w : Registers D A K S H E)
    (r : Clusters A E x t) (q : z ∈ Cantor D) :
    ∃ X Y, Flow D A H ∅ z X Y ∧ ∀ i ∈ omegaZ, SameTo i x (ev X i) := by
  obtain ⟨I,i,f,c⟩ := tune_all m dc s q
  let J := graphOn omegaZ fun j => tagMark D (ev I j)
  have l : J ∈ D := by
    have v := table_mem m
    have g := m.omega_mem
    have z := natZ_mem m 0
    have p : Fn D (width D) := by unfold width Heights.fst num; model
    apply graph_mem m g
    unfold tagMark num
    generalize width D = f' at p ⊢
    have e₀ := m.empty
    repeat' first | apply p.use | apply Tm.adjoin m | modelStep
  have g : IsFunc omegaZ omegaZ J := graph_fn (fun _ j => tag_in m (value f j))
  obtain ⟨X,y,v,p⟩ := ask_all m dc a e b t' r l g
  suffices ∃ Y, Flow D A H ∅ z X Y by
    obtain ⟨Y,t⟩ := this
    exact ⟨_,_,t,fun _ j => (p _ j).1⟩
  refine connect m dc h.1 q y v (fun _ j => null_prefix (u (value v j)) j) ?_
  intro n j
  obtain ⟨j',rfl⟩ := omegaZ_cases j
  have z' := natZ_in_omega (j'+1)
  have a' := (p _ j).2 _ (mem_insert _ _)
  have a'' := (p _ z').2 _ (mem_insert_iff.mpr (.inr (natZ_lt.mpr (Nat.lt_succ_self j'))))
  have b' := value f j
  have eq := a''.symm.trans a'
  rw [show J = graphOn omegaZ _ from rfl,ev_graph j,w _ (value v z') _ b',w _ (value v j) _ b'] at eq
  obtain ⟨F,hf,l'⟩ := reply_at m dc ad d k a h s j (value v z') (value v j)
    (c _ j).1 (c _ j).2 eq
  exact ⟨_,hf,_,z',(succ_iff _ _).mpr rfl,l'⟩

end
end VerificationMaster.Goldberg
