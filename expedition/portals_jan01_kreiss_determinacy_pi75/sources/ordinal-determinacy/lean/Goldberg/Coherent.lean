import Goldberg.Sketch

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

namespace Arena
variable (ar : Arena D A R K S O)
include ar

theorem tower : ∃ F ∈ D,
    (∀ n : ℕ, Sketch D A R K S O (natZ n) (ev F (natZ n))) ∧
    ∀ n : ℕ, Progresses D A (natZ n) (ev F (natZ n)) (ev F (natZ (n+1))) := by
  have m := ar.model
  have s := ar.start
  have v : Fn D (instrument D A K S O) := slot_fn m ar.labels.1 ar.states ar.samples.1 ar.obs
  obtain ⟨p,⟨f,h,r⟩,u,l⟩ := recurse m s.1.1 (g := advance D A R K (instrument D A K S O))
    (advance_fn m ar.states ar.edges ar.labels.1 v)
  refine ⟨_,graph_mem m m.omega_mem h,?_,?_⟩
  · intro n
    rw [ev_graph (natZ_in_omega _),r]
    induction n with
    | zero => rwa [u]
    | succ i ih =>
      rw [l,natZ_step]
      exact ar.next (natZ_in_omega _) ih
  intro n
  rw [ev_graph (natZ_in_omega _),ev_graph (natZ_in_omega _),r,r,l]
  exact advance_agree (natZ_in_omega _)
end Arena

def diagonalBook (D A F : Z) := graphOn (prod A (Cantor D)) fun b =>
  graphOn omegaZ fun i => ev (ev (ev F (insert i i)) b) i

theorem agreement {i j : ℕ} (v : ∀ n : ℕ,
    Progresses D A (natZ n) (ev F (natZ n)) (ev F (natZ (n+1)))) (h : i < j)
    (a : x ∈ A) (b : z ∈ Cantor D) :
    ev (ev (ev F (natZ j)) (pair x z)) (natZ i) =
    ev (ev (ev F (natZ (i+1))) (pair x z)) (natZ i) := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ n le ih => exact (v n _ a _ b _ (natZ_lt.mpr le)).symm.trans ih

theorem agrees (n : ℕ) (v : ∀ n : ℕ,
    Progresses D A (natZ n) (ev F (natZ n)) (ev F (natZ (n+1)))) :
    Progresses D A (natZ n) (ev F (natZ n)) (diagonalBook D A F) := by
  intro x a z b i j
  obtain ⟨i,l,rfl⟩ := natZ_cases j
  rw [diagonalBook,ev_graph (pair_mem_prod.mpr ⟨a,b⟩),ev_graph (natZ_in_omega _),← natZ_step]
  exact agreement v l a b

end
end VerificationMaster.Goldberg
