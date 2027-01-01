import Goldberg.Answer

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l : Z}

variable {E : Z}

theorem tune_all (m : ModelsZF D) (dc : DC D) (s : Dense D S) (t : z ∈ Cantor D) :
    ∃ I ∈ D, IsFunc omegaZ omegaZ I ∧ ∀ n ∈ omegaZ,
      width D (ev I n) = n ∧ Prefix z (viewAt D S (ev I n)) n := by
  have w := m.omega_mem
  apply choices m dc w _ (fun _ a => tune m s a t)
  have y := (mem_powers.mp t).1
  have f := table_mem m
  have j := natZ_mem m 0
  have b := s.1
  unfold Prefix viewAt width item Heights.fst Heights.snd num
  model

def Request (E I x t n y : Z) :=
  Prefix x y n ∧ ∀ j ∈ insert n n, ev t (ev I j) = ev (ev E y) (ev I j)

theorem requests (m : ModelsZF D) (dc : DC D) (a : A ∈ D) (e : E ∈ D)
    (b : x ∈ Cantor D) (t' : t ∈ D) (h : Accumulates A E x t)
    (v : I ∈ D) (q : IsFunc omegaZ omegaZ I) :
    ∃ X ∈ D, IsFunc omegaZ A X ∧ ∀ n ∈ omegaZ, Request E I x t n (ev X n) := by
  have y := (mem_powers.mp b).1
  refine choices m dc a (E := Request E I x t) ?_ ?_
  · unfold Request Prefix
    uniform
  intro n s
  obtain ⟨n,rfl⟩ := omegaZ_cases s
  have z : insert (natZ n) (natZ n) ∈ omegaZ := by rw [← natZ_step]; exact natZ_in_omega _
  have o : omegaZ.IsOrdinal := isOrdinal_toZFSet _
  have g : Soon fun r => ∀ j ∈ insert (natZ n) (natZ n), ev I j ∈ natZ r := by
    apply Soon.finite (p := fun j r => ev I j ∈ natZ r) z
    intro j l
    obtain ⟨i,r⟩ := omegaZ_cases (value q (o.mem_trans l z))
    exact ⟨i+1,fun _ u => by rw [← r]; exact natZ_lt.mpr u⟩
  obtain ⟨p,l⟩ := g
  obtain ⟨u,c,d,f⟩ := h _ (natZ_in_omega (max p (n+1)))
  have r := (o.mem (natZ_in_omega (max p (n+1)))).subset_of_mem
    (natZ_lt.mpr (show n < max p (n+1) by omega))
  exact ⟨_,c,fun _ i => d _ (r i),fun _ i => f _ (l _ (le_max_left _ _) _ i)⟩

end
end VerificationMaster.Goldberg
