import Goldberg.AllDepths

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

theorem null_prefix (b : x ∈ sequences D L) (t : n ∈ omegaZ) :
    Prefix ∅ x n := by
  intro i j
  apply iff_of_false (notMem_empty _)
  intro e
  have o : omegaZ.IsOrdinal := isOrdinal_toZFSet _
  have h := o.mem_trans j t
  obtain ⟨a,_,c,_,rfl⟩ := mem_prod.mp ((stream.mp b).2.1 e)
  obtain ⟨k,l⟩ := omegaZ_cases h
  cases k with
  | zero =>
    have v : ({a} : Z) ∈ pair a c := by simp [pair]
    rw [← l] at v
    simp [natZ] at v
  | succ k =>
    have v : natZ 0 ∈ pair a c := by rw [← l]; exact natZ_lt.mpr (Nat.zero_lt_succ _)
    rcases mem_pair.mp v with p|p
    · have w : a ∈ natZ 0 := by rw [p]; simp
      simp [natZ] at w
    have w : a ∈ natZ 0 := by rw [p]; simp
    simp [natZ] at w

def Clusters (A E x t : Z) :=
  ∀ n ∈ omegaZ, ∃ y ∈ A, SameTo n x y ∧ SameTo n t (ev E y)
def asks (E I x t n y : Z) :=
  SameTo n x y ∧ ∀ j ∈ insert n n, ev t (ev I j) = ev (ev E y) (ev I j)

theorem ask_all (m : ModelsZF D) (dc : DC D) (a : A ∈ D) (e : E ∈ D)
    (b : x ∈ D) (t' : t ∈ D) (h : Clusters A E x t)
    (v : I ∈ D) (q : IsFunc omegaZ omegaZ I) :
    ∃ X ∈ D, IsFunc omegaZ A X ∧ ∀ n ∈ omegaZ, asks E I x t n (ev X n) := by
  have y := b
  refine choices m dc a (E := asks E I x t) ?_ ?_
  · unfold asks SameTo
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
