import Goldberg.Earliest

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

open Foundations Construct
variable {α β : Type} {f : Z → Z} {d' : α → Z}

variable {φ : Form (Fin 2)} {T' : Z}

namespace Passage
variable (ps : Passage M N f)
include ps

theorem omega (w : omegaZ ∈ M) : f omegaZ = omegaZ :=
  Seed.omega_iff.mp ((ps.transfer (d' := fun _ : Fin 1 => omegaZ)
    (Seed.omega_code 0) (fun _ => w)).mp (Seed.omega_iff.mpr rfl))

theorem natural (w : omegaZ ∈ M) (h : x ∈ omegaZ) : f x = x := by
  obtain ⟨n,rfl⟩ := omegaZ_cases h
  have q (k) := ps.source _ w (natZ_in_omega k)
  induction n with
  | zero =>
    have v : Expressible (fun _ (u : Fin 1 → Z) => ∀ x ∈ u 0, x ≠ x) := by
      firstOrder
    have e := (ps.transfer (d' := fun _ : Fin 1 => natZ 0) v (fun _ => q 0)).mp
      (by change ∀ x ∈ natZ 0, x ≠ x; simp [natZ])
    rw [show natZ 0 = ∅ by simp [natZ]] at *
    exact (eq_empty _).mpr (fun _ a => e _ a rfl)
  | succ n ih =>
    have v : Expressible (fun _ (u : Fin 2 → Z) => Succ (u 0) (u 1)) := by
      unfold Succ
      firstOrder
    have e : Succ (f (natZ n)) (f (natZ (n+1))) :=
      (ps.transfer (d' := ![natZ n,natZ (n+1)]) v
        (by intro i; fin_cases i; exact q _; exact q _)).mp ((succ_iff _ _).mpr rfl)
    rw [ih (natZ_in_omega _)] at e
    exact ((succ_iff _ _).mp e).symm

theorem real (w : omegaZ ∈ M) (a : x ∈ M) (h : x ⊆ omegaZ) : f x = x := by
  have v : Expressible (fun _ (u : Fin 2 → Z) => u 0 ⊆ u 1) := by firstOrder
  have e : f x ⊆ f omegaZ := (ps.transfer (d' := ![x,omegaZ]) v
    (by intro i; fin_cases i; exact a; exact w)).mp h
  rw [ps.omega w] at e
  have k (z) (i : z ∈ omegaZ) : z ∈ x ↔ z ∈ f x := by
    rw [ps.elem.mem (ps.source _ w i) a,ps.natural w i]
  ext z
  exact ⟨fun j => (k _ (e j)).mpr j,fun j => (k _ (h j)).mp j⟩

end Passage

end
end VerificationMaster.Goldberg
