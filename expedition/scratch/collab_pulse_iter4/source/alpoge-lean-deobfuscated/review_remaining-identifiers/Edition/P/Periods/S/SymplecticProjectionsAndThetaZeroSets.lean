/- Reading edition
Defines complex-linear self-adjoint projections, symplectic embeddings and dual lattices,
then formulates a bounded projection property for subgroups cut out by theta sections.
-/

import P.Periods.P.PeriodLatticeClassificationPredicates
import P.Periods.T.ThetaTranslateSeparationByDuality

namespace PeriodLatticeRealization

open Transcendence.K Matrix

variable {g c : ℕ}

structure IsSymplecticProjection (Ω : Matrix (Fin g) (Fin g) ℂ) (e : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a, remaining_condition Ω (e a) = N *ᵥ remaining_condition Ω a
  adjoint : ∀ a b, sym (e a) b = sym a (e b)
  idempotent : ∀ a, e (e a) = e a

structure IsIntegralSymplecticEmbedding (Ω : Matrix (Fin g) (Fin g) ℂ) (Ω' : Matrix (Fin c) (Fin c) ℂ) (T : V (Fin c) →ₗ[ℝ] V (Fin g)) :
    Prop where
  siegelProof : CellAssignment Ω'
  linear : ∃ A : Matrix (Fin g) (Fin c) ℂ, ∀ a, remaining_condition Ω (T a) = A *ᵥ remaining_condition Ω' a
  form : ∀ a b, sym (T a) (T b) = sym a b
  integral : ∀ a l, T a = localShiftPoint l → ∃ l', a = localShiftPoint l'

def integerPointSubgroup (g : ℕ) : AddSubgroup (V (Fin g)) := (AddMonoidHom.mk' localShiftPoint PiIExponential.latticePoint_add).range

def dualLattice2 (Λ : AddSubgroup (V (Fin g))) : AddSubgroup (V (Fin g)) where
  carrier := {b | IsDualLatticeVector Λ b}
  add_mem' := IsDualLatticeVector.add
  zero_mem' _ _ := ⟨0, by simp [sym]⟩
  neg_mem' h l hl := (h l hl).elim fun n e => ⟨-n, by rw [PiIExponential.sym_neg_left, e, Int.cast_neg]⟩

def ThetaZeroSubgroupProjectionBound : Prop := ∀ (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (H : AddSubgroup (V (Fin g)))
  (S : Set (V (Fin g) → ℂ)), CellAssignment Ω → Even N → N ≠ 0 → (∀ F ∈ S, IsWeightedAutomorphic N Ω 1 F) → (∀ x, x ∈ H ↔ ∀ F ∈ S, F x = 0) →
  ∃ e, IsSymplecticProjection Ω e ∧ (∀ x, e x ∈ H) ∧
    ∀ x ∈ H, ∃ l, (relationDegree2 g N ^ 2).factorial • (x - e x) = (N : ℝ) • localShiftPoint l

end PeriodLatticeRealization
