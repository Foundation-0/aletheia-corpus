/- Reading edition
Defines lattice-preserving symplectic correspondences and a theta transformation condition
relating a half-lattice translation, a nonzero multiplier and a determinant identity.
-/

import P.Periods.T.ThetaReductionAndTransformationCriteria

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure ShiftCompatibleCorrespondence (ν : Type) [Fintype ν] where
  map : V ν ≃ₗ[ℝ] V ν
  cellsFromWires : (ν → ℤ) × (ν → ℤ)
  inverseMap : ∀ l, ∃ l', map (localShiftPoint l) = localShiftPoint l'
  forwardMap : ∀ l, ∃ l', map.symm (localShiftPoint l) = localShiftPoint l'
  sym_map : ∀ a b, sym (map a) (map b) = sym a b

def ShiftCompatibleCorrespondence.IsThetaTransformation (T : ShiftCompatibleCorrespondence ν) (Ω W : Matrix ν ν ℂ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ (∃ A : Matrix ν ν ℂ, A.det ^ 4 = κ ^ 8 ∧ ∀ a, remaining_condition W (T.map a) = A *ᵥ remaining_condition Ω a) ∧
    ∀ a, thetaChar Ω a = κ * translateWitt 1 (scaledShiftPoint 2 T.cellsFromWires) (thetaChar W) (T.map a)

end PeriodLatticeRealization
