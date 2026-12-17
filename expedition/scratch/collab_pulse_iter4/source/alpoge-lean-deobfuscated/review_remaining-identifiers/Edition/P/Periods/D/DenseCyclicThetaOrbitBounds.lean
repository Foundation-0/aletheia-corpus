/- Reading edition
Defines density of nonnegative multiples of a rational point and formulates degree and
height bounds for associated dense theta orbits.
-/

import P.Periods.D.DenseThetaOrbitsAndHeightCriteria
import P.AdditionalResults.G.GaloisActionOnAbelianVarietyPoints

namespace PeriodLatticeRealization

open Transcendence.K AbelianVarietyGalois AlgebraicGeometry Matrix Height Module

def HasDenseMultiples {K : ComplexSubfield} {A : AbelianVariety3 K} (P : CoordinateFamily A (RingHom.id K)) : Prop :=
  ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j : ℕ, ⊤ ≤ (j • P).schemeHom ⁻¹ᵁ O

def DenseThetaOrbitBound (g N d c : ℕ) : Prop := ∀ (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K) (σ : K →+* ℂ) (U : _)
  (t : Fin g → _) (u : _ →+ CoordinateFamily A σ) (Ω T : Matrix (Fin g) (Fin g) ℂ) (P : CoordinateFamily A (RingHom.id K)) (a : V (Fin g)),
  finrank ℚ K ≤ d → dim A = g → IsNormalizedExponential (U := U) t u → CellAssignment Ω → T.det ≠ 0 →
  (∀ v, u (T *ᵥ v) = 0 ↔ ∃ m : _ ⊕ Fin g → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
  u (T *ᵥ remaining_condition Ω a) = CoordinateFamily.map A σ σ.comp_id P → HasDenseMultiples P →
  ∃ (L : ComplexSubfield) (_ : NumberField L) (o : DenseThetaOrbit g N L), finrank ℚ L ≤ c ∧ o.Ω = Ω ∧ o.a = N • a ∧
    (∃ η, o.HasThetaHeightBound η) ∧ ∀ η, o.HasThetaHeightBound η → 1 + logHeight (o.y 0) ≤ c * η

def DenseThetaOrbitBoundOfMatrixHeight : Prop := HeightFunctions.MatrixHeightBoundExists →
  ∀ g N d : ℕ, g ≠ 0 → 2 * reductionConstant g ≤ N → 8 ∣ N → ∃ c, DenseThetaOrbitBound g N d c

end PeriodLatticeRealization
