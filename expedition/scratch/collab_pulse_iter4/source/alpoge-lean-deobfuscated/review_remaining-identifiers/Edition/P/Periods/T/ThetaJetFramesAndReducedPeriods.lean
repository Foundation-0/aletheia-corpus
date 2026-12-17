/- Reading edition
Defines theta jet vectors, triangular derivative families, relabeling symmetries of theta
tables, and reduced or bounded conditions on period matrix and characteristic pairs used
for frame comparisons.
-/

import P.Periods.T.ThetaDeterminantIntegralityConditions
import P.Periods.T.ThetaFramesAndCharacteristicTransforms
import P.Periods.T.ThetaJetSeriesConvergence

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ}

def thetaJetWeight (e : Bool) (x : Fin g → ℂ) : ThetaColumnIndex g → ℂ
  | .inl (.inl e') => if e' = e then 1 else 0
  | .inl (.inr j) => if e then x j else 0
  | .inr p => x p.1.1 * x p.1.2

noncomputable def weightedThetaSeries4 (e : Bool) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (b : V (Fin g))
    (t : ThetaColumnIndex g) : ℂ :=
  ∑' l, thetaJetWeight e (characteristicShift b l) t * (ex (2 * (characteristicShift b l ⬝ᵥ z)) * term Ω b l)

def HasBlockDeterminantShape (c : ℂ) (B : Matrix (ThetaColumnIndex g) (ThetaColumnIndex g) ℂ) : Prop :=
  ∃ X A Y Z, B = fromBlocks (fromBlocks 1 X 0 A) Y 0 Z ∧ A.det ^ 4 = c ^ 8 ∧ Z.det ^ 4 = c ^ (8 * (g + 1))

@[ext] structure ThetaTransformation2 (g M : ℕ) where
  left : LayeredIndex (Fin g) M → LayeredIndex (Fin g) M
  right : LayeredIndex (Fin g) M → LayeredIndex (Fin g) M
  phase : ThetaRowIndex g M → ℂ
  leftSurj : Function.Surjective left
  rightSurj : Function.Surjective right
  hPhasePow : ∀ r, phase r ^ (4 * M ^ 2) = 1
  rowSupportSize : ∀ χ, IsCharacteristicCover2 χ → IsCharacteristicCover2 (left ∘ χ)

namespace ThetaTransformation2

variable (s : ThetaTransformation2 g M)

noncomputable def transformedJetRow (P : ThetaEvaluationPoint g) (r : ThetaRowIndex g M) : ThetaColumnIndex g → ℂ :=
  s.phase r • thetaJetEntry M P (r.map s.left s.right)

def HasTriangularJetRelation (c d : ℂ) (P Q : ThetaEvaluationPoint g) : Prop := ∃ B, HasBlockDeterminantShape c B ∧
  ∀ r, thetaJetEntry M P r = (if r.isRight then d else c) • s.transformedJetRow Q r ᵥ* B

def AffineCompatible (P Q : ThetaEvaluationPoint g) : Prop := ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ s.HasTriangularJetRelation c d P Q

def IsBiTotal : Prop :=
  (∀ P, CellAssignment P.1 → ∃ Q, CellAssignment Q.1 ∧ s.AffineCompatible P Q) ∧ ∀ Q, CellAssignment Q.1 → ∃ P, CellAssignment P.1 ∧ s.AffineCompatible P Q

end ThetaTransformation2

noncomputable def shiftedImaginaryQuadraticForm (P : ThetaEvaluationPoint g) (x : Fin g → ℝ) : ℝ := imaginaryQuadForm P.1 x + 2 * ∑ i, x i * (P.2 i).im

structure IsReducedThetaPoint (M : ℕ) (P : ThetaEvaluationPoint g) : Prop where
  reduced : IsSiegelReduced3 P.1
  reBound : ∀ i, |(P.2 i).re| ≤ 1
  nonneg : ∀ l : Fin g → ℤ, 0 ≤ shiftedImaginaryQuadraticForm P fun i => l i / M

structure ThetaPointLowerBound (M R : ℕ) (P : ThetaEvaluationPoint g) : Prop where
  hReduced17 : ImaginaryPartLowerBound (1 / R) P.1
  le : ∀ l : Fin g → ℤ, (∑ i, ((l i : ℝ) / M) ^ 2) / R - R ≤ shiftedImaginaryQuadraticForm P fun i => l i / M

noncomputable def thetaPointOfCoords (M : ℕ) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) : ThetaEvaluationPoint g :=
  (periodMatrixOfCoords M (ξ ∘ .inl) + diagonal fun i => M ^ 2 * ξ (.inr i), fun i => M ^ 2 * ξ (.inr i))

noncomputable def thetaCoordinateShiftExponent (g M : ℕ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim 0 fun _ => M ^ 2)

end PeriodLatticeRealization
