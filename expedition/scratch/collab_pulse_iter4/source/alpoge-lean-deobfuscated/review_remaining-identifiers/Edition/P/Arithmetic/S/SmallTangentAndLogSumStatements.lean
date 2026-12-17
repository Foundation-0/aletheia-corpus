/- Reading edition
Defines propositions asserting small tangent relations in zero codimension, a large
coordinate when no small tangent exists, lower bounds for coordinate power local log sums,
finite-scale log sum bounds, and stage construction from scaling.
-/

import P.Arithmetic.T.TangentBasesAndStageConstruction

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.One (LeadingMinorPivotBounds)
open StatementData (ht)
open Fintype (card)

def SmallTangentOfZeroCodimension : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (x : Fin s ⊕ Fin 0 → F)
  (V : Matrix (Fin s) (Fin s ⊕ Fin 0) F) (X : ℝ), 0 < s → 0 ≤ X → (∀ l, x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) → hasSmallTangentRelation x V X

def LargeCoordinateOfNoSmallTangent : Prop := GrowthIterationProperties → IntegralScalingEstimates →
    QuotientHeightBound (importedProjectiveLevelBound 0 1) →
  ∀ (F : Type) [Field F] [NumberField F] (k s r g : ℕ) (𝓛 : RationalPolynomialData (Fin s) r) (c : 𝓛.γ → F)
    (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → k ≤ g → s + r ≤ g → IsTangentFrameAt 𝓛 c x V A →
    (∀ a l, QuotOfSize2 ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
    (importedProjectiveLevelBound 0 2 g : ℝ) * (height2 c + fieldConstant2 F) ≤ J → ¬ hasSmallTangentRelation x V (J / k) →
    ∃ l, J ≤ importedProjectiveLevelBound 0 2 g * ht (x l)

def CoordinatePowerLocalLogLowerBound : Prop := ∀ (F ι φ : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (integerShift : InfinitePlace F → RectangleRepresentation ι)
  (κ₁ : FinitePlace F → RectangleRepresentation ι) (S : Finset (FinitePlace F)) (sh : φ → RectangleRepresentation ι)
  (a : InfinitePlace F → φ) (b : FinitePlace F → φ) (l₁ : ι) (e t : ℕ), (∀ l, x l ≠ 0) →
  RectangleScalingConditions K D W x J u integerShift κ₁ S → (∀ w, sh (a w) = integerShift w) → (∀ w, sh (b w) = κ₁ w) →
  finrank ℚ F * t * ht (x l₁) ≤
    negativeLocalLogSum (fun f => x l₁ ^ (if 0 ≤ (sh f).e l₁ then e + t else e)) a b

def FiniteScaleLogSumBound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (integerShift : InfinitePlace F → RectangleRepresentation ι)
  (κ₁ : FinitePlace F → RectangleRepresentation ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  RectangleScalingConditions K D W x J u integerShift κ₁ S →
  -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) ≤ 2 * finrank ℚ F * ∑ l, ht (x l)

def StageConstructionFromScaling : Prop := GrowthIterationProperties → PolynomialBoundProperties → IntegralScalingEstimates →
  QuotientHeightBound (importedProjectiveLevelBound 0 1) → LeadingMinorPivotBounds → TriangularFactorization →
      RectangleOrderEnumeration → StageRepresentativeConstruction (importedProjectiveLevelBound 0 2)

end ArithmeticCore.FixedDegree2
