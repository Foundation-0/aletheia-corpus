/- Reading edition
Defines hypotheses on paired torsion data and chart choices and formulates determinant,
coordinate height, local absolute value and negative logarithmic sum bounds.
-/

import P.Arithmetic.P.PairedTorsionEvaluationStages

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.One (lead LeadingMinorPivotBounds)
open ArithmeticCore.V.Main7.SubstMap (subst)
open StatementData (ht)
open Fintype (card)

section Hyp
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} {φ : Type}

def PairedTorsionHypotheses (d : HeightSetup F s r) (k θ g : ℕ) (𝓛 : RationalPolynomialData (Fin s) r) (c : 𝓛.γ → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (Fin s ⊕ Fin r) F)
    (S : Finset (FinitePlace F)) : Prop :=
  0 < k ∧ 0 < s ∧ 0 < r ∧ s + r ≤ d.K ∧ d.D + 1 ≤ d.T ∧ d.T ≤ d.W ∧ (d.K + 1) ^ d.K ≤ d.W ∧
  r * d.T + 3 ≤ θ + d.y ∧
  20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) ≤ d.T ∧
  d.W ≤ g ∧ 𝓛.Size2 g ∧ IsTangentFrameAt 𝓛 c d.x V A ∧ (importedProjectiveLevelBound 0 2 g : ℝ) * (height2 c + fieldConstant2 F) ≤ d.J ∧
  ∑ l, ht (d.x l) ≤ d.K * d.J ∧ ¬ hasSmallTangentRelation d.x V (d.J / k) ∧
  (∀ a l, QuotOfSize2 ((g + 1) ^ 3) (Sum.elim c d.x) (V a l)) ∧
  RectangleScalingConditions d.K d.D d.W d.x d.J d.u d.integerShift d.κ₁ S ∧
  AdaptedTangentBasisConditions d.x V (fun w => rectanglePlaceMatrix (d.κ₁ w) (d.u false)) d.ν d.L ∧ (∀ a, d.J / k < d.L a) ∧
  d.t = importedProjectiveLevelBound 0 2 g

def AdmissibleChartChoices (d : HeightSetup F s r) (g : ℕ) (ch : StageChoices s r φ) : Prop :=
  (∀ f, (ch.shape f).IsAdmissible12 d.W) ∧
  (∀ κ, κ.IsAdmissible12 d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ ∧ ch.order (ch.cls κ τ) = τ) ∧
  (∀ j : Fin (s + 1), ((d.eventual_base_mem (ch.π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0) ∧
  d.J ≤ importedProjectiveLevelBound 0 2 g * ht (d.x ch.l₁)

def finiteKindOneLogSum (d : HeightSetup F s r) (S : Finset (FinitePlace F)) : ℝ :=
  -(∑ w ∈ S with (d.κ₁ w).kind = 1, Real.log (w (d.u false)))

def HeightSetup.negLogDiagonalSum (d : HeightSetup F s r) [Fintype φ] (ch : StageChoices s r φ) (j : Fin (s + 1)) :
    ℝ :=
  -(∑ w : InfinitePlace F, w.mult * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.stageFactorization ch (d.infinitePlaceClass ch w) j).2 i i)) +
    ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.stageFactorization ch (d.finitePlaceClass ch w) j).2 i i)))
end Hyp

def ForAllAdmissibleTorsionData (P : ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ],
    HeightSetup F s r → ℕ → ℕ → ℕ → StageChoices s r φ → Finset (FinitePlace F) → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ] (d : HeightSetup F s r)
    (k θ g : ℕ) (𝓛 : RationalPolynomialData (Fin s) r) (c : 𝓛.γ → F) V A (S : Finset (FinitePlace F))
    (ch : StageChoices s r φ), PairedTorsionHypotheses d k θ g 𝓛 c V A S → AdmissibleChartChoices d g ch → P F s r φ d k θ g ch S

def NonsingularColumnChoicesExist : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (d : HeightSetup F s r)
  (V : Matrix (Fin s) (Fin s ⊕ Fin r) F), (∀ l, d.x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ d.ν = logTangentMatrix d.x V * C) →
  ∃ π : ℕ → Fin (s + r) → Fin s ⊕ Fin r,
    ∀ j : Fin (s + 1), ((d.eventual_base_mem (π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0

def TorsionCutParameterBound : Prop := GrowthIterationProperties → QuotientHeightBound (importedProjectiveLevelBound 0 1) → ForAllAdmissibleTorsionData
  fun _ _ _ _ _ _ _ d _ θ g ch _ => (d.exists_routing ch).CutParameters d.W d.T θ (importedProjectiveLevelBound 0 2 g)

def TorsionScaleAdmissibility : Prop := TriangularFactorization → ForAllAdmissibleTorsionData
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.exists_routing ch).AdmissibleScale (d.stageRepresentatives ch e) d.D d.W d.T e d.t

def TorsionNonvanishingCondition : Prop := TriangularFactorization → ForAllAdmissibleTorsionData
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.exists_routing ch).HoldsOnWiringData (d.stageRepresentatives ch e) (· ≠ 0)

def TorsionCoordinateHeightBound : Prop := GrowthIterationProperties → QuotientHeightBound (importedProjectiveLevelBound 0 1) → TriangularFactorization → ForAllAdmissibleTorsionData
  fun _ _ _ _ _ _ _ d _ _ g ch _ => ∀ e,
    (d.exists_routing ch).allEntriesSatisfy (d.stageRepresentatives ch e) (ht · ≤ importedProjectiveLevelBound 0 2 g * d.J)

def TorsionChartEquationsVanish : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ]
  (d : HeightSetup F s r) (k θ g : ℕ) (𝓛 : RationalPolynomialData (Fin s) r) (c : 𝓛.γ → F) V A
  (S : Finset (FinitePlace F)) (ch : StageChoices s r φ), PairedTorsionHypotheses d k θ g 𝓛 c V A S →
  AdmissibleChartChoices d g ch → ∀ e i, differenceChartEquations (fun i => subst c (𝓛.ρ i)) (d.stageRepresentatives ch e) i = 0

def InfinitePlaceChartBound : Prop := LeadingMinorPivotBounds → TriangularFactorization → ForAllAdmissibleTorsionData
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : InfinitePlace F) i,
    w ((d.exists_routing ch).variableAssignment (d.stageRepresentatives ch e) j (d.infinitePlaceClass ch w) i) ≤ 1

def FinitePlaceChartBound : Prop := LeadingMinorPivotBounds → TriangularFactorization → ForAllAdmissibleTorsionData
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : FinitePlace F) i,
    w ((d.exists_routing ch).variableAssignment (d.stageRepresentatives ch e) j (d.finitePlaceClass ch w) i) ≤ 1

def DiagonalLogSumLowerBound : Prop := LeadingMinorPivotBounds → TriangularFactorization → ForAllAdmissibleTorsionData
  fun F _ _ s r _ _ d _ _ _ ch S => ∀ j : Fin (s + 1), finiteKindOneLogSum d S +
    finrank ℚ F * (∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.logScale5 -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * fieldConstant2 F)) ≤ d.negLogDiagonalSum ch j

def SectionMassInequality : Prop := ForAllAdmissibleTorsionData fun F _ _ s r _ _ d _ _ _ _ _ => ∀ j : Fin (s + 1),
  d.first ≤ j.val → ∀ R Γ : ℝ, 0 ≤ R → R ≤ 2 * d.K * d.J →
  R + ∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.logScale5 -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * fieldConstant2 F) ≤ Γ →
  d.J ≤ (d.T - 2 * d.sectionMassDefect j - 1 : ℕ) * Γ - (d.D + 1) * R - 10 * (d.K + 1) ^ 2 * d.J -
    d.power2 j * d.logScale5

def IndexedBetaLogSumLowerBound : Prop := LeadingMinorPivotBounds → TriangularFactorization → DiagonalLogSumLowerBound → SectionMassInequality → FiniteScaleLogSumBound →
  ForAllAdmissibleTorsionData fun F _ _ s _ _ _ d _ _ _ ch _ => ∀ e (j : Fin (s + 1)), d.first ≤ j.val →
    finrank ℚ F * d.J ≤ negativeLocalLogSum ((d.stageRepresentatives ch e).β (some j)) (d.infinitePlaceClass ch) (d.finitePlaceClass ch)

def UnindexedBetaLogSumLowerBound : Prop := CoordinatePowerLocalLogLowerBound → ForAllAdmissibleTorsionData fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e,
  finrank ℚ F * d.J ≤ negativeLocalLogSum ((d.stageRepresentatives ch e).β none) (d.infinitePlaceClass ch) (d.finitePlaceClass ch)

def ParameterBoundStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k s r W T y g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), 0 < k → 0 < s → s + r ≤ K → T ≤ W → (K + 1) ^ K ≤ W →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  (importedProjectiveLevelBound 0 2 g : ℝ) * (height2 c + fieldConstant2 F) ≤ J → k ≤ g ∧ s + r ≤ g ∧ 0 ≤ J

end ArithmeticCore.FixedDegree2
