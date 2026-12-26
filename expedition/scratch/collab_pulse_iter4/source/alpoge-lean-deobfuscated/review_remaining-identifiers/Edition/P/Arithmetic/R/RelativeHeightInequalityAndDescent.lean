/- Reading edition
Combines paired torsion estimates, formulates recursive bounds for descent through
rational tangent systems and specializes the relative height inequality to extensions of
ℚ.
-/

import P.Arithmetic.P.PairedTorsionStageConstruction
import P.Arithmetic.W.WittSubstitutionFiltrationLemmas

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.One (lead LeadingMinorPivotBounds)
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)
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
  d.W ≤ g ∧ 𝓛.Size2 g ∧ IsTangentFrameAt 𝓛 c d.x V A ∧ (importedProjectiveLevelBound 0 2 g : ℝ) * (parameterHeight c + fieldConstant2 F) ≤ d.J ∧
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
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.exists_routing ch).AdmissibleScale (d.evaluationData3 ch e) d.D d.W d.T e d.t

def TorsionNonvanishingCondition : Prop := TriangularFactorization → ForAllAdmissibleTorsionData
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.exists_routing ch).HoldsOnWiringData (d.evaluationData3 ch e) (· ≠ 0)

def TorsionCoordinateHeightBound : Prop := GrowthIterationProperties → QuotientHeightBound (importedProjectiveLevelBound 0 1) → TriangularFactorization → ForAllAdmissibleTorsionData
  fun _ _ _ _ _ _ _ d _ _ g ch _ => ∀ e,
    (d.exists_routing ch).allEntriesSatisfy (d.evaluationData3 ch e) (ht · ≤ importedProjectiveLevelBound 0 2 g * d.J)

def TorsionChartEquationsVanish : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ]
  (d : HeightSetup F s r) (k θ g : ℕ) (𝓛 : RationalPolynomialData (Fin s) r) (c : 𝓛.γ → F) V A
  (S : Finset (FinitePlace F)) (ch : StageChoices s r φ), PairedTorsionHypotheses d k θ g 𝓛 c V A S →
  AdmissibleChartChoices d g ch → ∀ e i, differenceChartEquations (fun i => subst c (𝓛.ρ i)) (d.evaluationData3 ch e) i = 0

def InfinitePlaceChartBound : Prop := LeadingMinorPivotBounds → TriangularFactorization → ForAllAdmissibleTorsionData
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : InfinitePlace F) i,
    w ((d.exists_routing ch).variableAssignment (d.evaluationData3 ch e) j (d.infinitePlaceClass ch w) i) ≤ 1

def FinitePlaceChartBound : Prop := LeadingMinorPivotBounds → TriangularFactorization → ForAllAdmissibleTorsionData
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : FinitePlace F) i,
    w ((d.exists_routing ch).variableAssignment (d.evaluationData3 ch e) j (d.finitePlaceClass ch w) i) ≤ 1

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
    finrank ℚ F * d.J ≤ negLogPlaceSum ((d.evaluationData3 ch e).β (some j)) (d.infinitePlaceClass ch) (d.finitePlaceClass ch)

def UnindexedBetaLogSumLowerBound : Prop := CoordinatePowerLocalLogLowerBound → ForAllAdmissibleTorsionData fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e,
  finrank ℚ F * d.J ≤ negLogPlaceSum ((d.evaluationData3 ch e).β none) (d.infinitePlaceClass ch) (d.finitePlaceClass ch)

def ParameterBoundStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k s r W T y g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), 0 < k → 0 < s → s + r ≤ K → T ≤ W → (K + 1) ^ K ≤ W →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  (importedProjectiveLevelBound 0 2 g : ℝ) * (parameterHeight c + fieldConstant2 F) ≤ J → k ≤ g ∧ s + r ≤ g ∧ 0 ≤ J

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.One (LeadingMinorPivotBounds)

theorem assemble_torsion_evaluation (hz : SmallTangentOfZeroCodimension) (hh : LargeCoordinateOfNoSmallTangent)
    (hb : ParameterBoundStatement) (hfc : NonsingularColumnChoicesExist) (hn : TorsionCutParameterBound) (hfi : TorsionScaleAdmissibility)
    (hu : TorsionNonvanishingCondition) (he : TorsionCoordinateHeightBound) (hrel : TorsionChartEquationsVanish) (hinf : InfinitePlaceChartBound)
    (hfin : FinitePlaceChartBound) (hAux84 : IndexedBetaLogSumLowerBound) (hg : DiagonalLogSumLowerBound) (hm : SectionMassInequality)
    (hx : FiniteScaleLogSumBound) (productConfig : UnindexedBetaLogSumLowerBound) (hCoordLogLower : CoordinatePowerLocalLogLowerBound) : StageConstructionFromScaling := by
  intro hF hB hBD hQ hP hD hC F _ _ K k s r D W T θ y g 𝓛 c x V A J u integerShift κ₁ S ν L hk hs hK hLast
    hKBound22 hKW hθ hT hTorus3 hL hHeightBound53 hIndexJ hxJ hPhiInput hxSpec12 hCardLeTwo2 hBelowFind hLProdLower
  obtain ⟨hSGood, hsg, hSBound⟩ := hb F K k s r W T y g 𝓛.γ c J hk hs hK hKBound22 hKW hT hTorus3 hIndexJ
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (hz F s x V (J / k) hs (div_nonneg hSBound (Nat.cast_nonneg _)) hHeightBound53.ne_zero hHeightBound53.dual)
      hPhiInput
  obtain ⟨l₁, hl₁⟩ := hh hF hBD hQ F k s r g 𝓛 c x V A J hk hs hSGood hsg hHeightBound53 hxSpec12 hIndexJ hPhiInput
  let d : HeightSetup F s r := ⟨K, D, W, T, y, importedProjectiveLevelBound 0 2 g, J, x, ν, L, u, integerShift, κ₁⟩
  obtain ⟨π, hπ⟩ := hfc F s r d V hHeightBound53.ne_zero hHeightBound53.dual hBelowFind.1
  obtain ⟨φ, hφ, κ, τ, hcard, hClsSpec, hsurj⟩ := hC s r K W hs hK hKW
  classical
  have hZeroMem : (⟨0, false, 0, .inl ⟨0, hs⟩⟩ : RectangleRepresentation (Fin s ⊕ Fin r)).IsAdmissible12 W :=
    ⟨fun _ => by simp, fun _ => rfl, fun h => absurd h (by simp)⟩
  have hPhiNonempty : Nonempty φ := ⟨(hsurj _ hZeroMem fun _ => finSumFinEquiv.symm).choose⟩
  let cls : RectangleRepresentation (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ :=
    fun κ' τ' => if h : κ'.IsAdmissible12 W then (hsurj κ' h τ').choose else Classical.choice hPhiNonempty
  let ch : StageChoices s r φ := ⟨π, l₁, κ, τ, cls⟩
  have hp : PairedTorsionHypotheses d k θ g 𝓛 c V A S :=
    ⟨hk, hs, hr, hK, hLast, hKBound22, hKW, hθ, hT, hTorus3, hL, hHeightBound53, hIndexJ, hxJ, hPhiInput, hxSpec12, hCardLeTwo2, hBelowFind, hLProdLower,
      rfl⟩
  have hc : AdmissibleChartChoices d g ch := by
    refine ⟨hClsSpec, fun κ' h τ' => ?_, hπ, hl₁⟩
    have hClsEq : cls κ' τ' = (hsurj κ' h τ').choose := by
      have h' : κ'.IsAdmissible12 W := h
      simp only [cls]
      split_ifs
      rfl
    show κ (cls κ' τ') = κ' ∧ τ (cls κ' τ') = τ'
    rw [hClsEq]
    exact (hsurj κ' h τ').choose_spec
  refine ⟨φ, hφ, d.exists_routing ch, hcard, hn hF hQ F s r φ d k θ g 𝓛 c V A S ch hp hc, fun e =>
    ⟨d.evaluationData3 ch e, d.infinitePlaceClass ch, d.finitePlaceClass ch, rfl,
      hfi hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, hu hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      he hF hQ hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hrel F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hinf hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hfin hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, fun j hj => ?_⟩⟩
  cases j with
  | none => exact productConfig hCoordLogLower F s r φ d k θ g 𝓛 c V A S ch hp hc e
  | some j' => exact hAux84 hP hD hg hm hx F s r φ d k θ g 𝓛 c V A S ch hp hc e j' (hj j' rfl)

end ArithmeticCore.FixedDegree2

end

namespace ArithmeticCore.FixedDegree2
open ArithmeticCore.V.FourPointHypotheses

def SectionMassInequalityFromGrowth : Prop := GrowthIterationProperties → SectionMassInequality

end ArithmeticCore.FixedDegree2

namespace ArithmeticCore.FixedDegree2
open ArithmeticCore.V.FourPointHypotheses

def InfinitePlaceChartBoundFromGrowth : Prop := GrowthIterationProperties → InfinitePlaceChartBound

def DiagonalLogSumBoundFromGrowth : Prop := GrowthIterationProperties → DiagonalLogSumLowerBound

def IndexedBetaLogSumBoundFromGrowth : Prop := GrowthIterationProperties → IndexedBetaLogSumLowerBound

end ArithmeticCore.FixedDegree2

namespace ArithmeticCore.FixedDegree2

theorem assemble_torsion_with_growth (hz : SmallTangentOfZeroCodimension) (hh : LargeCoordinateOfNoSmallTangent)
    (hb : ParameterBoundStatement) (hfc : NonsingularColumnChoicesExist) (hn : TorsionCutParameterBound) (hfi : TorsionScaleAdmissibility)
    (hu : TorsionNonvanishingCondition) (he : TorsionCoordinateHeightBound) (hrel : TorsionChartEquationsVanish) (hinf : InfinitePlaceChartBoundFromGrowth)
    (hfin : FinitePlaceChartBound)
    (hAux84 : IndexedBetaLogSumBoundFromGrowth) (hg : DiagonalLogSumBoundFromGrowth) (hm : SectionMassInequalityFromGrowth) (hx : FiniteScaleLogSumBound)
    (productConfig : UnindexedBetaLogSumLowerBound) (hCoordLogLower : CoordinatePowerLocalLogLowerBound) : StageConstructionFromScaling := fun hF =>
  assemble_torsion_evaluation hz hh hb hfc hn hfi hu he hrel
    (hinf hF) hfin (hAux84 hF) (hg hF) (hm hF) hx productConfig hCoordLogLower hF

end ArithmeticCore.FixedDegree2

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2 ArithmeticCore.UniformExplicitBoundsForm
open StatementData (ht logarithmicRadical2)

def RelativeHeightInequality (r n C B : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F]
  [NumberField F]
  [Algebra k F], finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical2 x + Real.log |(discr F : ℝ)| / finrank ℚ F) + C *
      logDegreeDiscScale B k

def ExplicitRelativeHeightInequality2 : Prop := ∀ r n : ℕ,
  RelativeHeightInequality r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))
    (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

def RelativeHeightInequalityReduction : Prop := heightScaleProperties → GrowthIterationProperties → RegularStateReduction → (∀ d, zeroDimHeightBound d (importedProjectiveLevelBound d
  3)) →
  charpolyCoeffHeightComparison → HeightComparison → ExplicitRelativeHeightInequality2

theorem sharp_fixed_degree_of_relative (h : ExplicitRelativeHeightInequality2) : SharpInequalityFixedDegree2 := fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [logDegreeDiscScale, logRootDiscriminant, discr_rat] using this

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
  ArithmeticCore.UniformExplicitBoundsForm
open StatementData (ht logarithmicRadical2)

def descentLevelIncrement (d : ℕ) : ℕ := 8 * (d + 3) + 1460 * (d + 11)

def descentProjectiveBound (d L : ℕ) : ℕ := importedProjectiveLevelBound d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))

def recursiveHeightThreshold (d n L : ℕ) : ℕ := mainScaleExponent (ArithmeticCore.One.factorialBound d ^ 3) (2 * (n + 2)) (L + 8
  * (d + 3)) d

def recursiveHeightFactor (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => importedProjectiveLevelBound d 3 (2 ^ 2 ^ L)
  | s + 1, L => 2 ^ 2 ^ recursiveHeightThreshold d n L * (descentProjectiveBound d L + 1) ^ (d + 1) *
      recursiveHeightFactor d n s (L + descentLevelIncrement d)

def recursiveScaleExponent (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, L => max (2 ^ recursiveHeightThreshold d n L) (recursiveScaleExponent d n s (L + descentLevelIncrement d))

def TangentSystemSizeMonotone : Prop := ∀ (σ : Type) (r : ℕ) (𝓛 : RationalPolynomialData σ r) (g g' : ℕ), g ≤ g' → 𝓛.Size2 g →
  𝓛.Size2 g'

def TrivialSystemExists : Prop := ∀ (k : Type) [Field k] [NumberField k] (d : ℕ), ∃ (𝓛 : RationalPolynomialData (Fin d) 0)
  (c : 𝓛.γ → k),
  𝓛.s = d ∧ 𝓛.Size2 0 ∧ parameterHeight c = 1 ∧ ∀ a, isRegularAtPoint 𝓛 c a

def ProjectiveBoundDominatesInput : Prop := ∀ d b : ℕ, b ≤ importedProjectiveLevelBound d 3 b

def ProjectiveBoundMonotone : Prop := ∀ d b b' : ℕ, b ≤ b' → importedProjectiveLevelBound d 3 b ≤ importedProjectiveLevelBound d 3 b'

def DescentLevelGrowthBound : Prop := ∀ d L : ℕ, (descentProjectiveBound d L + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (L + descentLevelIncrement d)

def ExtensionReductionStatement : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra
  k F]
  (d n L s : ℕ) (x₀ : F) (𝓛 : RationalPolynomialData (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s + 1 → 𝓛.Size2 (2 ^ 2 ^ L) → isRegularAtPoint 𝓛 c (lmulCharpolyCoeffs k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ symmetricTowerExcess x₀ →
  (2 ^ 2 ^ recursiveHeightThreshold d n L : ℕ) * (parameterHeight c + logDegreeDiscScale (2 ^ recursiveHeightThreshold d n L) k) ≤
    ht x₀ →
  ∃ (subSystem2 : RationalPolynomialData (Fin d) 0) (c' : subSystem2.γ → k), subSystem2.s = s ∧ subSystem2.Size2 (2 ^ 2 ^ (L + descentLevelIncrement d)) ∧
    isRegularAtPoint subSystem2 c' (lmulCharpolyCoeffs k d x₀) ∧ parameterHeight c' ≤ ((descentProjectiveBound d L + 1) ^ (d + 1) : ℕ) *
      parameterHeight c

def TangentSystemDescentContradiction : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
  [Algebra k F]
  (d n s L : ℕ) (x₀ : F) (𝓛 : RationalPolynomialData (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s → 𝓛.Size2 (2 ^ 2 ^ L) → isRegularAtPoint 𝓛 c (lmulCharpolyCoeffs k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ symmetricTowerExcess x₀ →
  (recursiveHeightFactor d n s L : ℝ) * (parameterHeight c + logDegreeDiscScale (recursiveScaleExponent d n s L) k) ≤ ht x₀ → False

def ExcessOfHeightInequalityFailure : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x₀ : F) (Y : ℝ), 0 ≤
  Y →
  (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) + Y < ht x₀ →
  ht x₀ / (n + 2) ≤ symmetricTowerExcess x₀ ∧ Y < ht x₀

def RecursiveRelativeHeightInequality : Prop := ∀ r n : ℕ,
  RelativeHeightInequality r n (2 * recursiveHeightFactor r n r (r + n + 2)) (recursiveScaleExponent r n r (r + n + 2))

def RecursiveHeightFactorBound : Prop := ∀ d n s L : ℕ,
  recursiveHeightFactor d n s L ≤ 2 ^ 2 ^ (recursiveHeightThreshold d n (L + (s + 1) * descentLevelIncrement d) + s + 2)

def RecursiveScaleExponentBound : Prop := ∀ d n s L : ℕ, recursiveScaleExponent d n s L ≤ 2 ^ recursiveHeightThreshold d n (L + s *
  descentLevelIncrement d)

def DescentExponentFactorialBound : Prop := ∀ d n : ℕ, 1 ≤ d →
  recursiveHeightThreshold d n (d + n + 2 + (d + 1) * descentLevelIncrement d) + d + 3 ≤ (d + 3).factorial ^ 160 * (n
    + 2) ^ 2

def ProjectiveDominationFromGrowth : Prop := GrowthIterationProperties → ProjectiveBoundDominatesInput
def ProjectiveMonotonicityFromGrowth : Prop := GrowthIterationProperties → ProjectiveBoundMonotone
def DescentLevelBoundFromGrowth : Prop := GrowthIterationProperties → DescentLevelGrowthBound
def HeightIterationEstimate : Prop := heightScaleProperties → RegularStateReduction → HeightComparison → ProjectiveBoundDominatesInput → DescentLevelGrowthBound →
  TangentSystemSizeMonotone → ExtensionReductionStatement
def DescentContradictionFromIteration : Prop := heightScaleProperties → ProjectiveBoundDominatesInput → ExtensionReductionStatement → (∀ d, zeroDimHeightBound d (importedProjectiveLevelBound d 3)) →
  charpolyCoeffHeightComparison → TangentSystemDescentContradiction
def RelativeInequalityFromDescent : Prop := heightScaleProperties → TrivialSystemExists → TangentSystemSizeMonotone → ExcessOfHeightInequalityFailure →
  TangentSystemDescentContradiction →
  RecursiveRelativeHeightInequality
def HeightFactorBoundFromGrowth : Prop := ProjectiveBoundMonotone → DescentLevelGrowthBound → RecursiveHeightFactorBound
def ExplicitInequalityFromRecursive : Prop := heightScaleProperties → RecursiveRelativeHeightInequality → RecursiveHeightFactorBound → RecursiveScaleExponentBound →
  DescentExponentFactorialBound →
  ExplicitRelativeHeightInequality2

end ArithmeticCore.FixedDegree2

end
