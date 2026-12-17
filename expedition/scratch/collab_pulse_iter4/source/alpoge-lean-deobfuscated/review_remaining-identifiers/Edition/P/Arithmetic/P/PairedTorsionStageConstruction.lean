/- Reading edition
Defines local tangent constraints, rectangle data, and pivoted matrix factorizations, then
uses them to construct stage representatives and classify finite and infinite places.
-/

import P.Arithmetic.W.WittStageCoefficientBoundReductions
import P.Arithmetic.W.WittSubstitutionFiltrationLemmas
import P.Arithmetic.S.SuccessiveMinimaAndLocalLatticeIndices

namespace ArithmeticCore.FixedDegree2

theorem assemble_chain_and_shift_estimates (chain : StageCriterionFromGenerators) (mono : WeightBoundRelaxation) (ev_constant_lift : IdentitySegmentEqualsShift)
    (change : SegmentBlockMatrixTransfer) (weight : WeightBoundOfSlotDegreeSum) (degree : UnitWeightSlotDegreeFormula)
    (hSegmentBound3 : RescalingFormulaBoundMono)
    (segment_coefficient_filtration_bound : SegmentCoefficientFiltrationBound) (hFiltration14 : FilteredSpanReindexMono) (top : TerminalStageBoundReduction) (auxiliary : LocalStageCoefficientBound)
    (sectionMassDefect : ChartTailBoundReduction) (auxiliary_structure_of_components : StageBetaBoundReduction) (inverse : StageInverseReduction)
    (chainBound : StageTailBoundReduction)
    (shift : ActiveKeyBoundReduction) (step : RowInterpolationReduction) (false_of_approximation_and_cells : GlobalStageEstimate) (stageBound3 : StageSequenceBound) :
    StageChainFiltrationAssembly := by
  intro span linear nondeg normal compactAux growthAux G hG
  have inv := inverse span
  exact stageBound3 chain span weight segment_coefficient_filtration_bound hFiltration14 degree
    (step span nondeg weight (top span normal mono weight hFiltration14)
      (auxiliary_structure_of_components span linear nondeg growthAux weight (auxiliary span compactAux hSegmentBound3 weight)
        (sectionMassDefect span linear change))
      (chainBound span linear change inv))
    (shift span linear ev_constant_lift weight inv) G (false_of_approximation_and_cells span degree G hG)

end ArithmeticCore.FixedDegree2

namespace ArithmeticCore.FixedDegree2
open NumberField Matrix

theorem assemble_auxiliary_estimates (hD : LocalLatticeDenominatorBound) (hF : integralityImpliesFiniteness)
    (hE : finitenessImpliesMinimaBasis) (hI : archimedeanSizePropertiesStatement) (hM : minimaMonotoneStatement)
    (hA : scalingImpliesMinimaHeightBound) (hP : minimaLogSumBoundStatement) : BasisReductionFromIntegralScaling := by
  intro hB F ι _ _ _ _ s V Φ S hV hΦ
  have hst : isAdmissibleLocalData V Φ S := ⟨hV, hΦ⟩
  obtain ⟨C, hC⟩ := hE (hF hD) F ι s V Φ S hst
  have hpos : ∀ k, 0 < archimedeanSize V (fun i => C i k) := fun k =>
    (hI F ι s V _).2 hV fun h => hC.1 (Matrix.det_eq_zero_of_column_eq_zero k fun i =>
      congrFun h i)
  refine ⟨C, fun k => Real.log (archimedeanSize V (fun i => C i k)), hC.1, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Real.log_le_log (hpos a) (hM F ι s V Φ C hC hab)
  · intro l k
    refine ⟨fun w => ?_, fun w => ?_⟩
    · have h := (hC.2 k).1 w l
      rw [← Matrix.mul_assoc]
      exact h
    · rw [Real.exp_log (hpos k)]
      exact (hI F ι s V (fun i => C i k)).1 w l
  · intro k
    rw [Real.log_le_iff_le_exp (hpos k)]
    exact hA hB F ι s V Φ S hst C hC k
  · intro j T o o' h₁ h₂
    exact hP F ι s V Φ S hst C hC j T o o' h₁ h₂

end ArithmeticCore.FixedDegree2

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial NumberField Module AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.Vojta HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2 ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.One (lead LeadingMinorPivotBounds)
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)
open StatementData (ht)
open Fintype (card)

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]

def logTangentMatrix {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) : Matrix ι (Fin s) F :=
  fun l a => V a l / x l

def rectanglePlaceMatrix (κ : RectangleRepresentation ι) (u : F) : Matrix ι ι F :=
  if κ.kind = 1 then (Matrix.updateCol (1 : Matrix ι ι F) κ.i₀ fun l => (κ.e l : F) / u)⁻¹
  else 1

def FinitePlaceTangentConditions (x : ι → F) (Φ : FinitePlace F → Matrix ι ι F) (S : Finset (FinitePlace F)) :
    Prop :=
  ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1) ∧
    ∀ v : ι → F, (∀ l, w ((Φ w).mulVec (fun l => v l / x l) l) ≤ 1) → HasPadicCorrection w x v

def AdaptedTangentBasisConditions {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) (Φ : FinitePlace F → Matrix ι ι F)
    (ν : Matrix ι (Fin s) F) (L : Fin s → ℝ) : Prop :=
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ ν = logTangentMatrix x V * C) ∧ Monotone L ∧
  (∀ l a, (∀ w : FinitePlace F, w ((Φ w * ν) l a) ≤ 1) ∧
    ∀ w : InfinitePlace F, w (ν l a) ≤ Real.exp (L a)) ∧
  (∀ a, L a ≤ ∑ l, ∑ b, ht (logTangentMatrix x V l b) + 2 * fieldConstant2 F) ∧
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ), (∀ w ∈ T, ∀ τ, w (lead (Φ w * ν) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead ν τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * fieldConstant2 F)

def RectangleScalingConditions (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (integerShift : InfinitePlace F → RectangleRepresentation ι)
    (κ₁ : FinitePlace F → RectangleRepresentation ι) (S : Finset (FinitePlace F)) : Prop :=
  (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
  (∀ w, (integerShift w).IsAdmissible12 W ∧ (integerShift w).real = true ∧ (integerShift w).kind = 2 ∧ w (u true) ≤ 1 ∧
    ∀ l, w (x l * u true ^ (-(integerShift w).e l)) ≤ 1 ∧ w (u true ^ ((integerShift w).e l + 1) / x l) ≤ 1) ∧
  (∀ w, (κ₁ w).IsAdmissible12 W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧
    w (u false) ≤ 1 ∧
    (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
      w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
    ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
  -(∑ w : InfinitePlace F, w.mult * (integerShift w).sideLength2 D W * Real.log (w (u true)) +
    ∑ w ∈ S, (κ₁ w).sideLength2 D W * Real.log (w (u false))) ≤
    (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) +
      finrank ℚ F * (10 * (K + 1) ^ 2 * J)
end Defs

def TangentCramerBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r g : ℕ)
  (𝓛 : RationalPolynomialData (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A, 𝓛.Size2 g → s + r ≤ g →
  IsTangentFrameAt 𝓛 c x V A → ∀ a l, QuotOfSize2 ((g + 1) ^ 3) (Sum.elim c x) (V a l)

def RectanglePlaceMatrixConditions : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (integerShift : InfinitePlace F → RectangleRepresentation ι)
  (κ₁ : FinitePlace F → RectangleRepresentation ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  RectangleScalingConditions K D W x J u integerShift κ₁ S → FinitePlaceTangentConditions x (fun w => rectanglePlaceMatrix (κ₁ w) (u false)) S

def AdaptedTangentBasisExistence : Prop := ∀ (F : Type) [Field F] [NumberField F] (k s r : ℕ)
  (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
  (Φ : FinitePlace F → Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) (S : Finset (FinitePlace F))
  (J : ℝ), 0 < k → (∀ l, x l ≠ 0) → (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  FinitePlaceTangentConditions x Φ S → ¬ hasSmallTangentRelation x V (J / k) →
  ∃ ν L, AdaptedTangentBasisConditions x V Φ ν L ∧ ∀ a, J / k < L a

def RectangleOrderEnumeration : Prop := ∀ s r K W : ℕ, 0 < s → s + r ≤ K → (K + 1) ^ K ≤ W →
  ∃ (φ : Type) (_ : Fintype φ) (κ : φ → RectangleRepresentation (Fin s ⊕ Fin r))
    (τ : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)),
    card φ ≤ (W + 2) ^ (4 * K) ∧ (∀ f, (κ f).IsAdmissible12 W) ∧
      ∀ κ' : RectangleRepresentation (Fin s ⊕ Fin r), κ'.IsAdmissible12 W → ∀ τ', ∃ f, κ f = κ' ∧ τ f = τ'

def FieldConstantScaleBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (K W g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), K ≤ W → W ≤ g →
  (importedProjectiveLevelBound 0 2 g : ℝ) * (parameterHeight c + fieldConstant2 F) ≤ J →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * fieldConstant2 F ≤ J

def StageRepresentativeConstruction (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (K k s r D W T θ y g : ℕ) (𝓛 : RationalPolynomialData (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A
  (J : ℝ) (u : Bool → F) (integerShift : InfinitePlace F → RectangleRepresentation (Fin s ⊕ Fin r))
  (κ₁ : FinitePlace F → RectangleRepresentation (Fin s ⊕ Fin r)) (S : Finset (FinitePlace F))
  (ν : Matrix (Fin s ⊕ Fin r) (Fin s) F) (L : Fin s → ℝ),
  0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W → (K + 1) ^ K ≤ W → r * T + 3 ≤ θ + y →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  𝓛.Size2 g → IsTangentFrameAt 𝓛 c x V A → G g * (parameterHeight c + fieldConstant2 F) ≤ J → ∑ l, ht (x l) ≤ K * J →
  ¬ hasSmallTangentRelation x V (J / k) → (∀ a l, QuotOfSize2 ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
  RectangleScalingConditions K D W x J u integerShift κ₁ S → AdaptedTangentBasisConditions x V (fun w => rectanglePlaceMatrix (κ₁ w) (u false)) ν L →
  (∀ a, J / k < L a) →
  ∃ (φ : Type) (_ : Fintype φ) (P : Wiring s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧
    P.CutParameters W T θ (G g) ∧ ∀ e : ℕ, ∃ (z : SystemData2 s r φ F) (a : InfinitePlace F → φ)
      (b : FinitePlace F → φ), z.x = x ∧ P.AdmissibleScale z D W T e (G g) ∧ P.HoldsOnWiringData z (· ≠ 0) ∧
      P.allEntriesSatisfy z (ht · ≤ G g * J) ∧ (∀ i, differenceChartEquations (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.variableAssignment z j (a w) i) ≤ 1) ∧
      (∀ j (w : FinitePlace F) i, w (P.variableAssignment z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) →
        finrank ℚ F * J ≤ negLogPlaceSum (z.β j) a b

def InjectiveFormEvaluation : Prop := AdelicBasisReduction → AdaptedTangentBasisExistence
def FieldConstantBoundFromGrowth : Prop := GrowthIterationProperties → FieldConstantScaleBound
def StageConstructionFromMinorBounds : Prop := GrowthIterationProperties → PolynomialBoundProperties → QuotientHeightBound (importedProjectiveLevelBound 0 1) → LeadingMinorPivotBounds →
  TriangularFactorization → RectangleOrderEnumeration → StageRepresentativeConstruction (importedProjectiveLevelBound 0 2)

end ArithmeticCore.FixedDegree2

end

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

def LargeCoordinateOfNoSmallTangent : Prop := GrowthIterationProperties → IntegralScalingEstimates → QuotientHeightBound (importedProjectiveLevelBound 0 1) →
  ∀ (F : Type) [Field F] [NumberField F] (k s r g : ℕ) (𝓛 : RationalPolynomialData (Fin s) r) (c : 𝓛.γ → F)
    (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → k ≤ g → s + r ≤ g → IsTangentFrameAt 𝓛 c x V A →
    (∀ a l, QuotOfSize2 ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
    (importedProjectiveLevelBound 0 2 g : ℝ) * (parameterHeight c + fieldConstant2 F) ≤ J → ¬ hasSmallTangentRelation x V (J / k) →
    ∃ l, J ≤ importedProjectiveLevelBound 0 2 g * ht (x l)

def CoordinatePowerLocalLogLowerBound : Prop := ∀ (F ι φ : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (integerShift : InfinitePlace F → RectangleRepresentation ι)
  (κ₁ : FinitePlace F → RectangleRepresentation ι) (S : Finset (FinitePlace F)) (sh : φ → RectangleRepresentation ι)
  (a : InfinitePlace F → φ) (b : FinitePlace F → φ) (l₁ : ι) (e t : ℕ), (∀ l, x l ≠ 0) →
  RectangleScalingConditions K D W x J u integerShift κ₁ S → (∀ w, sh (a w) = integerShift w) → (∀ w, sh (b w) = κ₁ w) →
  finrank ℚ F * t * ht (x l₁) ≤
    negLogPlaceSum (fun f => x l₁ ^ (if 0 ≤ (sh f).e l₁ then e + t else e)) a b

def FiniteScaleLogSumBound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (integerShift : InfinitePlace F → RectangleRepresentation ι)
  (κ₁ : FinitePlace F → RectangleRepresentation ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  RectangleScalingConditions K D W x J u integerShift κ₁ S →
  -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) ≤ 2 * finrank ℚ F * ∑ l, ht (x l)

def StageConstructionFromScaling : Prop := GrowthIterationProperties → PolynomialBoundProperties → IntegralScalingEstimates →
  QuotientHeightBound (importedProjectiveLevelBound 0 1) → LeadingMinorPivotBounds → TriangularFactorization → RectangleOrderEnumeration → StageRepresentativeConstruction (importedProjectiveLevelBound 0 2)

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.One (LeadingMinorPivotBounds)

theorem assemble_stage_construction (hq : TangentCramerBound) (hf : RectanglePlaceMatrixConditions)
    (hm : InjectiveFormEvaluation) (hc : RectangleOrderEnumeration) (hs : FieldConstantBoundFromGrowth) (hp : StageConstructionFromScaling) :
    StageChainConstructionAssembly := by
  intro hF hB hBD hQ hP hLK hM hD F _ _ K k s r D W T θ y g 𝓛 c x V A J hk hs0 hK hKCond hKExtra hKW
    hθ hT hTorus3 hL hHeightBound53 hIndexJ hx hPhiInput
  have hx0 := hHeightBound53.ne_zero
  have : Nonempty (Fin s ⊕ Fin r) := ⟨.inl ⟨0, hs0⟩⟩
  have hKLeW : K ≤ W := le_trans (Nat.lt_pow_self (by omega : 1 < K + 1)).le hKW
  obtain ⟨u, integerShift, κ₁, S, hk'⟩ := hLK F (Fin s ⊕ Fin r) K D W x J (by simpa using hK) (by omega)
    (by omega) hx0 (hs hF F K W g 𝓛.γ c J hKLeW hTorus3 hIndexJ) hx
  have hΦ := hf F _ K D W x J u integerShift κ₁ S hx0 hk'
  obtain ⟨ν, L, hν, hL'⟩ := hm hM F k s r x V _ S J hk hx0 hHeightBound53.dual hΦ hPhiInput
  exact hp hF hB hBD hQ hP hD hc F K k s r D W T θ y g 𝓛 c x V A J u integerShift κ₁ S ν L hk hs0 hK hKCond
    hKExtra hKW hθ hT hTorus3 hL hHeightBound53 hIndexJ hx hPhiInput (hq F s r g 𝓛 c x V A hL (by omega) hHeightBound53) hk' hν hL'

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.One (lead minor3)
open StatementData (ht)
open Fintype (card)

structure HeightSetup (F : Type) [Field F] [NumberField F] (s r : ℕ) where
  K : ℕ
  D : ℕ
  W : ℕ
  T : ℕ
  y : ℕ
  t : ℕ
  J : ℝ
  x : Fin s ⊕ Fin r → F
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) F
  L : Fin s → ℝ
  u : Bool → F
  integerShift : InfinitePlace F → RectangleRepresentation (Fin s ⊕ Fin r)
  κ₁ : FinitePlace F → RectangleRepresentation (Fin s ⊕ Fin r)

structure StageChoices (s r : ℕ) (φ : Type) where
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  l₁ : Fin s ⊕ Fin r
  shape : φ → RectangleRepresentation (Fin s ⊕ Fin r)
  order : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)
  cls : RectangleRepresentation (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ

namespace HeightSetup
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : HeightSetup F s r)

def scale_transfer_props : ℕ := ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊

def logScale5 : ℝ := Real.log d.scale_transfer_props

def size (j : ℕ) (k : Fin (s + r)) : ℕ :=
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then
    ⌈(max (d.L ⟨k, h.2⟩) 0 + ((s + r) ^ 2 : ℕ) * Real.log 2) / d.logScale5⌉₊
  else ⌈((s + r) ^ 2 : ℕ) * Real.log 2 / d.logScale5⌉₊

def sectionMassDefect (j : ℕ) : ℕ :=
  if s ≤ j then d.y else
    sectionMassDefect (j + 1) + (2 * sectionMassDefect (j + 1) + 1) * (j + 2) + 1 + 11 * (d.K + 1)
termination_by s - j

def first : ℕ := max 1 (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card

def firstColumnSize (j : ℕ) : ℕ := if h : 0 < s + r then d.size j ⟨0, h⟩ else 0

def previousColumnSize (j : ℕ) : ℕ := if h : j - 1 < s + r then d.size j ⟨j - 1, h⟩ else 0

def power2 (j : ℕ) : ℕ :=
  if j = d.first then
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + (d.sectionMassDefect j + 3) * d.firstColumnSize j -
      d.T * d.firstColumnSize j
  else
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + d.sectionMassDefect j * d.previousColumnSize j -
      d.sectionMassDefect (j - 1) * d.previousColumnSize j

end HeightSetup

namespace HeightSetup
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : HeightSetup F s r) {φ : Type}

def eventual_base_mem (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  fun l k => if h : (k : ℕ) < j ∧ (k : ℕ) < s then d.ν l ⟨k, h.2⟩ else if l = π k then 1 else 0

def inverseScale2 (b : Bool) : F := if b then ((d.scale_transfer_props : ℕ) : F)⁻¹ else 1

def scaledStageMatrix (ch : StageChoices s r φ) (κ : RectangleRepresentation (Fin s ⊕ Fin r)) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  rectanglePlaceMatrix κ (d.u κ.real) * d.eventual_base_mem (ch.π j) j *
    Matrix.diagonal fun k => d.inverseScale2 κ.real ^ d.size j k
end HeightSetup

section Factors
variable {F ι : Type} [Field F] {n : ℕ}

def PivotedFactorizationConditions (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (Y : Matrix ι (Fin n) F)
    (B : Matrix (Fin n) (Fin n) F) : Prop :=
  M = Y * B ∧ (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, QuotOfSize2 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, QuotOfSize2 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue F ℝ, (∀ i l, w (One.minor3 M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧
      ∀ τ' j, w (lead M τ' j) ≤ c * w (lead M τ j)

open Classical in
def reductionPair (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) :
    Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F :=
  if ∀ i, lead M τ i ≠ 0 then Classical.epsilon fun p => PivotedFactorizationConditions M τ p.1 p.2 else (M, 1)

def choosePivotOrder {s r : ℕ} (w : AbsoluteValue F ℝ) (M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F) :
    Fin (s + r) ≃ Fin s ⊕ Fin r :=
  @Classical.epsilon _ ⟨finSumFinEquiv.symm⟩ fun τ =>
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.minor3 M τ i l) ≤ w (lead M τ i.succ)
end Factors

namespace HeightSetup
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : HeightSetup F s r) {φ : Type}

def stageFactorization (ch : StageChoices s r φ) (f : φ) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F × Matrix (Fin (s + r)) (Fin (s + r)) F :=
  reductionPair (d.scaledStageMatrix ch (ch.shape f) j) (ch.order f (Fin.ofNat _ j))

def exists_routing (ch : StageChoices s r φ) : Wiring s r φ :=
  ⟨d.first, ch.π, d.size, d.sectionMassDefect, d.power2, ch.shape, ch.l₁⟩

def evaluationData3 (ch : StageChoices s r φ) (e : ℕ) : SystemData2 s r φ F where
  x := d.x
  ν := d.ν
  u := d.u
  v := d.inverseScale2
  u' f l := d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)
  t f l := d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0) /
    (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l))
  y j f q := match q.1 with
    | some l => if (ch.shape f).kind = 1 ∧ l = (ch.shape f).i₀ then 0
        else (d.stageFactorization ch f j).1 l q.2
    | none => if (ch.shape f).kind = 1 then (d.stageFactorization ch f j).1 (ch.shape f).i₀ q.2 else 0
  b j f q := (d.stageFactorization ch f j).2 q.1 q.2
  β o f := match o with
    | none => d.x ch.l₁ ^ (if 0 ≤ (ch.shape f).e ch.l₁ then e + d.t else e)
    | some j => (∏ l, d.x l) ^ d.D *
        (∏ i : Fin (s + r) with j.val ≤ i.val, (d.stageFactorization ch f j).2 i i) ^
          (d.T - 2 * d.sectionMassDefect j - 1) /
        (d.u (ch.shape f).real ^ (ch.shape f).sideLength2 d.D d.W *
          d.inverseScale2 (ch.shape f).real ^ d.power2 j)

def infinitePlaceClass (ch : StageChoices s r φ) (w : InfinitePlace F) : φ :=
  ch.cls (d.integerShift w) fun j => choosePivotOrder w.1 (d.scaledStageMatrix ch (d.integerShift w) j)

def finitePlaceClass (ch : StageChoices s r φ) (w : FinitePlace F) : φ :=
  ch.cls (d.κ₁ w) fun j => choosePivotOrder w.1 (d.scaledStageMatrix ch (d.κ₁ w) j)
end HeightSetup
end ArithmeticCore.FixedDegree2

end
