/- Reading edition
Defines fourth-power valuation estimates and reductions linking their stability to
restrictions on rational residues with prescribed gaps in their 2-adic orders.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section
namespace ArithmeticCore.DiophantineExamples
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Equiv

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
def lam : F := logDeriv2 D (u 1 / u 3)
def normalizedLogDerivRatio : F := logDeriv2 D (u 0 / u 1) / lam D u
def normalizedHalfSymbol : F := halfSymbol D δ (u 0 / u 1) (u 1 / u 3) / lam D u
def quadraticCorrection2 (c : F) : F := normalizedLogDerivRatio D u + D (normalizedLogDerivRatio D u) / lam D u + c * normalizedLogDerivRatio D u ^ 2
def mixedQuadraticCorrection (c : F) : F := δ (normalizedLogDerivRatio D u) - δ (u 1 / u 3) / (u 1 / u 3) * D (normalizedLogDerivRatio D u) / lam D u + c * normalizedLogDerivRatio D u * 2 * normalizedHalfSymbol D δ u
def secondDerivativeTerm : F := deletedRowDerivativeMinor D u (fun i => D (D (u i))) 0
def orderWithinPairs : Fin 4 → F := u ∘ (if w (u 1) < w (u 0) then swap 0 1 else 1 : Perm (Fin 4)) ∘
  (if w (u 3) < w (u 2) then swap 2 3 else 1 : Perm (Fin 4))
def derivativeFourthPowerValue : Γ := w (u 0 * u 1 * u 3 * quadraticCorrection2 D u (if w (u 0) < w (u 1) then 1 / 7 else 1) ^ 4 / u 2 ^ 3)
def hTripleLeQuadruple : Γ := w (u 0 * u 1 * mixedQuadraticCorrection D δ u (if w (u 0) < w (u 1) then 1 / 7 else 0) ^ 4) / maxCoordValuation w u ^ 2
def orderedPairBound : Γ := if w (u 2) = w (u 3) then derivativeFourthPowerValue D w (orderWithinPairs w u) else derivativeFourthPowerValue D w (swapPairs3 (orderWithinPairs w u))
def orderedDeltaFourthPowerValue : Γ := hTripleLeQuadruple D w δ (orderWithinPairs w u)
def maxSwappedBound : Γ := max (orderedDeltaFourthPowerValue D w δ u) (orderedDeltaFourthPowerValue D w δ (swapPairs3 u))
def LocalRadiusBounds (Θ : Γ) : Prop := w (u 3) = maxCoordValuation w u → Θ ≤ w (u 1 / u 3) ∧
  w ((u 0 + u 1) / u 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
  w (u 0 / u 1 * normalizedLogDerivRatio D u ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (u 1 / u 3) ^ 3) (Θ ^ 7) ∧
  w ((u 0 / u 1) ^ 2 * normalizedHalfSymbol D δ u ^ 14) ≤ max (w 2 ^ 7) (w (u 0 / u 1) ^ 2) ∧
  if w (u 0 + u 1) < w (u 1) then w (u 1 * scaledPairSumHalfSymbol D δ u / lam D u) ^ 2 = Θ * w (u 1 / u 3) else w (u 1 / u 3) = Θ
def One (L Θ : Γ) : Prop := w (lam D (orderWithinPairs w u)) = L ∧ w (u 0 + u 1) < maxCoordValuation w u ∧
  LocalRadiusBounds D w δ (orderWithinPairs w u) Θ ∧ LocalRadiusBounds D w δ (swapPairs3 (orderWithinPairs w u)) Θ
def fourthPowerBaseSet : Set F := base_proof u ∪ {g | (∃ i j, g = logDeriv2 D (u i / u j)) ∨ g = secondDerivativeTerm D u ^ 4 ∨ g = (∏ i, u i) ^ 3}
def fourthPowerComparisonSet : Set F := boundedLaurentProducts 100 (comparisonList D δ u ++ (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ =>
  normalizedHalfSymbol D δ (u ∘ σ) :: scaledPairSumHalfSymbol D δ (u ∘ σ) :: [0, 1, 1 / 7, 1 / 8].flatMap fun c => [quadraticCorrection2 D (u ∘ σ) c, mixedQuadraticCorrection D δ (u ∘ σ) c])
variable (K) in
def HasDyadicResidueGap (r : ℤ) (v : Valuation F Γ) : Prop := IsGeometricValuation K v ∧ (∃ t, secondaryOrder (v t) ≠ 0) ∧
  ∃ (n : Fin 4 → ℚ) (σ : Perm (Fin 4)), (∀ i, n i ≠ 0 ∧ v (u i - n i) < 1) ∧
    r + padicValRat 2 (n (σ 3)) ≤ padicValRat 2 (n (σ 0)) ∧ r + padicValRat 2 (n (σ 3)) ≤ padicValRat 2 (n (σ 1))
variable {D} (S : DirectionalValuationSystem 2 K F D)
def UniformValuationHypotheses (L Θ : Γ) : Prop := L ≠ 0 ∧ secondaryOrder L = 0 ∧ Θ ≠ 0 ∧ secondaryOrder Θ = 0 ∧ Θ ≤ S.projectedUnitValuation 2 ∧ One D S.projectedUnitValuation S.δ0 u L Θ ∧
  ∀ d, One D (S.w d) (S.δ d) u L Θ
def UniformFourthPowerBound (Θ : Γ) : Prop := orderedPairBound D S.projectedUnitValuation u ≤ S.projectedUnitValuation 8 ^ 4 * Θ ^ 2 ∧ ∀ d, orderedPairBound D (S.w d) u ≤ S.projectedUnitValuation 8 ^ 4 * Θ ^ 2
def DeltaMaximumBounds (Θ : Γ) : Prop := S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≤ maxSwappedBound D S.projectedUnitValuation S.δ0 u ∧ ∀ d, maxSwappedBound D (S.w d) (S.δ d) u ≤ maxSwappedBound D S.projectedUnitValuation S.δ0 u
end

def SquareStepGraph.mono {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T T' : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T) (h : ∀ δ q, T' δ q ⊆ T δ q) : SquareStepGraph D B T' :=
  { C with
    kinds := fun x d => (C.kinds x d).imp_right (Or.imp_right fun ⟨v, a, b, c, e, f⟩ =>
      ⟨v, a, b, c, e, fun g hg => f g (h _ _ hg)⟩)
    edge := fun e e' he => have ⟨a, b, l, c, f⟩ := C.edge e e' he
      ⟨a, b, l, c, fun g hg => f g (h _ _ hg)⟩
    marks := fun v hMark hb => have ⟨x, d, a, b⟩ := C.marks v hMark hb
      ⟨x, d, fun g hg => a g (h _ _ hg), b⟩ }

def OrderSumRestrictionOfUnitGap : Prop := ForallNondegenerateSolutions fun {K _} _ _ _ D u => RegularDerivationWithConstantKernel D → DyadicComplexExistence D → AtNormalizedPlaces K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, HasDyadicResidueGap K u 1 v → ∀ v', IsGeometricValuation K v' → (∃ t, secondaryOrder (v' t) = 1) → ∑ i, normalizedCoordOrder v' u i ∣ 8 ∨ ∀ i, normalizedCoordOrder v' u i = 0
def NoDyadicResidueGapSeven : Prop := ForallNondegenerateSolutions fun {K _} _ _ _ D u => DyadicComplexExistence D → AtNormalizedPlaces K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, ¬ HasDyadicResidueGap K u 7 v

def ForallUniformValuationSteps (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    DirectionalValuationSystem 2 K F D → Γ → Prop) : Prop :=
  ForallNondegenerateSolutions fun {K F} _ _ _ D u => ∀ (S : DirectionalValuationSystem 2 K F D) L Θ, UniformValuationHypotheses u S L Θ → P u S Θ
def ForUniformValuationFamilies (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {V : Type}, (Fin 4 → F) →
    (V → DirectionalValuationSystem 2 K F D) → Γ → Prop) : Prop :=
  ForallNondegenerateSolutions fun {K _} _ _ _ D u => AtNormalizedPlaces K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, fourthPowerBaseSet D u ⊆ B →
    ∀ (C : SquareStepGraph D B fun δ _ => fourthPowerComparisonSet D δ u) L Θ, (∀ x, UniformValuationHypotheses u (C.S x) L Θ) → P u C.S Θ

def EmptyIndexAndAuxiliaryBounds : Prop := ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C => UniformRadiusAndActiveSet u C ∅ ∧ ∀ x d k,
  to_absolute_value_apply D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u k ≤ (C.S x).w d 2 ^ 49 * pairingGrowth D ((C.S x).w d) ((C.S x).δ d) u
def UniformParametersFromStrictGap : Prop := ForallStepGraphs fun {_ _} _ _ _ {_} u {_} C => ∀ x d, pairMaxRatio ((C.S x).w d) u ≤ (C.S x).w d 2 →
  ∃ L Θ, ∀ y, UniformValuationHypotheses u (C.S y) L Θ
def DerivativeFourthPowerStability : Prop := ForallUniformValuationSteps fun {_ _} _ _ _ {D} u S Θ =>
  (∀ d, size2 (max (orderedPairBound D (S.w d) u) (S.projectedUnitValuation 8 ^ 4 * Θ ^ 2)) = size2 (max (orderedPairBound D S.projectedUnitValuation u) (S.projectedUnitValuation 8 ^ 4 * Θ ^ 2))) ∧
  (S.projectedUnitValuation 8 ^ 4 * Θ ^ 2 < orderedPairBound D S.projectedUnitValuation u → (∀ d, orderedPairBound D (S.w d) u ≤ orderedPairBound D S.projectedUnitValuation u) → ∀ d, orderedPairBound D (S.w d) u = orderedPairBound D S.projectedUnitValuation u)
def TruncatedValuationStability : Prop := ForallUniformValuationSteps fun {_ _} _ _ _ {D} u S Θ => UniformFourthPowerBound u S Θ → (HasNonconstantReduction u S → S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≤ maxSwappedBound D S.projectedUnitValuation S.δ0 u) ∧
  ∃ Y, Y ≠ 0 ∧ secondaryOrder Y = 0 ∧ Y < max (maxSwappedBound D S.projectedUnitValuation S.δ0 u) (S.projectedUnitValuation 2 ^ 4 * Θ ^ 2) ∧ ∀ d, ∀ b ∈ [u, swapPairs3 u],
    size2 (max (orderedDeltaFourthPowerValue D (S.w d) (S.δ d) b) Y) = size2 (max (orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b) Y)
def MaximizerPersistsWithoutSymmetry : Prop := ForallUniformValuationSteps fun {_ _} _ _ _ {D} u S Θ => UniformFourthPowerBound u S Θ → DeltaMaximumBounds u S Θ → ¬ HasNonconstantReduction u S → ∀ b ∈ [u, swapPairs3 u],
  orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b = maxSwappedBound D S.projectedUnitValuation S.δ0 u → ∀ d, orderedDeltaFourthPowerValue D (S.w d) (S.δ d) b = maxSwappedBound D S.projectedUnitValuation S.δ0 u
def SymmetricMaximizerExit : Prop := ForallUniformValuationSteps fun {_ _} _ _ _ {D} u S Θ => UniformFourthPowerBound u S Θ → DeltaMaximumBounds u S Θ → HasNonconstantReduction u S →
  ∃ b ∈ [u, swapPairs3 u], ∃ d, S.w d (b 1) < S.w d (b 3) ∧ orderedDeltaFourthPowerValue D (S.w d) (S.δ d) b = maxSwappedBound D S.projectedUnitValuation S.δ0 u
def DirectionalFourthPowerOrderBounds : Prop := ForallUniformValuationSteps fun {K _} _ _ _ {D} u S _ => AtNormalizedPlaces K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d q,
  HasCompatibleBoundaryPlace S q (fourthPowerComparisonSet D (S.δ d) u) d → 0 ≤ secondaryOrder (orderedPairBound D (S.w d) u) ∧ ∀ b ∈ [orderWithinPairs (S.w d) u, swapPairs3 (orderWithinPairs (S.w d) u)],
    secondaryOrder (S.w d (b 1 / b 3)) = 0 ∧ 0 ≤ secondaryOrder (hTripleLeQuadruple D (S.w d) (S.δ d) b) ∧
    (8 ∣ secondaryOrder (S.w d (b 0 / b 1)) → 0 ≤ secondaryOrder (S.w d (b 0 / b 1 * normalizedLogDerivRatio D b ^ 8)) ∧
      0 ≤ secondaryOrder (S.w d (b 0 / b 1 * normalizedHalfSymbol D (S.δ d) b ^ 8))) ∧ (secondaryOrder (S.w d (b 0 / b 1)) ≠ 0 →
    (hTripleLeQuadruple D (S.w d) (S.δ d) b ≠ 0 → secondaryOrder (hTripleLeQuadruple D (S.w d) (S.δ d) b) = 0 → secondaryOrder (S.w d (b 0 / b 1)) = 8 ∧
      hTripleLeQuadruple D (S.w d) (S.δ d) b = S.w d (b 0 * b 1 * (normalizedLogDerivRatio D b * normalizedHalfSymbol D (S.δ d) b / 4) ^ 4 / b 3 ^ 2) ∧
      orderedPairBound D (S.w d) u = S.w d (b 0 * b 1 * (normalizedLogDerivRatio D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
    (orderedPairBound D (S.w d) u ≠ 0 → secondaryOrder (orderedPairBound D (S.w d) u) = 0 → secondaryOrder (S.w d (b 0 / b 1)) = 8 ∧
      orderedPairBound D (S.w d) u = S.w d (b 0 * b 1 * (normalizedLogDerivRatio D b ^ 2 / 8) ^ 4 / b 3 ^ 2)))
def FourthPowerBoundOrConstantRatio : Prop := ForUniformValuationFamilies fun {_ _} _ _ _ {D _} u S Θ => (∀ x, UniformFourthPowerBound u (S x) Θ) ∨
  (secondDerivativeTerm D u ≠ 0 ∧ D (secondDerivativeTerm D u ^ 4 / (∏ i, u i) ^ 3) = 0 ∧ ∀ x, (S x).projectedUnitValuation 2 ^ 7 < Θ)
def NoUniformEdgeOrOrderEightBound : Prop := ForUniformValuationFamilies fun u S Θ => ¬ ∀ x, UniformFourthPowerBound u (S x) Θ
def ApproximationDichotomy : Prop := ForallNondegenerateSolutions fun {K _} _ _ _ D u => RegularDerivationWithConstantKernel D → AtNormalizedPlaces K u (fun _ e => e = 0 ∨ 7 ≤ e) → secondDerivativeTerm D u ≠ 0 →
  D (secondDerivativeTerm D u ^ 4 / (∏ i, u i) ^ 3) = 0 → ∀ v, IsGeometricValuation K v → (∃ t, secondaryOrder (v t) = 1) →
    ∑ i, normalizedCoordOrder v u i ∣ 8 ∨ ∀ i, normalizedCoordOrder v u i = 0

def EmptyIndexAndBoundsReduction : Prop := UniformGraphDichotomy → ExistsNonconstantReductionWithActivePair → FullIndexGapExclusion → PairIndexGapExclusion → EmptyIndexExclusionSomeNoPairing → EmptyIndexExclusionAllHavePairing → EmptyIndexAndAuxiliaryBounds
def EstimatesImplyUniformParameters : Prop := LocalAndDirectionalHypotheses → EmptyIndexAndAuxiliaryBounds → UniformParametersFromStrictGap
def FourthPowerDichotomyReduction : Prop := DerivativeFourthPowerStability → DirectionalFourthPowerOrderBounds → FourthPowerBoundOrConstantRatio
def StabilityImpliesEdgeContradiction : Prop := TruncatedValuationStability → MaximizerPersistsWithoutSymmetry → SymmetricMaximizerExit → DirectionalFourthPowerOrderBounds → NoUniformEdgeOrOrderEightBound
def JointBoundsReduction : Prop := UniformParametersFromStrictGap → FourthPowerBoundOrConstantRatio → NoUniformEdgeOrOrderEightBound → ApproximationDichotomy → OrderSumRestrictionOfUnitGap ∧ NoDyadicResidueGapSeven

end ArithmeticCore.DiophantineExamples
