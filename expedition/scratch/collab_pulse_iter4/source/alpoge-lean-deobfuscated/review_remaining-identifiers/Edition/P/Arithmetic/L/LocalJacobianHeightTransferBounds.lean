/- Reading edition
Defines quantitative conditions for selecting logarithmic Jacobians, transferring
valuation estimates to local height bounds, and absorbing the resulting costs into
explicit tower bounds.
-/

import P.Arithmetic.E.ExplicitAtlasAndGlobalHeightInequalities
import P.Arithmetic.E.ExplicitGrowthAndCutoffReductions

noncomputable section
namespace ArithmeticCore.ExplicitTowerBounds
open StatementData AlgebraicGeometry NumberField Module ArithmeticCore.V ArithmeticCore.V.Vojta
    ArithmeticCore.V.SchemeSetting2 ArithmeticCore.V.AtlasAssembly ArithmeticCore.Complete2
open ArithmeticCore.Complete2.IdealSheafHeightBounds ArithmeticCore.EffectiveTranscendence Variety2 Real

def importedProjectiveLevelBound (g : ℕ) : ℕ := 10 ^ 10 * (g + 2) ^ 2
def projectiveSizeBound (g : ℕ) : ℕ := size (importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2)
def adjustedLevel (g n : ℕ) : ℕ := projectiveSizeBound g + (Nat.log 2 (n + 1) + 1)
def expProjectiveSizeBound (g : ℕ) : ℕ := 2 ^ (projectiveSizeBound g + 1)
def initialTransferCost (g : ℕ) : ℕ+ := transferCost 1 (size (g + 1 + endpointCutWeight (g + 1) 5))
def combinedTransferCost (g : ℕ) : ℕ+ := transferCost (initialTransferCost g) (size (expProjectiveSizeBound g +
    endpointCutWeight (expProjectiveSizeBound g) 4)) *
  (initialTransferCost g ^ (g + 1) * transferCost (initialTransferCost g) (size (expProjectiveSizeBound g +
      endpointCutWeight (expProjectiveSizeBound g) 5))) *
    transferCost (initialTransferCost g) (size (g + 1 + endpointCutWeight (g + 1) 5))
def finalTowerBound (g n : ℕ) : ℕ := expTower 3 (10 ^ 15 * (powerDegreeBound (FourPointHypotheses.baseGrowth 0)^[9] g
    (adjustedLevel g n) + 1) ^ 5)

def HasValuationJacobianWitnesses {K : Type} [Field K] [CharZero K] {n s r : ℕ} (D : Fin n → Derivation ℚ K K) (Φ : Set K)
    (t : Fin s → K) (φ κ : K) (c : ℚ≥0) (h j : Fin r → K) : Prop :=
  (∃ l, j l ≠ 0) ∧ ∀ l, j l ≠ 0 → ∀ O : ValuationSubring K, ContainsCoords O t → ∃ (u : Fin n → K) (i : Fin r),
    let b := (κ / (φ * j l)) ^ c.den * h i ^ c.num * logJacobianDet D u ^ c.den
    (∀ a, u a ∈ Φ) ∧ logJacobianDet D u ∈ Φ ∧ b ∈ Φ ∧ 1 ≤ O.valuation b

def BoundedJacobianWitnessExistence : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety2 k) (q s : ℕ) (𝒜 : V.Atlas2 q s)
  (shiftDerivation : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K : V.Divisor2) (φ κ : V.K) (i : Fin (q + 1))
  (Y W : V.X.IdealSheafData) (c : ℚ≥0) (h j : Fin g → V.K), 𝒜.Size2 g → (∃ x, x ∈ (𝒜.U i).1) →
  (∀ a b, shiftDerivation b (𝒜.τ a) = if a = b then 1 else 0) → K.IsDivisorOf2 (φ • wedge2 𝒜.τ) → AlgOfSize2 g 𝒜.τ φ →
  𝒜.IsEquation2 g K i κ → IsLogCanonicalWithIdeal Y c W → c.num + c.den ≤ g → GeneratesIdealOn Y (𝒜.U i) h →
  GeneratesIdealOn W (𝒜.U i) j → (∀ l, AlgOfSize2 g 𝒜.τ (h l) ∧ AlgOfSize2 g 𝒜.τ (j l)) →
    HasValuationJacobianWitnesses shiftDerivation {f | AlgOfSize2 (size (importedProjectiveLevelBound g)) 𝒜.τ f} (𝒜.t i) φ κ c h j

def LocalHeightTransferOfWitnesses : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L s r : ℕ) (Φ : Set 𝒢.K)
  (t : Fin s → 𝒢.K) (φ κ : 𝒢.K) (c : ℚ≥0) (h j : Fin r → 𝒢.K) (w : IndexSet F) (N : ℕ+), 𝒢.Admissible4 a 2 L 0 → Φ.Finite →
  s + Φ.ncard ≤ a → (∀ u ∈ Φ, 𝒢.weightedSimplex 2 L u) → (∀ i, t i ∈ Φ) → φ ∈ Φ → κ ∈ Φ → (∀ i, h i ∈ Φ ∧ j i ∈ Φ) →
  HasValuationJacobianWitnesses 𝒢.D Φ t φ κ c h j → (∀ i, w.norm (𝒢.z.val (t i)) ≤ w.bound N) →
    𝒢.HasLocalLogJacobianWitness Φ (transferCost N (size (L + endpointCutWeight a 4))) w (-log (w.norm (𝒢.z.val κ / 𝒢.z.val φ)) +
      (-(c : ℝ) * log (⨆ i, w.norm (𝒢.z.val (h i))) + log (⨆ i, w.norm (𝒢.z.val (j i))) - w.logNorm2))

def AtlasHeightEstimateTransfer : Prop := ∀ e err, GermLogJacobianPlaceSumBound e err →
  ExplicitTowerBounds.ParameterizedAtlasPlaceBound (fun g n d => e g (adjustedLevel g n) d +
      size (expProjectiveSizeBound g + endpointCutWeight (expProjectiveSizeBound g) 3))
    fun g n d L => err g (adjustedLevel g n) d L + d * (1 + 2 * log (combinedTransferCost g : ℕ))

def TowerBoundsForTransferCosts : Prop := ∀ g n d, let c := size (expProjectiveSizeBound g +
    endpointCutWeight (expProjectiveSizeBound g) 3) + 2 * Nat.log 2 (combinedTransferCost g) + 4
  finalTowerBound g n + c ≤ atlasTowerBound g n ∧ tangentMinorTowerBound (g + d) (adjustedLevel g n) + (d +
      1) * c ≤ atlasTowerBound (g + d) n ∧
    atlasTowerBound (g + d) g ≤ uniformTowerBound (g + d)

def FrameMatrixEstimate : Prop := IdealLogJacobianValuationBound → ProofSteps.TranscendenceBasisAlgSize → IteratedShiftChainCondition →
  (∀ g, BoundedFrameJacobianCriterion (g + 1) (card_weightLevel_sqrt_growth (g + 1))^[99 ^ 2 * (2 * (g + 1) + 1)]) →
      BoundedJacobianWitnessExistence
def HeightComparisonInput : Prop := ProductFormulaProperties → GermBasicProperties →
    AtlasAssembly.ValuationToNormLowerBound → LocalHeightTransferOfWitnesses
def ValuationMatrixEstimate : Prop := ProductFormulaProperties → DualBasisAndAlgebraicRelations → GermBasicProperties →
    VarietyPointLocalRealization → AtlasValuationProperties → SizedMembershipOfGenerators →
  EffectiveTranscendence.BoundedAlgebraicElementCount → ValuationCoverPlaceTransfer →
      AtlasAssembly.LogJacobianWitnessTransfer → AtlasAssembly.ParameterHeightFromSections →
      BoundedJacobianWitnessExistence → LocalHeightTransferOfWitnesses →
  AtlasHeightEstimateTransfer
def TowerParameterBounds : Prop := FourPointHypotheses.GrowthIterationProperties → TowerBoundsForTransferCosts
def InequalityConsequences : Prop := TowerBoundsForTransferCosts →
  ((ExplicitTowerBounds.ParameterizedAtlasPlaceBound (fun g n d => tangentMinorTowerBound (g + d)
      (adjustedLevel g n) + size (expProjectiveSizeBound g + endpointCutWeight (expProjectiveSizeBound g) 3))
      fun g n d L => L + tangentMinorTowerBound (g + d) (adjustedLevel g n) + d * (1 + 2 * log (combinedTransferCost g : ℕ))) →
    ExplicitTowerBounds.ExplicitAtlasPlaceBound ∧ SharpIdealAtlasInequality uniformTowerBound) ∧
  ((ExplicitTowerBounds.ParameterizedAtlasPlaceBound (fun g n _ => finalTowerBound g n +
      size (expProjectiveSizeBound g + endpointCutWeight (expProjectiveSizeBound g) 3)) fun g n d L =>
      finalTowerBound g n * (d * (1 + log d) ^ finalTowerBound g n + L) + d + d * (1 + 2 * log (combinedTransferCost g : ℕ))) →
    DegreeUniformAtlasHeightBound)
def FinalReduction : Prop := ProductFormulaProperties → Complete2.FiniteAtlasExistence → BigDivisorIsBigBy →
    DualBasisAndAlgebraicRelations → KaehlerRankEqDim →
  DetPairingExists → AdjoinBoundedValues → Complete2.LocalWeilEquationBound → GenericProperClosedFacts → IdealSupportAndGenerators →
  IdealSheafHeightBounds.LocalWeilEquationBound → ∀ G₀, AtlasCoordinateBound G₀ → DegreeUniformAtlasHeightBound → GlobalHeightInequality3
def LevelGrowthBound : Prop := FourPointHypotheses.GrowthIterationProperties → ∀ g j, auxiliaryBound5 g j ≤ atlasPlaceTowerBound g j

end ArithmeticCore.ExplicitTowerBounds
