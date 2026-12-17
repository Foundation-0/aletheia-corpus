/- Reading edition
Defines uniform comparison statements for simplex volumes, period counts, general
position, block dimensions and paired lattice expressions, together with implications
linking these estimates.
-/

import P.Arithmetic.U.UniformComparisonScaleParameters
import P.CoordinateModels.H.HeightsStatementAssembly

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.UniformDimensionBounds
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

abbrev coordIndexCard {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) : ℕ := Fintype.card (WittPolynomials.CoordIndex dep)

def uniformSystemBound {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) (Q : AffineWeightedSystem dep → ℝ → Prop) : Prop :=
  ∀ S : AffineWeightedSystem dep, S.P.ε ≤ ε₀ → Q S C

def simplexVolumeGrowthBounds : Prop := ∀ (B : Type) [Fintype B], ∀ N s : ℝ, 0 < N → 0 ≤ s → s ≤ N →
    volume.real (simplex B (N + s)) ≤ (1 + hPairRel (Fintype.card B) * (s / N)) * volume.real (simplex B N) ∧
    ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
      volume.real (weightedSimplex τ (c + s) (N + s)) ≤ volume.real (weightedSimplex τ c N) + hPairRel (Fintype.card B) * (s / N) * volume.real (simplex B N)

def generalPositionExistence : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  uniformSystemBound dep (baseErrorConstant (coordIndexCard dep)) 1 fun S C => ∃ t, S.GoodDegreeBlock t C

def periodPointCountBounds : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : AffineWeightedSystem dep),
  S.degreeScale * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N) ≤
    (weightedSimplexLatticePoints (fun β : WittPolynomials.CoordIndex dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
  ((weightedSimplexLatticePoints (fun β : WittPolynomials.CoordIndex dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
    S.degreeScale * ((1 + growthBound5 (coordIndexCard dep) * S.P.ε) * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N))

def innerPeriodPointCountBound : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : AffineWeightedSystem dep), ∃ V' : ℝ,
  S.degreeScale * V' ≤ (weightedSimplexLatticePoints (fun β : WittPolynomials.CoordIndex dep => (S.p : ℝ) ^ β.1.2) 0 0
    (S.P.N - 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
  V' ≤ volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N) ∧
  (1 - growthTimesEightB (coordIndexCard dep) * S.P.ε) * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N) ≤ V'

def weightedRegionGrowthBound : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : AffineWeightedSystem dep)
  (τ : WittPolynomials.CoordIndex dep → ℝ) (c : ℝ), WeightedRegionComparison.IsAdmissibleWeight τ →
  WeightedRegionComparison.weightedVolume S τ (c + 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ)
      (S.P.N + 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ) ≤
    WeightedRegionComparison.weightedVolume S τ c S.P.N + eightBTimesGrowth (coordIndexCard dep) * S.P.ε * S.X.relativeMass S.P

def weightedCountDimensionBound : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ) (S : AffineWeightedSystem dep) t,
  S.GoodDegreeBlock t C₀ → ∀ (τ : WittPolynomials.CoordIndex dep → ℝ) (c c' : ℝ), WeightedRegionComparison.IsAdmissibleWeight τ →
  c + Fintype.card (WittPolynomials.CoordIndex dep) ≤ c' + 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ →
  WeightedRegionComparison.weightedLatticeCount S τ c * relativeDimension (S.degreeBlockSubspace t) ≤ WeightedRegionComparison.weightedVolume S τ c' S.P.N + weightedGrowthError (coordIndexCard dep) C₀ * S.P.ε * S.X.relativeMass S.P

def totalDimensionEstimate : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  uniformSystemBound dep (offsetError (coordIndexCard dep) C₀) 1 fun S C => ∀ t, S.GoodDegreeBlock t C₀ →
    |Fintype.card (LayeredIndex S.p dep S.P.N) * relativeDimension (S.degreeBlockSubspace t) - S.X.relativeMass S.P| ≤ C * S.P.ε * S.X.relativeMass S.P

def liftedSpanCodimensionBound : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  uniformSystemBound dep (growthError (coordIndexCard dep) C₀) 1 fun S C => ∀ t, S.GoodDegreeBlock t C₀ →
    relativeDimension (⊤ : S.m.N.Sub Unit) - relativeDimension (((S.degreeBlockSubspace t).pow _).mapEndMatrix S.monomialActionMatrix ⊔ S.m.lift (S.X.exceptionalCell S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.relativeMass S.P

def blockDimensionBound {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ C ε₀ : ℝ) : Prop :=
  uniformSystemBound dep C ε₀ fun S C => ∀ t, S.GoodDegreeBlock t C₀ → ∀ Z, S.X.exceptionalCell S.P ≤ Z → Z ≤ S.X.M S.P →
    |relativeDimension (S.blockRelationSpace t Z) - (relativeDimension Z - relativeDimension (S.X.exceptionalCell S.P))| ≤ C * S.P.ε * S.X.relativeMass S.P

def uniformBlockDimensionEstimate : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  blockDimensionBound dep C₀ (combinedError (coordIndexCard dep) C₀) 1

def growthPairDistanceBound : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  uniformSystemBound dep (expandedGrowthError (coordIndexCard dep) C₀) 1 fun S C => ∀ t, S.GoodDegreeBlock t C₀ → ∀ z T θ, (coordinatesOverSlots dep T).Nonempty →
    ValuedLattice.dist2 (S.blockRelationSpace t (S.translatedThresholdSub z T θ)) (S.partner t (S.translatedWeightAnnihilator z T θ)) ≤ C * S.P.ε * S.X.relativeMass S.P

def offsetPairDistanceBound : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  uniformSystemBound dep (expandedOffsetError (coordIndexCard dep) C₀) 1 fun S C => ∀ t, S.GoodDegreeBlock t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : WittPolynomials.CoordIndex dep, 1 / 2 ≤ ω β.1.1) →
    ValuedLattice.dist2 (S.blockRelationSpace t (S.weightedThresholdSub ω γ)) (S.partner t (S.lowerWeightAnnihilator ω γ)) ≤ C * S.P.ε * S.X.relativeMass S.P

def relativeDimensionBound {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) : Prop :=
  uniformSystemBound dep C ε₀ fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : LatticeExpression α),
    (x.everyAtom fun a => S.Pair (Z a) (b a)) → (y.everyAtom fun a => S.Pair (Z a) (b a)) →
    |ValuedLattice.rel (x.eval Z) (y.eval Z) - S.X.relativeMass S.P * (dimensionGain (x.eval b) (y.eval b) /
      Module.finrank (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N))| ≤ C * (atomCount x + atomCount y) * S.P.ε * S.X.relativeMass S.P

def uniformRelativeDimensionEstimate : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ), relativeDimensionBound dep (errorConstant (coordIndexCard dep)) 1

def orthogonalParameterExistence : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (n : ℕ) (ε : ℝ), 0 < ε →
  100 * (Fintype.card B + 1) * ε ≤ 1 → 1 ≤ n → (∀ β, j β + 1 ≤ n) →
  0 < comparisonHeight (Fintype.card B) n ε ∧ 0 < volumeLowerBound (Fintype.card B) n ε ∧
  ∀ σ, scaleThreshold (Fintype.card B) n ε ≤ σ → ∃ P : StripData, P.A = comparisonHeight (Fintype.card B) n ε * σ ∧
    P.N = ε / comparisonHeight (Fintype.card B) n ε * σ ∧ P.R = comparisonRadius (Fintype.card B) n ε * σ ∧ P.ε = ε ∧
    P.withinBounds j (σ ^ 2) ∧ volumeLowerBound (Fintype.card B) n ε ≤ P.r * volume.real (simplex B P.N)

def simplexGrowthStatement : Prop := simplexVolumeGrowthBounds
def generalPositionStatement : Prop := generalPositionExistence
def periodCountFromSimplexGrowth : Prop := simplexVolumeGrowthBounds → periodPointCountBounds
def innerCountFromSimplexGrowth : Prop := simplexVolumeGrowthBounds → innerPeriodPointCountBound
def regionGrowthFromSimplexGrowth : Prop := simplexVolumeGrowthBounds → weightedRegionGrowthBound
def weightedCountFromRegionGrowth : Prop := weightedRegionGrowthBound → weightedCountDimensionBound
def totalDimensionFromPeriodCount : Prop := periodPointCountBounds → totalDimensionEstimate
def codimensionFromInnerCount : Prop := innerPeriodPointCountBound → liftedSpanCodimensionBound
def blockDimensionFromTotalAndCodim : Prop := totalDimensionEstimate → liftedSpanCodimensionBound → uniformBlockDimensionEstimate
def growthPairFromRegionEstimates : Prop := uniformBlockDimensionEstimate → weightedRegionGrowthBound → weightedCountDimensionBound → growthPairDistanceBound
def offsetPairFromDimensionEstimates : Prop := uniformBlockDimensionEstimate → totalDimensionEstimate → weightedCountDimensionBound → offsetPairDistanceBound
def relativeDimensionFromPairEstimates : Prop := generalPositionExistence → growthPairDistanceBound → offsetPairDistanceBound → uniformBlockDimensionEstimate → totalDimensionEstimate → uniformRelativeDimensionEstimate

end ArithmeticCore.E.UniformDimensionBounds
