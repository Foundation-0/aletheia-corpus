/- Reading edition
States invariance, approximation, lattice-value and Liouville-type bounds for generated
sublattices in a prime frame, and defines a coordinate lift where each rule value equals a
common multiplier times a prime power times the coordinate.
-/

import P.NumberFields.C.ChainLayerIndexAndShearSetupPart2
import P.NumberFields.S.ScaledWittComparisonAndGradeExposurePart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 coordinateShear2 SeparatedByPoints)
open ArithmeticCore.E.InfiniteDepthScaling (hasNormalizedWeights)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

def reductionStabilizerLaws : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext A n) (dep : ι → ℕ),
  (∀ z (s t : SignedDigitExpansion dep → ℝ≥0) b, IsStabilizerInvariant (exponent_arith_bound K z s t b)) ∧
  ∀ {α : Type} (U : α → LocalSubmoduleFamily K dep) (x : LatticeExpression α), (∀ i, IsStabilizerInvariant (U i)) → IsStabilizerInvariant (K := K) (dep := dep) fun P E => x.eval fun i => U i P E
def weightedDegreeLowerBound : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ (N : ℕ) (s t : SignedDigitExpansion dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.WittRepresentable a.F (K.indexedBlockRow (IsPlaneNorm dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.invLogPow 50) 10 (K.Q ^ 10) →
  N * (K.affineHeight2 a.finiteBlockFiltration (G.wt dep s t) - 3 * K.invLogPow 9 * K.lam * K.J) ≤ A.D y
def existsStepWithValueLowerBound : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ (w : IsPlaneNorm dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.WittRepresentable a.F (K.indexedBlockRow (IsPlaneNorm dep)) w x (K.invLogPow 60) 100 1 →
  norm2 x.centerByFirstMoment ≤ K.Q * K.lam → A.localFiltrationValue a.q a.Λ x ≤ 2 * K.invLogPow 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.invLogPow 4 ∧ -(K.invLogPow 4 * K.J) ≤ A.constrainedValue a.q a.Λ (x.step l)
def frameEvaluationExistence : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Std → RectangleRepresentation K dep τ → Nonempty a.WeightedFiltrationData

def scaledStepReductionEstimate : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ (N c : ℕ) (z : ι → K.C → ℤ) (s t : SignedDigitExpansion dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b h : ℝ), 0 < N →
  hasNormalizedWeights s t → K.WittRepresentable a.F (shearedCoordinateRows K dep z) ((N : ℝ≥0) • G.wt dep s t) y (N * K.invLogPow 52) 90 c → |(l : ℝ) / N - b| ≤ h →
  a.HasLocalSubmoduleApproximation (y.step l) (exponent_arith_bound K z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam) (c + 2)
def reductionApproximationLatticeLaws : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ (T T' : A.M.Sub Unit) (U U' : LocalSubmoduleFamily K dep) (ϱ secondWeight : ℝ) (c c' : ℕ), a.HasLocalSubmoduleApproximation T U ϱ c →
  (ϱ ≤ secondWeight → c ≤ c' → a.HasLocalSubmoduleApproximation T U secondWeight c') ∧ (a.HasLocalSubmoduleApproximation T' U' secondWeight c' → c + c' ≤ K.Q ^ 9 →
    a.HasLocalSubmoduleApproximation (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + secondWeight + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
    a.HasLocalSubmoduleApproximation (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + secondWeight + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1))
def LocalApproximationLatticeLaws : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → LocalSubmoduleFamily K dep) (ϱ : ℝ) (c : ℕ) (x : LatticeExpression α),
    x.everyAtom (fun i => a.HasLocalSubmoduleApproximation (f i) (U i) ϱ c) → atomCount x * (c + 1) ≤ K.Q ^ 9 →
    a.HasLocalSubmoduleApproximation (x.eval f) (fun P E => x.eval fun i => U i P E) (atomCount x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (atomCount x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : LocalSubmoduleFamily K dep) (ϱ secondWeight : ℝ) (c c' : ℕ), a.HasLocalSubmoduleApproximation T U ϱ c → a.HasLocalSubmoduleApproximation T' U secondWeight c' → c + c' ≤ K.Q ^ 9 →
    ValuedLattice.dist2 T T' ≤ 2 * (ϱ + secondWeight + 1 / (K.Q : ℝ) ^ 60)
def frameEvaluationReductionEstimates : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ V : a.WeightedFiltrationData, (∀ (g : finiteRenamingGroup) z s t (l : ℤ), hasNormalizedWeights s t → IsAdapted (renameFamily2 g a.F) (map_mem2 (pairedCoordinateShear K dep z) a.F) K.π →
    a.HasLocalSubmoduleApproximation (A.actOnSub g ((V.x s t).step l)) (exponent_arith_bound K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    (s ≤ t → a.HasLocalSubmoduleApproximation (A.actOnSub g ((V.x s t).step l)) (exponent_arith_bound K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3)) ∧
  ∀ x, a.withinBounds x → a.HasLocalSubmoduleApproximation (V.val x) (V.agreeOn x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    a.HasLocalSubmoduleApproximation (V.val x) (exponent_arith_bound K x.y x.s x.t (x.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3
def RenamingControl : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ V : a.WeightedFiltrationData, ∀ x : LatticeExpression (G.StageDatum dep (ι → K.C → ℤ)), x.everyAtom a.withinBounds → atomCount x ≤ K.Q →
  A.Generated (x.eval V.val) ∧ -A.indexWeight (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    K.S.HasModApproxInvariantApprox a.F ((N : ℝ≥0) • Filtration2.indicator2 (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
def expressionValueGramUpperBound : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ V : a.WeightedFiltrationData, ∀ (ω : ι → ℝ≥0) (p : A.X a.q) (x : LatticeExpression (G.StageDatum dep (ι → K.C → ℤ))), (∀ l, ω l ≤ 1) →
  (A.bracket2 a.q).relativeVolume p = 0 → HasWeightedPointBounds K a.q a.Λ a.F ω p → x.everyAtom a.withinBounds → atomCount x ≤ K.Q →
  A.constrainedValue a.q p (x.eval V.val) ≤ K.J * pairing2 (Filtration2.indicator2 (x.eval V.val)).centerByFirstMoment (V.x 0 fun β => ω (G.SignedDigitExpansion.slot β)).centerByFirstMoment + K.invLogPow 3 * K.J
def RectangleThreshold : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ V : a.WeightedFiltrationData, ∀ t : SignedDigitExpansion dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.invLogPow 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0

section
variable {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : LocalGeodesicModel K dep τ} (V : a.WeightedFiltrationData)
def ExpressionRelationValueUpperBound : Prop := ∀ z (x : LatticeExpression (G.StageDatum dep (ι → K.C → ℤ))), a.IsAdmissibleExtension z → x.everyAtom a.withinBounds → atomCount x ≤ K.Q → a.latticeValue z (x.eval V.val) ≤ K.invLogPow 2 * K.J
def StageRelationValueLowerBound : Prop := ∀ z (x : G.StageDatum dep (ι → K.C → ℤ)), a.IsAdmissibleExtension z → a.withinBounds x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ HasBoundedPrimePowerFactorization K a.q a.SubmodulesInCoordinateSpan x.y) → -(K.invLogPow 2 * K.J) ≤ a.latticeValue z (V.val x)
def DepthOneRelativeHeightAwayFromBound : Prop := ∀ (z : ι → K.C → ℤ) (l : ι) (u : A.CoordPolynomial) (G : ℕ) (g b : ℝ) (s : SignedDigitExpansion dep → ℝ≥0), a.IsAdmissibleExtension z → dep l = 1 →
  K.val (z l) ≠ 0 → u ∣ K.val (z l) → logNorm2 (u ^ G) = G * logNorm2 u → g ≤ K.Q → G ≤ g * K.sig → g * K.sig ≤ G + 1 →
  (∀ β, s β = if ArithmeticCore.G.SignedDigitExpansion.slot β = l then 1 else 0) →
  A.B.relativeHeightAwayFrom a.q (u ^ G) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.invLogPow 2 * K.J
def PairedExpressionRelationBound : Prop := ∀ (z : ι → K.C → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : LatticeExpression (G.StageDatum dep (ι → K.C → ℤ))), a.IsAdmissibleExtension z → a.HasAlmostFixedWeightedPoint ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.everyAtom a.withinBounds → x'.everyAtom a.withinBounds → atomCount x + atomCount x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) →
  (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.SignedDigitExpansion.slot β), γ⟩ ≤ x'.eval V.val →
  A.B.joinDefectAwayFrom a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * ValuedLattice.rel (x.eval V.val) (x'.eval V.val) -
    a.latticeValue z (x.eval V.val) - a.latticeValue 0 (x'.eval V.val) + K.invLogPow 2 * K.J
def approximatesStageValues : Prop := ∀ (𝒲 : List (LatticeExpression (G.StageDatum dep (ι → K.C → ℤ)))) (M : A.CoordPolynomial), (∀ x ∈ 𝒲, x.everyAtom a.withinBounds) → (𝒲.map atomCount).sum ≤ K.Q → M ≠ 0 →
  logNorm2 M ≤ K.Q * K.J → ∀ M' : A.CoordPolynomial, M' ≠ 0 → logHouse M' ≤ K.J → ∃ P ∈ K.S.W, P.1 ≠ a.q ∧ IsUnit (P.2 M) ∧ IsUnit (P.2 M') ∧
    ∃ E : PrimePowerApproximation A n P (IsPlaneNorm dep × K.C), Uniform2 (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |ValuedLattice.val (x.eval V.val) -
      ValuedLattice.val (x.eval fun i => exponent_arith_bound K i.y i.s i.t (i.β * K.sig) P E)| ≤ atomCount x * (6 / (K.Q : ℝ) ^ 4)
end

def BoundedExpressionReduction : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ V : a.WeightedFiltrationData, ExpressionRelationValueUpperBound V
def stageValueLowerBound : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ V : a.WeightedFiltrationData, StageRelationValueLowerBound V
def UniformityBounds : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ V : a.WeightedFiltrationData, DepthOneRelativeHeightAwayFromBound V
def Liouville : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ V : a.WeightedFiltrationData, PairedExpressionRelationBound V
def FrobeniusPointReduction : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : LocalGeodesicModel K dep τ), K.Admissible6 → RectangleRepresentation K dep τ → ∀ V : a.WeightedFiltrationData, approximatesStageValues V

def ExpressionAtomBound : Prop := ∀ {A : LocalExpansionData} (T : RuleSystem) (K : ValueContext A T.n) (s : CoordinateModels.InfiniteDepthScaling) (m : ℕ),
  E.LiftedConstraints.satisfiesStageHypotheses T s m → K.Q = 100 * m ^ 3 → RectangleRepresentation K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧ Fintype.card T.ι ≤ K.Q ∧
    (∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) ∧
    ∃ vertexAtPlace : List T.V, vertexAtPlace.length ≤ K.Q ∧ (∀ r ∈ T.rules, r.z ∈ vertexAtPlace) ∧
      ∀ x ∈ E.LiftedConstraints.cmFieldPropertiesProof T s, x.everyAtom fun i => i.y.1 ∈ vertexAtPlace
structure CommonMultiplierCoordinateLift {A : LocalExpansionData} {T : RuleSystem} {K : ValueContext A T.n} (a : LocalGeodesicModel K T.dep T.τ) (vertexAtPlace : List T.V) (y : T.V → T.ι → A.CoordPolynomial)
    (e : T.V → T.ι → ℕ) (m₀ : A.CoordPolynomial) (c : T.V → T.ι → K.C → ℤ) : Prop where
  ne : m₀ ≠ 0 ∧ logHouse m₀ ≤ K.J
  le : ∀ v l, e v l ≤ a.SubmodulesInCoordinateSpan l
  adm : ∀ v, a.IsAdmissibleExtension (c v)
  zero : ∀ v l, y v l = 0 → c v l = 0
  small : ∀ v ∈ T.small, HasBoundedPrimePowerFactorization K a.q a.SubmodulesInCoordinateSpan (c v)
  val : ∀ v ∈ vertexAtPlace, ∀ l, K.val (c v l) = m₀ * ((a.q : ℕ) : A.CoordPolynomial) ^ (a.SubmodulesInCoordinateSpan l - e v l) * y v l
def EvaluationInput : Prop := ∀ {A : LocalExpansionData} (T : RuleSystem) {K : ValueContext A T.n} (a : LocalGeodesicModel K T.dep T.τ) (Q' : ℕ) (M : A.CoordPolynomial)
  (vertexAtPlace : List T.V) (y : T.V → T.ι → A.CoordPolynomial) (e : T.V → T.ι → ℕ), K.Std → K.Q ^ 13 ≤ Q' → vertexAtPlace.length ≤ K.Q →
  Fintype.card T.ι ≤ K.Q → AdmissibleRuleCoordinates T Q' K.J a.q M y e → ∃ m₀ c, CommonMultiplierCoordinateLift a vertexAtPlace y e m₀ c
def BoundedCoreSlope : Prop := ∀ {A : LocalExpansionData} (T : RuleSystem) {K : ValueContext A T.n} (a : LocalGeodesicModel K T.dep T.τ) (V : a.WeightedFiltrationData)
  (s : CoordinateModels.InfiniteDepthScaling) (m Q' : ℕ) (M m₀ : A.CoordPolynomial) (vertexAtPlace : List T.V) (y : T.V → T.ι → A.CoordPolynomial) (e : T.V → T.ι → ℕ)
  (c : T.V → T.ι → K.C → ℤ), K.Admissible6 → E.LiftedConstraints.satisfiesStageHypotheses T s m → hasAtMostOnePlacement T → K.Q = 100 * m ^ 3 → M ≠ 0 → divisorPowersControlledAt K a.q M →
  AdmissibleRuleCoordinates T Q' K.J a.q M y e → (∀ r ∈ T.rules, r.z ∈ vertexAtPlace ∧ a.HasAlmostFixedWeightedPoint r.ω) → CommonMultiplierCoordinateLift a vertexAtPlace y e m₀ c → ExpressionRelationValueUpperBound V → StageRelationValueLowerBound V →
  DepthOneRelativeHeightAwayFromBound V → PairedExpressionRelationBound V → ∃ L : E.LiftedConstraints.LatticeModel2 T s m (fun v l => logNorm2 (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : LatticeExpression (E.LiftedConstraints.FieldInequalityAt T), ValuedLattice.val (x.eval L.val) =
      ValuedLattice.val ((x.map (G.StageDatum.map fun v : E.LiftedConstraints.CoordinateFamily T => c v.1)).eval V.val)
def ScaledShearNondegeneracyAndTranslation : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext A n) (dep : ι → ℕ) (P : A.pairConsistencyIndicator)
  (E : PrimePowerApproximation A n P (IsPlaneNorm dep × K.C)) (u : ι → ResidueClosureWittVectors P.1), P ∈ K.S.W → Uniform2 (fun ω α => E α ω) → (∀ l, IsUnit (u l)) →
  ∃ w : IsPlaneNorm dep → IsPlaneNorm dep × K.C → ResidueClosureWittVectors P.1, IsFrame2 (Matrix.of w) ∧ ∀ (z : ι → K.C → ℤ) (y : ι → ResidueClosureWittVectors P.1) s t b,
    (∀ l, u l * y l = P.2 (K.val (z l))) → stageSubmodule2 (K.S.ξ P.1) E w K.sig ⟨y, s, t, b⟩ = exponent_arith_bound K z s t (b * K.sig) P E
def BoundedSlopeConclusion : Prop := ∀ {A : LocalExpansionData} (T : RuleSystem) (K : ValueContext A T.n) (s : CoordinateModels.InfiniteDepthScaling) (m Q' : ℕ), K.Std →
  E.LiftedConstraints.satisfiesStageHypotheses T s m → hasAtMostOnePlacement T → K.Q = 100 * m ^ 3 → K.Q ^ 13 ≤ Q' → PrimeApproximationForRuleSystem A.F T s m Q' K.J

end ArithmeticCore.NumberFields.SlopeEstimates
