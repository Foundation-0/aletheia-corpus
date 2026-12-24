/- Reading edition
Defines order lifts, weighted costs for selected flag rows, and conditions for removing
auxiliary monomial rows while retaining a controlled lift of the remaining row.
-/

import P.NumberFields.L.LiftCalculusForMonomialRowsPart2
import P.NumberFields.V.VectorJetReductionPropertiesPart2
import P.NumberFields.W.WeightedIntegralPresentations

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination Bounded2
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

def Bounded2.orderIndicator {σ : Type} {n : ℕ} (o : σ → ℕ) (q : σ × Fin n) : ℝ≥0 := if (q.2 : ℕ) + 1 = o q.1 then 1 else 0

namespace LiftParameters
variable {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n)
structure ParameterConditions : Prop where
  sizes2 : 100 ≤ L.U ∧ 0 < n ∧ 10 * n ≤ L.U
  lam : (L.U : ℝ) ^ 30 ≤ L.S.lam ∧ (L.S.lam : ℝ) ^ 2 / 3 ≤ L.S.κ ∧ L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2
  low : L.U ^ 15 * L.ρ ≤ L.S.depth5 ∧ (L.U : ℝ) ^ 16 * L.top ≤ L.S.Db ∧ L.S.translateWitt ≤ 1 ∧ 2 * L.U ^ 13 < L.S.pmin
  exponent_le_vanishing_bound : (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.depth5 : ℝ) ^ 3) ≤ L.J
  levelBounds3 : (L.U : ℝ) ^ 15 * L.S.levelBounds3 ≤ L.μ₁ ∧ 40 * L.S.depth5 * ((L.U : ℝ) ^ 14 * L.top) / L.S.η ≤ L.μ₁ ∧
    (L.U : ℝ) ^ 15 * L.J ^ 2 ≤ L.μ₁ ∧ (L.U : ℝ) ^ 2 * L.μ₁ < L.S.card
  piBound2 : 0 < L.π ∧ L.π ≤ 1 / 1000 ∧ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.logP2 - L.x) ≤ L.π ∧ 0 ≤ L.S.logP2 ∧ 1 ≤ L.N ∧
    ∀ p, 0 ≤ p → p ≤ 300 * L.π → L.U * L.N * L.S.entropyErrorBound p ≤ L.ε / 10
  size : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J ∧ degreeErrorConstant A.F ≤ L.J ∧ 1 ≤ L.H ∧ L.U ≤ L.x
  sharp_inequalities_and_all_degrees : JetReductionProperties A L.S.c₀ ∧ degreeLogConstant A.F ≤ L.H ∧ (L.U : ℝ) ^ 50 * L.top ≤ L.S.Db ∧ L.S.η ≤ 1
  aux : ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x) ∧ A.dim * L.μ₁ < 𝒬.card
def transferCost : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / L.U
variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
def AbcCriteria (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoordPolynomial) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop :=
  L.Lift z w (orderIndicator o) (L.S.κ * D + c * L.transferCost) c
structure HarmonicBalance (z : 𝒜 → ℝ) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 + 1 ≤ L.N
  hundred_le_lam : ∀ α, L.x ≤ z α
  order : ∀ α, o α ≤ n
  sum : ∑ α, o α + n ≤ L.U
  ht : 4 * |D| ≤ L.U * L.J
  left_independent_input_proof : c + 10 ≤ L.U
def AffineCompatible {B : Type} [Fintype B] (Z : 𝒜 → IntegerObservable) (w : σ → 𝒜 → A.CoordPolynomial) (top bot : B → σ) (Y : ℝ) (g : ℤ → finiteRenamingGroup) : Prop :=
  ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, IsAdapted (renameFamily2 (g N) Z) (map_mem2 φ Z) L.π ∧ IsRowFormPullback φ w (addRowsWithCoefficients top bot (fun _ => N) w)
def HasLabelSymmetry {B : Type} [Fintype B] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoordPolynomial) (top bot : B → σ) (Y : ℝ) : Prop :=
  ∀ Z, JointLawApproximation Z z 0 → ∃ g, L.AffineCompatible Z w top bot Y g
def singleCoordOrderLift (z : ℝ) (c : ℕ) : Prop := ∀ j ≤ n, L.AbcCriteria (fun _ : Unit => z) (fun _ _ : Unit => 1) (fun _ => j) (j * z) c
end LiftParameters

namespace Bounded2
def IsDisjointPredecessorPairing {σ B : Type} (top bot : B → σ) (o : σ → ℕ) : Prop :=
  Function.Injective (Sum.elim top bot) ∧ ∀ β, o (bot β) = o (top β) - 1
def activeTopCount {σ B : Type} [Fintype B] (top : B → σ) (o : σ → ℕ) : ℕ := (Finset.univ.filter fun β => o (top β) ≠ 0).card
def scaleRows {R 𝒜 σ : Type} [Mul R] (u : σ → R) (w : σ → 𝒜 → R) : σ → 𝒜 → R := fun α l => u α * w α l
def blockOfSubmodules {r : ℕ} (z ℓ : ℝ) (I : Finset (Fin r)) : ℝ := z - ℓ * I.card
structure MonomialBasis (F : Type) [Field F] [NumberField F] (n : ℕ) where
  r : ℕ
  card : 2 ^ r ≤ 8 * Module.finrank ℚ F
  mon : Finset (Fin r) → 𝓞 F
  x : ℝ
  one : mon ∅ = 1
  flat : ∀ I, HasConstantTaylorJet n (mon I)
  le : (∀ I, logHouse (mon I) ≤ x) ∧ 3 * x ≤ taylorJetHeightBound n F
  coeffRepresentation : ∀ (y : 𝓞 F) (z : ℝ), HasConstantTaylorJet n y → logHouse y ≤ z → 2 * x ≤ z → ∃ c : Finset (Fin r) → ℤ,
    y = ∑ I, (c I : 𝓞 F) * mon I ∧ (y = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ Real.exp (z + degreeLogConstant F - x)
def monomialBasisExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n → Nonempty (MonomialBasis F n)

def WittRepresentationTransfer : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.ParameterConditions → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] (Z : 𝒜 → IntegerObservable) (Z' : 𝒜' → IntegerObservable) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w : σ → 𝒜 → A.CoordPolynomial) (w' : σ → 𝒜' → A.CoordPolynomial)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F) (g : finiteRenamingGroup) (k : ℝ≥0) (D e m : ℝ), 0 < k → A.isFiniteBasic y → A.D y ≤ k * D →
  L.S.IsWittRepresentation Z w (k • a) y (k * e) (90 * L.π) m → L.S.StructuralData Z L.π → (∀ α, Loc (Z α)) → IsAdapted (renameFamily2 g (map_mem2 φ Z)) Z' L.π →
  IsRowFormPullback φ w' w → Fintype.card 𝒜' ≤ L.N → ∑ q, (a q : ℝ) ≤ L.U →
  ∃ y', A.AdmissibleData L.ρ D y' ∧ L.S.IsWittRepresentation Z' w' a y' (e + L.ε / 2) (100 * L.π) m
def BasicLiftProperties : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.ParameterConditions → (∀ z, L.x ≤ z → L.Base z → ∀ j, L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1)
    (Pi.single ((), j) 1) 0 1) ∧ ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoordPolynomial),
  ((∀ P, IsFrameAtPrime P w) → L.Lift z w 0 0 0) ∧ ∀ (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ), L.Lift z w a D c →
    (∀ D' c', D + c * L.h ≤ D' + (c' : ℕ) * L.h → c ≤ c' → L.Lift z w a D' c') ∧
    (∀ {τ : Type} [Fintype τ] (f : τ → σ), Function.Injective f → (∀ q, q.1 ∉ Set.range f → a q = 0) →
      L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c) ∧
    ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜') (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.CoordPolynomial), Function.Injective f →
      z' ∘ f = z → (∀ α v, tripleForm w' α v = tripleForm w α (v ∘ f)) → L.Lift z' w' a D c
def ScaleAssembly : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.ParameterConditions → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.CoordPolynomial) (w' : σ' → 𝒜' → A.CoordPolynomial) a a'
  (D D' : ℝ) (c c' : ℕ), 0 ≤ D → 0 ≤ D' → L.withinBounds (Sum.elim z z') (sumWeightVector a a') (D + D') (c + c') → L.Lift z w a D c →
  L.Lift z' w' a' D' c' → L.Lift (Sum.elim z z') (blockDiagWeights w w') (sumWeightVector a a') (D + D') (c + c' + 1)
def AdjacentLevelShearLift : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.ParameterConditions → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z' : 𝒜 → ℝ) (w : 𝒜 → A.CoordPolynomial) (j : Fin n)
  (u : ℕ) (D : ℝ) (c : ℕ), L.withinBounds (Sum.elim z z') (adjacentLevelWeights j) D c → (∀ α, z' α + 2 * L.x ≤ z α) → 0 < u →
  Real.log u ≤ L.J → L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (adjacentLevelWeights j) D c →
  L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => u * w l)) (adjacentLevelWeights j)
    (D + L.κ₁ * Real.log u) (c + 1)
def LiftDistance : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.ParameterConditions → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {σ' : Type} [Fintype σ']
  [DecidableEq σ'] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoordPolynomial) (w' : σ' → 𝒜 → A.CoordPolynomial) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (k : σ' → 𝒜 → ℤ)
  (D : ℝ) (c : ℕ), L.withinBounds z a D c → Fintype.card σ' ≤ L.U → (∀ α β, tripleForm w α (k β) = 0) →
  (Matrix.of fun β β' => tripleForm w' β (k β')).det ≠ 0 → logNorm2 (Matrix.of fun β β' => tripleForm w' β (k β')).det ≤ L.J ^ 2 →
  (∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) → L.Lift z (Sum.elim w w') a D c →
  L.Lift z w (fun q => a (.inl q.1, q.2)) D (c + 1)
def LiftOfScaledSumLift : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.ParameterConditions → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z₁ : 𝒜 → ℝ) (w : 𝒜 → A.CoordPolynomial)
  (a : Unit × Fin n → ℝ≥0) (u : ℕ) (D : ℝ) (c : ℕ), L.withinBounds (Sum.elim z₁ fun α => z α - Real.log u) a D c → 0 < u →
  (∀ α, Real.log u + L.x ≤ z₁ α ∧ z₁ α + L.x ≤ z α) →
  L.Lift (Sum.elim z₁ fun α => z α - Real.log u) (fun _ => Sum.elim w fun l => u * w l) a D c →
  L.Lift z (fun _ => w) a D (c + 1)

structure ShearedFiltrationGeometry {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) (P : A.pairConsistencyIndicator) {𝒜 σ B : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.CoordPolynomial) (E : PrimePowerApproximation A n P 𝒜) (top bot : B → σ) (o : σ → ℕ)
    (z : A.CoordPolynomial → (A.upper_companion P).M.F) : Prop where
  gram : ∀ s, IsUnit (P.2 s) → pairing2 (z s) (z 0) = hRelation3 S (orderIndicator o) 0 ^ 2 - activeTopCount top o * S.κ
  saturated_of_lift_base : ∀ (k Q : ℕ) (N : Fin k → ℤ) (u : Fin k → (A.upper_companion P).M.F) (s : A.CoordPolynomial) (t : ResidueClosureWittVectors P.1), IsUnit (Q : ResidueClosureWittVectors P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) → (∀ v, IsUnit (t - (N v : ResidueClosureWittVectors P.1))) →
    ∑ v, hRelation3 S (orderIndicator o) 0 * (hRelation3 S (orderIndicator o) 0 - dist (u v) (z (N v * Q))) - activeTopCount top o * S.κ ≤
      pairing2 (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) u (wittResiduePoint t)) (z s)
  fibre : ∀ (k Q : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : A.CoordPolynomial) (t : ResidueClosureWittVectors P.1), IsUnit (Q : ResidueClosureWittVectors P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) → (∀ v, IsUnit (t - (N v : ResidueClosureWittVectors P.1))) → c 0 = 1 →
    c 1 = 1 → (∀ v, c v ≤ 1) → dist (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) (fun v => c v • z (N v * Q)) (wittResiduePoint t))
      ((∑ v, c v) • z s) ≤ √(2 * (activeTopCount top o * S.κ))
def ShearedFiltrationGeometryHolds : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) (P : A.pairConsistencyIndicator) {𝒜 σ B : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.CoordPolynomial) (E : PrimePowerApproximation A n P 𝒜) (top bot : B → σ) (o : σ → ℕ), P ∈ S.W →
  IsFrameAtPrime P w → Uniform2 (fun ω α => E α ω) → IsDisjointPredecessorPairing top bot o → (∀ α, o α ≤ n) →
  ShearedFiltrationGeometry S P w E top bot o fun t => S.point2 (addRowsWithCoefficients top bot (fun _ => t) w) (orderIndicator o) P E
def LevelWeightNormAndMassLaws : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) {σ : Type} [Fintype σ] [DecidableEq σ] (o : σ → ℕ),
  (∀ α, o α ≤ n) → hRelation3 S (orderIndicator o) 0 ^ 2 = (∑ α, o α : ℕ) * S.κ ∧ ∑ q, (orderIndicator (n := n) o q : ℝ) ≤ (∑ α, o α : ℕ) ∧
  (∀ α l, tailWeight (fun j : Fin n => orderIndicator o (α, j)) l = if l < o α then 1 else 0) ∧
  (∀ o' : σ → ℕ, (∀ α, o' α ≤ n) → blockMinGramForm S (fun q => orderIndicator o q) (fun q => orderIndicator o' q) = (∑ α, min (o α) (o' α) : ℕ) * S.κ) ∧
  ∀ {B : Type} [Fintype B] (top bot : B → σ), IsDisjointPredecessorPairing top bot o →
    (∀ β, InterlacingTails (fun j : Fin n => orderIndicator o (top β, j)) fun j => orderIndicator o (bot β, j)) ∧
    ∑ β, (weightedLevelMass n S.κ (fun j => orderIndicator o (top β, j)) - weightedLevelMass n S.κ fun j => orderIndicator o (bot β, j)) = activeTopCount top o * S.κ
def OrderRespectingMatrixInvariance : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) (P : A.pairConsistencyIndicator) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (w : σ → 𝒜 → A.CoordPolynomial) (E : PrimePowerApproximation A n P 𝒜) (o : σ → ℕ) (g : Matrix σ σ A.CoordPolynomial), P ∈ S.W → IsFrameAtPrime P w →
  Uniform2 (fun ω α => E α ω) → (∀ α, o α ≤ n) → IsUnit (P.2 g.det) → (∀ α β, g α β ≠ 0 → o α ≤ o β) →
  IsFrameAtPrime P (g * Matrix.of w) ∧ S.point2 (g * Matrix.of w) (orderIndicator o) P E = S.point2 w (orderIndicator o) P E
def UnitScaleAndSwapInvariance : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) (P : A.pairConsistencyIndicator) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (Z : 𝒜 → IntegerObservable) (w : σ → 𝒜 → A.CoordPolynomial) (o : σ → ℕ) (y : A.M.F) (e p : ℝ), P ∈ S.W → (∀ α, o α ≤ n) →
  (∀ u : σ → A.CoordPolynomial, (∀ α, IsUnit (P.2 (u α))) →
    (S.IsFrameApproximationAtPrime P Z (scaleRows u w) (orderIndicator o) y e p ↔ S.IsFrameApproximationAtPrime P Z w (orderIndicator o) y e p)) ∧
  ∀ (α γ : σ) (N v M : ℤ), α ≠ γ → o γ ≤ o α → N * v = M → IsUnit (M : ResidueClosureWittVectors P.1) →
    S.IsFrameApproximationAtPrime P Z (addRowsWithCoefficients (fun _ : Unit => α) (fun _ => γ) (fun _ => N) w) (orderIndicator o) y e p →
    S.IsFrameApproximationAtPrime P Z (addRowsWithCoefficients (fun _ : Unit => γ) (fun _ => α) (fun _ => v) (scaleRows (Function.update 1 γ M) w))
      (orderIndicator (o ∘ Equiv.swap α γ)) y e p

def BoundedBlockShear : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.ParameterConditions → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' B : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] [Fintype B] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.CoordPolynomial) (w' : σ' → 𝒜' → A.CoordPolynomial)
  (top : B → σ) (bot : B → σ') (Y : ℝ), Fintype.card 𝒜 + Fintype.card 𝒜' ≤ L.N →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∀ b, ∃ F : 𝒜 → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (z' b + 2 * L.x) ≤ Real.exp (z l)) ∧
    ∀ α, tripleForm w α F = ∑ β, if top β = α then N * w' (bot β) b else 0) →
  L.HasLabelSymmetry (Sum.elim z z') (blockDiagWeights w w') (Sum.inl ∘ top) (Sum.inr ∘ bot) Y
def ShiftedInterpolationLift : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.ParameterConditions → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → IntegerObservable) (w : σ → 𝒜 → A.CoordPolynomial) (o : σ → ℕ) (top bot : B → σ) (y : A.M.F) (g : Fin (L.U ^ 13) → finiteRenamingGroup) (c : ℕ)
  (m : ℝ), (∀ α, o α ≤ n) → ∑ α, o α ≤ L.U → IsDisjointPredecessorPairing top bot o → A.AdmissibleData L.ρ L.top y → L.S.ForMostGoodPrimes m (fun P => IsFrameAtPrime P w ∧
    ∀ v : Fin (L.U ^ 13), L.S.IsFrameApproximationAtPrime P Z (addRowsWithCoefficients top bot (fun _ => (-((v : ℕ) + 1) : ℤ)) w) (orderIndicator o) (g v • y) (c * L.ε)
      (95 * L.π)) →
  ∃ C : A.SaturatedFiltration (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g v • y, ∀ s : A.CoordPolynomial, logHouse s ≤ 2 * L.J →
    (∀ v : ℕ, v < L.U ^ 13 → s ≠ (-(v + 1) : ℤ)) → A.AdmissibleData (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.eval2 s) ∧
      L.S.IsWittRepresentation Z (addRowsWithCoefficients top bot (fun _ => s) w) (((L.U ^ 13 : ℕ) : ℝ≥0) • orderIndicator o) (C.eval2 s)
        ((L.U : ℝ) ^ 13 * (c * L.ε + L.ε / 2)) (95 * L.π) (m + L.μ₁ / 2)
def TransferBound : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.ParameterConditions → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B ι : Type} [Fintype B]
  [Fintype ι] (Z : 𝒜 → IntegerObservable) (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoordPolynomial) (o : σ → ℕ) (top bot : B → σ) (y y' : A.M.F) (g : ℤ → finiteRenamingGroup)
  (t : ι → ℤ) (s : A.CoordPolynomial) (Y : ℝ) (c : ℕ), JointLawApproximation Z z 0 → L.HarmonicBalance z o 0 0 → c ≤ L.U → IsDisjointPredecessorPairing top bot o →
  A.AdmissibleData L.ρ L.top y →
  L.S.IsWittRepresentation Z w (orderIndicator o) y (c * L.ε) (100 * L.π) (c * L.μ₁) → L.AffineCompatible Z w top bot Y g → Y ≤ 2 * L.J →
  Fintype.card ι ≤ L.U ^ 13 → (∀ i, t i ∣ ((L.U ^ 13).factorial : ℤ) ∧ |(t i : ℝ)| * (L.U : ℝ) ^ 13 ≤ Real.exp Y) →
  A.AdmissibleData L.ρ ((L.U : ℝ) ^ 32 * L.top) y' → norm2 y'.centerByFirstMoment ≤ L.U * L.S.lam → s ≠ 0 → logHouse s ≤ 2 * L.J →
  ∃ q : Nat.Primes, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x ∧ IsCoprime s ((q : ℕ) : A.CoordPolynomial) ∧ ∀ m : ℕ, 0 < m →
    (A.bracket2 q).b y' ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y)) ≤ m * (pairing2 y.centerByFirstMoment y'.centerByFirstMoment + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3) ∧
    ∀ i, |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y →
      dist ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y)) ((A.bracket2 q).centeredLift ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤ m * (5 * (L.U * L.ε))
def AveragedHeightBound : Prop := ∀ {A : LocalExpansionData} (q : Nat.Primes) {ι : Type} [Fintype ι] (y y' h : A.M.F) (u : ι → A.M.F) (g : ι → finiteRenamingGroup)
  (c : ι → ℝ≥0) (m : ℕ) (G r δ a b : ℝ), A.localFiltrationValue q ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y)) h ≤
    ∑ i, A.localFiltrationValue q ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y)) (u i) + G → norm2 y.centerByFirstMoment = r → (∀ i, dist (u i) (c i • g i • y) ≤ a) →
  (∀ i, dist ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y)) ((A.bracket2 q).centeredLift ((m : ℝ≥0) • g i • y)) ≤ m * δ) →
  dist h ((∑ i, c i) • y') ≤ (∑ i, c i : ℝ≥0) * δ → (A.bracket2 q).b y' ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y)) ≤ m * b →
  A.D h ≤ ∑ i, A.D (u i) + G + m * Real.log (q : ℕ) * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r)
def CutParameterBounds : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.ParameterConditions → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoordPolynomial) (o : σ → ℕ) (top bot : B → σ) (s : A.CoordPolynomial) (Y D : ℝ) (c : ℕ), L.HarmonicBalance z o D c → IsDisjointPredecessorPairing top bot o →
  L.HasLabelSymmetry z w top bot Y → logHouse s + 2 * L.x ≤ Y → Y ≤ 2 * L.J → (∀ v : ℤ, |v| ≤ L.U ^ 13 → s ≠ v) → L.AbcCriteria z w o D c →
  L.AbcCriteria z (addRowsWithCoefficients top bot (fun _ => s) w) o D (c + 1)
def LiftParameterBounds : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.ParameterConditions → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoordPolynomial) (o : σ → ℕ) (α γ : σ) (Y D : ℝ) (c : ℕ), L.HarmonicBalance z o D (c - 5) → o γ + 1 = o α →
  L.HasLabelSymmetry z w (fun _ : Unit => α) (fun _ => γ) Y → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J → L.AbcCriteria z w o D c →
  L.AbcCriteria z w (o ∘ Equiv.swap α γ) (D - Y) (c + 1)

def BasicOrderLiftProperties : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.ParameterConditions → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.CoordPolynomial) (o : σ → ℕ) (D : ℝ) (c : ℕ), ((∀ P, IsFrameAtPrime P w) → L.AbcCriteria z w 0 0 0) ∧ (L.AbcCriteria z w o D c →
    (∀ D' c', D ≤ D' → c ≤ c' → L.AbcCriteria z w o D' c') ∧ L.AbcCriteria z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) ∧
    (∀ g : Matrix σ σ A.CoordPolynomial, (∀ α, o α ≤ n) → g.det ≠ 0 → logNorm2 g.det ≤ L.J → (∀ α β, g α β ≠ 0 → o α ≤ o β) →
      (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N → L.AbcCriteria z (g * Matrix.of w) o D (c + 1)) ∧
    (∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ), Function.Injective f → (∀ α, α ∉ Set.range f → o α = 0) →
      L.AbcCriteria z (w ∘ f) (o ∘ f) D c) ∧
    (∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜) (w' : σ → 𝒜' → A.CoordPolynomial), Function.Injective f →
      (∀ α v, tripleForm w α v = tripleForm w' α (v ∘ f)) → (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N → (∀ α, o α ≤ n) →
      ∑ α, o α ≤ L.U → L.AbcCriteria (z ∘ f) w' o D (c + 1)) ∧
    ∀ {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z' : 𝒜' → ℝ) (w' : σ' → 𝒜' → A.CoordPolynomial) o' D' c',
      L.withinBounds (Sum.elim z z') (orderIndicator (Sum.elim o o')) (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.transferCost) (c + c') →
      L.AbcCriteria z' w' o' D' c' → L.AbcCriteria (Sum.elim z z') (blockDiagWeights w w') (Sum.elim o o') (D + D') (c + c' + 2))
def DecrementOrderLift : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.ParameterConditions → L.Base (3 * L.x) → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoordPolynomial) (o : σ → ℕ) (α : σ) (δ : A.CoordPolynomial) (Y D : ℝ) (c : ℕ), L.HarmonicBalance z o D c → Fintype.card 𝒜 + 2 ≤ L.N →
  ∑ β, o β + 2 * n ≤ L.U → o α ≠ 0 → δ ≠ 0 → logHouse δ ≤ L.J → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ F : 𝒜 → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (z l)) ∧
    ∀ β, tripleForm w β F = if α = β then N * δ else 0) →
  L.AbcCriteria z w o D c → L.AbcCriteria z w (Function.update o α (o α - 1)) (D - Y) (c + 7)
def SingleCoordHalvingStep : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.ParameterConditions → ∀ (z : ℝ) (j : Fin n) (c c' : ℕ), 2 ≤ L.N → 10 * L.x ≤ z → z ≤ 2 * L.J →
  c + c' + 5 ≤ L.U → L.Lift (fun _ : Unit => z / 2 + 3 * L.x) (fun _ _ : Unit => 1) (Pi.single ((), j) 1)
    (((j : ℕ) + 1) * L.κ₁ * (z / 2 + 3 * L.x)) c →
  (∀ i : Fin n, (i : ℕ) + 1 = j → L.Lift (fun _ : Unit => z - Real.log (LiftParameters.floorExpHalf z)) (fun _ _ : Unit => 1)
    (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (LiftParameters.floorExpHalf z))) c') →
  L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
def IteratedSingleCoordLift : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.ParameterConditions → ∀ (p : ℕ) (z : ℝ), 2 ≤ L.N → 6 * n * (p + 1) ^ n ≤ L.U → 2 ^ p * (10 * L.x) ≤ z →
  z ≤ 2 * L.J → (∀ z' ∈ LiftParameters.preliminary_hypotheses L.x p z, L.Base z') → L.singleCoordOrderLift z (6 * n * (p + 1) ^ n)

structure AdmissibleScale {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n) {H T : ℝ} (G : WeightedIntegralPresentation A.F n (L.U ^ 13) H T) (c₀ : ℕ) : Prop where
  size : 4 * H ≤ L.J ∧ 0 ≤ T ∧ 8 * T ≤ L.J
  count : 2 * 2 ^ G.r + 2 ≤ L.N ∧ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U
  base : L.Base (3 * L.x) ∧ ∀ i ≤ G.r, L.singleCoordOrderLift (L.J - (G.ℓ + 4 * L.x) * i) c₀
def SubsetMonomialOrderLift : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.ParameterConditions → ∀ {H T : ℝ} (G : WeightedIntegralPresentation A.F n (L.U ^ 13) H T) (c₀ : ℕ), AdmissibleScale L G c₀ →
  ∀ (S : Finset (Fin G.r)) (i j : ℕ), i + S.card ≤ G.r → j ≤ n →
  L.AbcCriteria (fun I : {I // I ⊆ S} => blockOfSubmodules (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
    (fun I I' : {I // I ⊆ S} => squarefreeMonomialDerivative G.s I.1 I'.1) (fun I => j - I.1.card)
    (∑ I : {I // I ⊆ S}, (j - I.1.card : ℕ) * blockOfSubmodules (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
    ((c₀ + 3) * (S.card + 1) ^ j - 3)
section Flag
variable {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H T : ℝ} (Φ : WeightedPresentationData s m ℓ H T)
abbrev AboveCutIndex : Type := {I : NonemptySmallSubsets m r // Φ.cut ≤ Φ.rank I}
def flagCoefficient (I : AboveCutIndex Φ) (J : Finset (Fin r)) : 𝓞 F := ∑ I', Φ.g I.1 I' * squarefreeMonomialDerivative s I'.1 J
def flagRowOrder (I : AboveCutIndex Φ) : ℕ := m - I.1.1.card
def flagRowWeightedCost (z : Finset (Fin r) → ℝ) : ℝ := ∑ I : AboveCutIndex Φ, (flagRowOrder Φ I : ℝ) * z I.1.1
end Flag
def FlagPrimeSelection : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.ParameterConditions → ∀ {H T : ℝ} (G : WeightedIntegralPresentation A.F n (L.U ^ 13) H T) (c₀ : ℕ), AdmissibleScale L G c₀ →
  ∀ (j : ℕ) (hj : j < n), L.AbcCriteria (blockOfSubmodules L.J (G.ℓ + 4 * L.x))
    (Sum.elim (fun _ : Unit => squarefreeMonomialDerivative G.s ∅) (flagCoefficient (G.flag j hj))) (Sum.elim (fun _ => j + 1) (flagRowOrder (G.flag j hj)))
    ((j + 1) * L.J + flagRowWeightedCost (G.flag j hj) (blockOfSubmodules L.J (G.ℓ + 4 * L.x))) (12 * n * (c₀ + 1) * (G.r + 1) ^ n)
def FlagRowEliminationLift : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.ParameterConditions → ∀ {H T : ℝ} (G : WeightedIntegralPresentation A.F n (L.U ^ 13) H T) (c₀ : ℕ), AdmissibleScale L G c₀ →
  ∀ (j : ℕ) (hj : j < n) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.CoordPolynomial) (z : C → ℝ) (o c : ℕ) (D : ℝ),
  2 ^ G.r + Fintype.card C + 2 ≤ L.N → (∀ b, L.x ≤ z b) → o ≤ n → |D| ≤ n * L.J → c ≤ 40 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n →
  L.AbcCriteria (Sum.elim (blockOfSubmodules L.J (G.ℓ + 4 * L.x)) z) (blockDiagWeights (flagCoefficient (G.flag j hj)) fun _ : Unit => ω)
    (Sum.elim (flagRowOrder (G.flag j hj)) fun _ => o) (D + flagRowWeightedCost (G.flag j hj) (blockOfSubmodules L.J (G.ℓ + 4 * L.x))) c →
  L.AbcCriteria z (fun _ : Unit => ω) (fun _ => o) D (c + 10 * n * (G.r + 1) ^ n)
def PrimeSelectionAlongChain : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.ParameterConditions → ∀ {H T : ℝ} (G : WeightedIntegralPresentation A.F n (L.U ^ 13) H T) (c₀ : ℕ), AdmissibleScale L G c₀ →
  ∀ {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.CoordPolynomial) (z : C → ℝ) (z₀ : ℝ), (∃ b, ω b = 1) → (∀ b, HasConstantTaylorJet n (ω b)) →
  (∀ b, L.x ≤ z b ∧ z b + logHouse (ω b) ≤ z₀) → 2 ^ G.r + Fintype.card C + 2 ≤ L.N → 4 * z₀ ≤ L.J → ∀ j ≤ n,
  L.AbcCriteria z (fun _ : Unit => ω) (fun _ => j) (j * (z₀ + T)) (j * (35 * n * (c₀ + 1) * (G.r + 1) ^ n))

end Bounded2
end ArithmeticCore.NumberFields.SlopeEstimates
