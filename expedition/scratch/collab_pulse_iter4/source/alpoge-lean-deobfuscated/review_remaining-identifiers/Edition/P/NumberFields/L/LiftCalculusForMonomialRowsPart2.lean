/- Reading edition
Defines lift parameters, admissibility, the lift predicate and its base case, then states
merging, shearing, averaging and scaling rules leading to recursive halving bounds for
monomial row lifts.
-/

import P.NumberFields.I.IntervalModelApproximationLawsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 coordinateShear2 SeparatedByPoints)

structure LiftParameters (A : LocalExpansionData) (n : ℕ) where
  S : IntervalDimensionModel A n
  J : ℝ
  U : ℕ
  π : ℝ
  x : ℝ
  H : ℝ
  μ₁ : ℝ
  N : ℕ

namespace LiftParameters
variable {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n)
def ε : ℝ := L.S.lam / (L.U : ℝ) ^ 5
def ρ : ℕ := ⌈(L.U : ℝ) ^ 9 * L.S.lam⌉₊
def h : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / (L.U : ℝ) ^ 3
def κ₁ : ℝ := L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U
def top : ℝ := L.U * (L.S.lam : ℝ) ^ 2 * L.J
structure Admissible6 : Prop where
  sizes2 : 100 ≤ L.U ∧ 0 < n ∧ 10 * n ≤ L.U
  lam : (L.U : ℝ) ^ 30 ≤ L.S.lam ∧ (L.S.lam : ℝ) ^ 2 / 3 ≤ L.S.κ ∧ L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2
  low : L.U ^ 15 * L.ρ ≤ L.S.depth5 ∧ (L.U : ℝ) ^ 16 * L.top ≤ L.S.Db ∧ L.S.translateWitt ≤ 1 ∧ 2 * L.U ^ 13 < L.S.pmin
  exponent_le_vanishing_bound : (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.depth5 : ℝ) ^ 3) ≤ L.J
  levelBounds3 : (L.U : ℝ) ^ 15 * L.S.levelBounds3 ≤ L.μ₁ ∧ 40 * L.S.depth5 * ((L.U : ℝ) ^ 14 * L.top) / L.S.η ≤ L.μ₁ ∧
    (L.U : ℝ) ^ 15 * L.J ^ 2 ≤ L.μ₁ ∧ (L.U : ℝ) ^ 2 * L.μ₁ < L.S.card
  piBound2 : 0 < L.π ∧ L.π ≤ 1 / 1000 ∧ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.logP2 - L.x) ≤ L.π ∧ 0 ≤ L.S.logP2 ∧ 1 ≤ L.N ∧
    ∀ p, 0 ≤ p → p ≤ 300 * L.π → L.U * L.N * L.S.entropyErrorBound p ≤ L.ε / 10
  size : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J ∧ degreeErrorConstant A.F ≤ L.H ∧ 1 ≤ L.H ∧ L.U ≤ L.x

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def Lift (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoordPolynomial) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop :=
  ∀ Z, JointLawApproximation Z z 0 → ∃ y, A.AdmissibleData L.ρ (D + c * L.h) y ∧ L.S.IsWittRepresentation Z w a y (c * L.ε) (100 * L.π) (c * L.μ₁)
structure withinBounds (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 ≤ L.N
  hundred_le_lam : ∀ α, L.x ≤ z α
  sum : ∑ q, (a q : ℝ) ≤ L.U
  ht : 2 * D ≤ L.top
  left_independent_input_proof : c ≤ L.U
def Base (z : ℝ) : Prop := ∀ (j : Fin n) (Z : Unit → IntegerObservable), JointLawApproximation Z (fun _ => z) 0 → ∃ (y : A.M.F) (R : ℕ),
  A.AdmissibleData R (L.h / 2) y ∧ L.S.IsWittRepresentation Z (fun _ _ : Unit => 1) (Pi.single ((), j) 1) y (L.ε / 2) (100 * L.π) (L.μ₁ / 2)
def floorExpHalf (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
def preliminary_hypotheses (x : ℝ) : ℕ → ℝ → Finset ℝ
  | 0, z => {z}
  | p + 1, z => open Classical in preliminary_hypotheses x p (z / 2 + 3 * x) ∪ preliminary_hypotheses x p (z - Real.log (floorExpHalf z))
end LiftParameters

def blockDiagWeights {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) : σ ⊕ σ' → 𝒜 ⊕ 𝒜' → R
  | .inl α, .inl l => w α l
  | .inr α, .inr l => w' α l
  | _, _ => 0
def sumWeightVector {σ σ' : Type} {n : ℕ} (a : σ × Fin n → ℝ≥0) (a' : σ' × Fin n → ℝ≥0) : (σ ⊕ σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (α, j)
  | (.inr α, j) => a' (α, j)
def subsetDegreeWeight {r n : ℕ} (T : Finset (Fin r)) (j : ℕ) (q : {I : Finset (Fin r) // I ⊆ T} × Fin n) : ℝ≥0 :=
  if q.1.1.card + (q.2 : ℕ) = j then 1 else 0
def freeCoordinateCost {r : ℕ} (x : ℝ) (I : Finset (Fin r)) : ℝ := 2 * x * ((r : ℝ) - I.card)

def localApproxSumStatement : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) (P : A.pairConsistencyIndicator) {𝒜 σ 𝒜' σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (Z : 𝒜 → IntegerObservable) (Z' : 𝒜' → IntegerObservable)
  (w : σ → 𝒜 → A.CoordPolynomial) (w' : σ' → 𝒜' → A.CoordPolynomial) a a' (y y' : A.M.F) (e e' p t : ℝ), P ∈ S.W → (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) →
  S.IsFrameApproximationAtPrime P Z w a y e p → S.IsFrameApproximationAtPrime P Z' w' a' y' e' p → dist (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') ≤ t →
  S.IsFrameApproximationAtPrime P (Sum.elim Z Z') (blockDiagWeights w w') (sumWeightVector a a') (y ⊞₂ y') (e + e' + t) p
def WittRepresentationTransfer : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.Admissible6 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] (Z : 𝒜 → IntegerObservable) (Z' : 𝒜' → IntegerObservable) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w : σ → 𝒜 → A.CoordPolynomial) (w' : σ → 𝒜' → A.CoordPolynomial)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F) (g : finiteRenamingGroup) (k : ℝ≥0) (D e m : ℝ), 0 < k → A.isFiniteBasic y → A.D y ≤ k * D →
  L.S.IsWittRepresentation Z w (k • a) y (k * e) (90 * L.π) m → L.S.StructuralData Z L.π → (∀ α, Loc (Z α)) → IsAdapted (renameFamily2 g (map_mem2 φ Z)) Z' L.π →
  IsRowFormPullback φ w' w → Fintype.card 𝒜' ≤ L.N → ∑ q, (a q : ℝ) ≤ L.U →
  ∃ y', A.AdmissibleData L.ρ D y' ∧ L.S.IsWittRepresentation Z' w' a y' (e + L.ε / 2) (100 * L.π) m
def BasicLiftProperties : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.Admissible6 → (∀ z, L.x ≤ z → L.Base z → ∀ j, L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1)
    (Pi.single ((), j) 1) 0 1) ∧ ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoordPolynomial),
  ((∀ P, IsFrameAtPrime P w) → L.Lift z w 0 0 0) ∧ ∀ (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ), L.Lift z w a D c →
    (∀ D' c', D + c * L.h ≤ D' + (c' : ℕ) * L.h → c ≤ c' → L.Lift z w a D' c') ∧
    (∀ {τ : Type} [Fintype τ] (f : τ → σ), Function.Injective f → (∀ q, q.1 ∉ Set.range f → a q = 0) →
      L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c) ∧
    ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜') (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.CoordPolynomial), Function.Injective f →
      z' ∘ f = z → (∀ α v, tripleForm w' α v = tripleForm w α (v ∘ f)) → L.Lift z' w' a D c
def ScaleAssembly : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.Admissible6 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.CoordPolynomial) (w' : σ' → 𝒜' → A.CoordPolynomial) a a'
  (D D' : ℝ) (c c' : ℕ), 0 ≤ D → 0 ≤ D' → L.withinBounds (Sum.elim z z') (sumWeightVector a a') (D + D') (c + c') → L.Lift z w a D c →
  L.Lift z' w' a' D' c' → L.Lift (Sum.elim z z') (blockDiagWeights w w') (sumWeightVector a a') (D + D') (c + c' + 1)
def NonintegralShearLift : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.Admissible6 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z z' : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoordPolynomial)
  (a : (σ ⊕ σ) × Fin n → ℝ≥0) (s : A.CoordPolynomial) (D : ℝ) (c : ℕ), L.withinBounds (Sum.elim z z') a D c → (∀ α, z' α + 2 * L.x ≤ z α) →
  (∀ α, InterlacingTails (fun j => a (.inl α, j)) fun j => a (.inr α, j)) → logHouse s ≤ L.H → (∀ v : ℤ, |v| ≤ L.U ^ 13 → s ≠ v) →
  L.Lift (Sum.elim z z') (blockDiagWeights w w) a D c →
  L.Lift (Sum.elim z z') (addRowsWithCoefficients Sum.inl Sum.inr (fun _ => s) (blockDiagWeights w w)) a D (c + 1)
def midpointContractionStatement : Prop := ∀ {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (y z : X) (r e : ℝ), norm2 z = r → dist y z ≤ e →
  0 < r → 2 * e ≤ r → dist ((2 : ℝ≥0)⁻¹ • y) z ≤ r - norm2 y / 2 + e ^ 2 / r
def AdjacentLevelShearLift : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.Admissible6 → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z' : 𝒜 → ℝ) (w : 𝒜 → A.CoordPolynomial) (j : Fin n)
  (u : ℕ) (D : ℝ) (c : ℕ), L.withinBounds (Sum.elim z z') (adjacentLevelWeights j) D c → (∀ α, z' α + 2 * L.x ≤ z α) → 0 < u →
  Real.log u ≤ L.J → L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (adjacentLevelWeights j) D c →
  L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => u * w l)) (adjacentLevelWeights j)
    (D + L.κ₁ * Real.log u) (c + 1)
def LiftDistance : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.Admissible6 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {σ' : Type} [Fintype σ']
  [DecidableEq σ'] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoordPolynomial) (w' : σ' → 𝒜 → A.CoordPolynomial) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (k : σ' → 𝒜 → ℤ)
  (D : ℝ) (c : ℕ), L.withinBounds z a D c → Fintype.card σ' ≤ L.U → (∀ α β, tripleForm w α (k β) = 0) →
  (Matrix.of fun β β' => tripleForm w' β (k β')).det ≠ 0 → logNorm2 (Matrix.of fun β β' => tripleForm w' β (k β')).det ≤ L.J ^ 2 →
  (∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) → L.Lift z (Sum.elim w w') a D c →
  L.Lift z w (fun q => a (.inl q.1, q.2)) D (c + 1)
def LiftOfScaledSumLift : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.Admissible6 → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z₁ : 𝒜 → ℝ) (w : 𝒜 → A.CoordPolynomial)
  (a : Unit × Fin n → ℝ≥0) (u : ℕ) (D : ℝ) (c : ℕ), L.withinBounds (Sum.elim z₁ fun α => z α - Real.log u) a D c → 0 < u →
  (∀ α, Real.log u + L.x ≤ z₁ α ∧ z₁ α + L.x ≤ z α) →
  L.Lift (Sum.elim z₁ fun α => z α - Real.log u) (fun _ => Sum.elim w fun l => u * w l) a D c →
  L.Lift z (fun _ => w) a D (c + 1)

section Generators
variable {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n) (G : BoundedInterpolationData A.F n (L.U ^ 13) L.H)
def LiftParameters.monomialRowLift (z : ℝ) (j : Fin n) (D : ℝ) (c : ℕ) : Prop :=
  L.Lift (fun I => z + freeCoordinateCost L.x I) (fun _ : Unit => squarefreeMonomialDerivative G.s ∅) (Pi.single ((), j) 1) D c
def LiftParameters.CountingAndHeightBounds (p : ℕ) : Prop := 2 * 2 ^ G.r ≤ L.N ∧ 30 * (G.r + 1) ^ n * (p + 1) ^ n ≤ L.U
end Generators

def SubsetMonomialLift : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.Admissible6 → ∀ (G : BoundedInterpolationData A.F n (L.U ^ 13) L.H), L.CountingAndHeightBounds G 0 →
  ∀ (T : Finset (Fin G.r)) (j : ℕ) (z : ℝ), j < n → L.x ≤ z → (∀ c : ℕ, c ≤ T.card → L.Base (z + 2 * L.x * c)) →
  L.Lift (fun I : {I // I ⊆ T} => z + 2 * L.x * ((T.card : ℝ) - I.1.card)) (fun I I' : {I // I ⊆ T} => squarefreeMonomialDerivative G.s I.1 I'.1)
    (subsetDegreeWeight T j) 0 (3 * (T.card + 1) ^ (j + 1) - 2)
def FullMonomialRowLift : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.Admissible6 → ∀ (G : BoundedInterpolationData A.F n (L.U ^ 13) L.H), L.CountingAndHeightBounds G 0 →
  ∀ (z : ℝ) (j : Fin n), L.H + 3 * L.x ≤ z → (∀ c : ℕ, c ≤ G.r → L.Base (z + 2 * L.x * c)) →
  L.monomialRowLift G z j 0 (3 * (G.r + 1) ^ n)
def HalvingRecursionStep : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.Admissible6 → ∀ (G : BoundedInterpolationData A.F n (L.U ^ 13) L.H), L.CountingAndHeightBounds G 0 →
  ∀ (z : ℝ) (j : Fin n) (c c' : ℕ), 10 * L.x ≤ z → z ≤ 2 * L.J → c + c' + 5 ≤ L.U →
  L.monomialRowLift G (z / 2 + 3 * L.x) j (((j : ℕ) + 1) * L.κ₁ * (z / 2 + 3 * L.x)) c →
  (∀ i : Fin n, (i : ℕ) + 1 = j → L.monomialRowLift G (z - Real.log (LiftParameters.floorExpHalf z)) i
    (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (LiftParameters.floorExpHalf z))) c') →
  L.monomialRowLift G z j (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
def IteratedHalvingLift : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n), L.Admissible6 → ∀ (G : BoundedInterpolationData A.F n (L.U ^ 13) L.H) (p : ℕ), L.CountingAndHeightBounds G p →
  ∀ (z : ℝ) (j : Fin n), 2 ^ p * (L.H + 10 * L.x) ≤ z → z ≤ 2 * L.J →
  (∀ z' ∈ LiftParameters.preliminary_hypotheses L.x p z, ∀ c : ℕ, c ≤ G.r → L.Base (z' + 2 * L.x * c)) → L.monomialRowLift G z j (((j : ℕ) + 1) * L.κ₁ * z) L.U
def preliminaryHeightsStatement : Prop := ∀ (x : ℝ) (p : ℕ) (z : ℝ), 1 ≤ x → 0 ≤ z → (LiftParameters.preliminary_hypotheses x p z).card ≤ 2 ^ p ∧
  ∀ z' ∈ LiftParameters.preliminary_hypotheses x p z, z / 2 ^ p ≤ z' ∧ z' ≤ z / 2 ^ p + 6 * x

end ArithmeticCore.NumberFields.SlopeEstimates
