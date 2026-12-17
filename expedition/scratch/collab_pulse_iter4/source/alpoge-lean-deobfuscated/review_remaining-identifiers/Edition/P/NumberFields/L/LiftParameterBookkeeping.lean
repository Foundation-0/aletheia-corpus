/- Reading edition
Introduces a parameter bundle for lifting arguments with derived scales and lifting
predicates, defines block diagonal combinations of weights, and states the local
combination, midpoint contraction and preliminary height recursion statements.
-/

import P.NumberFields.W.WittApproximationAndTransferEstimates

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

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def Lift (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoordPolynomial) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop :=
  ∀ Z, JointLawApproximation Z z 0 → ∃ y, A.AdmissibleData L.ρ (D + c * L.h) y ∧
      L.S.IsWittRepresentation Z w a y (c * L.ε) (100 * L.π) (c * L.μ₁)
structure withinBounds (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 ≤ L.N
  hundred_le_lam : ∀ α, L.x ≤ z α
  sum : ∑ q, (a q : ℝ) ≤ L.U
  ht : 2 * D ≤ L.top
  left_independent_input_proof : c ≤ L.U
def Base (z : ℝ) : Prop := ∀ (j : Fin n) (Z : Unit → IntegerObservable), JointLawApproximation Z (fun _ => z) 0 →
    ∃ (y : A.M.F) (R : ℕ),
  A.AdmissibleData R (L.h / 2) y ∧ L.S.IsWittRepresentation Z (fun _ _ : Unit => 1) (Pi.single ((), j) 1) y (L.ε / 2)
      (100 * L.π) (L.μ₁ / 2)
def floorExpHalf (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
def preliminary_hypotheses (x : ℝ) : ℕ → ℝ → Finset ℝ
  | 0, z => {z}
  | p + 1, z => open Classical in preliminary_hypotheses x p (z / 2 + 3 * x) ∪ preliminary_hypotheses x p (z - Real.log (floorExpHalf z))
end LiftParameters

def blockDiagWeights {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) : σ ⊕ σ' → 𝒜 ⊕ 𝒜' → R
  | .inl α, .inl l => w α l
  | .inr α, .inr l => w' α l
  | _, _ => 0
def sumWeightVector {σ σ' : Type} {n : ℕ} (a : σ × Fin n → ℝ≥0) (a' : σ' × Fin n → ℝ≥0) :
    (σ ⊕ σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (α, j)
  | (.inr α, j) => a' (α, j)
def freeCoordinateCost {r : ℕ} (x : ℝ) (I : Finset (Fin r)) : ℝ := 2 * x * ((r : ℝ) - I.card)

def localApproxSumStatement : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) (P : A.pairConsistencyIndicator) {𝒜 σ 𝒜' σ' : Type}
    [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ']
      (Z : 𝒜 → IntegerObservable) (Z' : 𝒜' → IntegerObservable)
  (w : σ → 𝒜 → A.CoordPolynomial) (w' : σ' → 𝒜' → A.CoordPolynomial) a a' (y y' : A.M.F) (e e' p t : ℝ), P ∈ S.W →
      (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) →
  S.IsFrameApproximationAtPrime P Z w a y e p → S.IsFrameApproximationAtPrime P Z' w' a' y' e' p →
      dist (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') ≤ t →
  S.IsFrameApproximationAtPrime P (Sum.elim Z Z') (blockDiagWeights w w') (sumWeightVector a a') (y ⊞₂ y') (e + e' + t) p
def midpointContractionStatement : Prop := ∀ {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (y z : X) (r e : ℝ),
    norm2 z = r → dist y z ≤ e →
  0 < r → 2 * e ≤ r → dist ((2 : ℝ≥0)⁻¹ • y) z ≤ r - norm2 y / 2 + e ^ 2 / r

def preliminaryHeightsStatement : Prop := ∀ (x : ℝ) (p : ℕ) (z : ℝ), 1 ≤ x → 0 ≤ z →
    (LiftParameters.preliminary_hypotheses x p z).card ≤ 2 ^ p ∧
  ∀ z' ∈ LiftParameters.preliminary_hypotheses x p z, z / 2 ^ p ≤ z' ∧ z' ≤ z / 2 ^ p + 6 * x

end ArithmeticCore.NumberFields.SlopeEstimates
