/- Reading edition
Defines the interval dimension model structure and predicates for most good primes,
approximating points, near fixed elements, weight inequalities, and a quadratic form
distance on weight vectors.
-/

import P.NumberFields.B.BoxTwistAndLengthLaws

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 coordinateShear2 SeparatedByPoints)

structure IntervalDimensionModel (A : LocalExpansionData) (n : ℕ) where
  c₀ : ℝ
  additionLawsExistIff : BoxEstimates A c₀
  W : Finset A.pairConsistencyIndicator
  pmin : ℕ
  logP2 : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P.1 : ℕ) ∧ Real.log (P.1 : ℕ) ≤ logP2
  lam : ℝ≥0
  κ : ℝ
  kappa_nonneg3 : 0 ≤ κ
  ζ : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.A₀.res P) n
  ξ : ∀ P : Nat.Primes, WittFrameCombination (p := P) (A.A₀.res P) n
  cont : ∀ P ∈ W, AuxiliaryEstimates (ζ P.1) (ξ P.1) κ lam
  depth5 : ℕ
  Db : ℝ
  η : ℝ
  one_le : 1 ≤ depth5
  inv_sq_pos : 0 < η

def tripleForm {R 𝒜 σ : Type} [CommRing R] [Fintype 𝒜] (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) : R :=
  ∑ l, w α l * (v l : R)
def IsRightInvertible {𝒜 𝒜' : Type} (φ : (𝒜' → ℤ) → 𝒜 → ℤ) : Prop :=
  (∀ v v', φ (v + v') = φ v + φ v') ∧ Function.Surjective φ
def IsRowFormPullback {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜'] (φ : (𝒜' → ℤ) → 𝒜 → ℤ)
    (w : σ → 𝒜 → R)
    (w' : σ → 𝒜' → R) : Prop := IsRightInvertible φ ∧ ∀ α v, tripleForm w' α v = tripleForm w α (φ v)
def addRowsWithCoefficients {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → R)
    (w : σ → 𝒜 → R) :
    σ → 𝒜 → R := fun α l => w α l + ∑ β, if top β = α then c β * w (bot β) l else 0
abbrev PrimePowerApproximation (A : LocalExpansionData) (n : ℕ) (P : A.pairConsistencyIndicator) (𝒜 : Type) : Type := 𝒜 → SampleDomain → ZMod ((P.1 : ℕ) ^ n)
def IsFrameAtPrime {A : LocalExpansionData} {𝒜 σ : Type} (P : A.pairConsistencyIndicator) (w : σ → 𝒜 → A.CoordPolynomial) : Prop :=
  IsFrame2 (Matrix.of fun α l => P.2 (w α l))

namespace IntervalDimensionModel
variable {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n)
def card : ℝ := S.W.card / A.dim
def ActiveKeysBounded (y : A.M.F) : Prop := A.AdmissibleData S.depth5 S.Db y
def sizeLogCost : ℝ := 2 * S.c₀ * (S.depth5 : ℝ) ^ 2
def levelBounds3 : ℝ := 12 * (S.Db + S.sizeLogCost) / S.η
def translateWitt : ℝ := √(8 * S.depth5 * S.η)
def entropyErrorBound (p : ℝ) : ℝ := 4 * (S.lam * n) * √(Real.binEntropy p + p * (n * S.logP2))
def ForMostGoodPrimes (m : ℝ) (q : A.pairConsistencyIndicator → Prop) : Prop :=
  ∃ B : Finset A.pairConsistencyIndicator, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → q P

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def point2 (w : σ → 𝒜 → A.CoordPolynomial) (a : σ × Fin n → ℝ≥0) (P : A.pairConsistencyIndicator) (E : PrimePowerApproximation A n P 𝒜) : (A.upper_companion P).M.F :=
  S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
def StructuralData (Z : 𝒜 → IntegerObservable) (p : ℝ) : Prop := ∀ P ∈ S.W, ∃ E : PrimePowerApproximation A n P 𝒜, ModApprox ((P.1 : ℕ) ^ n) Z E p
def IsFrameApproximationAtPrime (P : A.pairConsistencyIndicator) (Z : 𝒜 → IntegerObservable) (w : σ → 𝒜 → A.CoordPolynomial) (a : σ × Fin n → ℝ≥0) (y : A.M.F)
    (e p : ℝ) : Prop :=
  IsFrameAtPrime P w ∧ ∀ E : PrimePowerApproximation A n P 𝒜, ModApprox ((P.1 : ℕ) ^ n) Z E p →
      dist (A.reduceFiltration P y) (S.point2 w a P E) ≤ e
def IsWittRepresentation (Z : 𝒜 → IntegerObservable) (w : σ → 𝒜 → A.CoordPolynomial) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.ForMostGoodPrimes m fun P => S.IsFrameApproximationAtPrime P Z w a y e p
def HasIndependentInvariantApprox (I : Finset CoordSlot) (y : A.M.F) (δ e m : ℝ) : Prop :=
  S.ForMostGoodPrimes m fun P => ∃ (Γ : Type) (E : SampleDomain → Γ) (x : (A.upper_companion P).M.F), Indep E (PrimeCoordinates.restrictTo I) ∧
    (∀ h : finiteRenamingGroup, rename2 h E = E → h • x = x) ∧ (∀ g : finiteRenamingGroup, Indep (rename2 g E) E → dist x (g • x) ≤ δ) ∧
        dist (A.reduceFiltration P y) x ≤ e
def HasModApproxInvariantApprox (F : 𝒜 → IntegerObservable) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.ForMostGoodPrimes m fun P => ∀ E : PrimePowerApproximation A n P 𝒜, ModApprox ((P.1 : ℕ) ^ n) F E p →
    ∃ x : (A.upper_companion P).M.F, (∀ h : finiteRenamingGroup, (∀ α, rename2 h (E α) = E α) → h • x = x) ∧ dist (A.reduceFiltration P y) x ≤ e
def GridBoundary (I : Finset CoordSlot) (F : 𝒜 → IntegerObservable) (g : finiteRenamingGroup) (p m : ℝ) : Prop :=
  S.ForMostGoodPrimes m fun P => ∃ E : PrimePowerApproximation A n P 𝒜, ModApprox ((P.1 : ℕ) ^ n) F E p ∧
      Indep (fun ω α => rename2 g (E α) ω) (PrimeCoordinates.restrictTo I)
structure FunctionalBounds (I : Finset CoordSlot) (Φ : A.M.F → ℝ) {j : ℕ} (h : Fin j → finiteRenamingGroup) (a₀ a₁ a' μ : ℝ) :
    Prop where
  box : ∀ y z : A.M.F, S.ActiveKeysBounded y → S.ActiveKeysBounded z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : finiteRenamingGroup) (y : A.M.F), E.HasBoundedFibers.IsRenamingAwayFrom I g → S.ActiveKeysBounded y → Φ y - a' * norm2 y.centerByFirstMoment ≤ Φ (g • y)
  le : ∀ (y : A.M.F) (ε : ℝ), S.ActiveKeysBounded y → 0 ≤ ε → (∀ l, dist y (h l • y) ≤ ε) → Φ y ≤
      a₀ * norm2 y.centerByFirstMoment + a₁ * ε
end IntervalDimensionModel

variable {A : LocalExpansionData} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
def blockMinGramForm (S : IntervalDimensionModel A n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * blockMinGram σ n S.κ x y * b y
def weightDist (S : IntervalDimensionModel A n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(blockMinGramForm S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

end ArithmeticCore.NumberFields.SlopeEstimates
