/- Reading edition
Defines laws for transferring approximations and Witt representations through coordinate
operations, controlling distances and degrees, and deriving quantitative grading and mass
estimates.
-/

import P.Arithmetic.P.PrimewiseWittRepresentations

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.DegreeCompatible
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

def GradedFamilyOfGeodesicProfile : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntegerObservable) (z : σ → ℝ) (π : ℝ),
    JointLawApproximation Z z π → StructuralData S Z (π + ∑ α, 2 * Real.exp (n * S.logP2 - z α)) 0

def GradedFamilyTransvection : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntegerObservable) (p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    StructuralData S Z p m → α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T → StructuralData S (transvectionElem Z α γ β χ) p (m + 2 * T)

def GradedFamilyMatrixTransfer : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → IntegerObservable) (p m m' : ℝ) (M : Matrix τ σ ℤ),
    StructuralData S Z p m → S.ForMostGoodPrimes m' (fun P => Function.Surjective
            (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVec) →
    StructuralData S (fun β ω => ∑ α, M β α * Z α ω) p (m + m')

def HeightTransfer2 : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) (y y' : A.M.F), S.ActiveKeysBounded y → S.ActiveKeysBounded y' →
    S.ForMostGoodPrimes S.levelBounds3 fun P => A.localBoxDefect P y y' ≤ S.η ∧
      dist (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') ≤ S.translateWitt ∧
      dist y y' ≤ dist (A.reduceFiltration P y) (A.reduceFiltration P y') + S.translateWitt ∧
      pairing2 (A.reduceFiltration P y) (A.reduceFiltration P y') ≤ pairing2 y y' + S.translateWitt ^ 2 / 2

def PrimePowerCombinationBounds : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      IntegerObservable) (P : Nat.Primes) (E E' : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (p p' : ℝ) (a : σ × Fin n → ℝ≥0),
    P ∈ S.W → ModApprox ((P : ℕ) ^ n) Z E p → ModApprox ((P : ℕ) ^ n) Z E' p' → p + p' ≤ 1 / 2 →
    dist (S.ζ P E a) (S.ζ P E' a) ≤ (∑ x, (a x : ℝ)) * S.entropyErrorBound (p + p')

def CombinationGramIdentities : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (P : Nat.Primes) (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (a b : σ × Fin n → ℝ≥0),
    P ∈ S.W → Uniform2 (fun ω α => E α ω) →
    dist (S.ζ P E a) (S.ζ P E b) = weightDist S a b ∧ norm2 (S.ζ P E a) = weightDist S a 0 ∧
      pairing2 (S.ζ P E a) (S.ζ P E b) = blockMinGramForm S (fun x => (a x : ℝ)) fun x => (b x : ℝ)

def GramDistanceBlockBound : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a b : σ × Fin n → ℝ≥0),
    weightDist S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2

def RenamingCombinationConsequences : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntegerObservable) (z : σ → ℝ) (π p : ℝ) (α : σ) (j : Fin n) (ξ : ℝ≥0),
    z α ∈ S.sizes → LawApproximation (Z α) (z α) π → S.scale25 + π + p ≤ 1 / 2 →
    ∃ y, A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y (⌈(ξ : ℝ) * S.floorLe⌉₊ + 1) ∧
      d.D y ≤ ξ * ((1 + S.hL) * ((j : ℕ) + 1) * S.κ * z α + S.bounds_spec) ∧
      ∀ P ∈ S.W, ∀ E, ModApprox ((P : ℕ) ^ n) Z E p →
        dist (A.reduceFiltration P y) (S.ζ P E (Pi.single (α, j) ξ)) ≤ ξ * (S.eL + S.entropyErrorBound (S.scale25 + π + p)) + 2

def LogWeightedPrimeTransfer : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntegerObservable) (z : σ → ℝ) (π p : ℝ) (a : σ × Fin n → ℝ≥0) (r : ℕ),
    (∀ α, z α ∈ S.sizes ∧ LawApproximation (Z α) (z α) π) → (∀ x, ⌈(a x : ℝ) * S.floorLe⌉₊ + 1 ≤ r) →
    Fintype.card (σ × Fin n) * r ≤ S.depth5 → S.scale25 + π + p ≤ 1 / 2 →
    ∃ y, A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y (Fintype.card (σ × Fin n) * r) ∧ d.D y ≤ weightedDegreeBudget S z a ∧
      IsWittRepresentation S Z a y ((∑ x, (a x : ℝ)) * (S.eL + S.entropyErrorBound (S.scale25 + π + p)) + Fintype.card (σ × Fin n) *
          (2 + S.translateWitt)) p
        (2 * weightedDegreeBudget S z a / S.η)

def CombinationActionLaws : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a : σ × Fin n → ℝ≥0), IsEquivariant S (fun P E => S.ζ P E a) ∧ IsEquivariant S fun P E => S.ζ' P E a

def ApproximationMono : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntegerObservable) (w : PrimewiseCoordinateMap A n σ) (y : A.M.F) (e p m : ℝ) (e' p' m' : ℝ), ApproximatesOnMostPrimes S Z w y e p m → e ≤
          e' → p' ≤ p → m ≤ m' → ApproximatesOnMostPrimes S Z w y e' p' m'

def ApproximationCentering : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntegerObservable) (w : PrimewiseCoordinateMap A n σ) (y : A.M.F) (e p m : ℝ), ApproximatesOnMostPrimes S Z w y e p m →
          ApproximatesOnMostPrimes S Z (fun P E => (w P E).centerByFirstMoment) y.centerByFirstMoment e p m

def UniformRenamingApproximation : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntegerObservable) (w : PrimewiseCoordinateMap A n σ) (y : A.M.F) (e p m : ℝ), ApproximatesOnMostPrimes S Z w y e p m → IsEquivariant S w →
          (∀ α, Loc (Z α)) →
    S.ForMostGoodPrimes m fun P => ∀ (g : finiteRenamingGroup) E, ModApprox ((P : ℕ) ^ n) (renameFamily2 g Z) E p →
        dist (A.reduceFiltration P (g • y)) (w P E) ≤ e

def ActionTransfer : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntegerObservable) (w : PrimewiseCoordinateMap A n σ) (y : A.M.F) (e p m : ℝ) (g : finiteRenamingGroup), ApproximatesOnMostPrimes S Z w y e p m →
          IsEquivariant S w → (∀ α, Loc (Z α)) → ApproximatesOnMostPrimes S (renameFamily2 g Z) w (g • y) e p m

def ApproximationAdaptedTransfer : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntegerObservable) (w : PrimewiseCoordinateMap A n σ) (y : A.M.F) (e p m : ℝ) (Z' : σ → IntegerObservable) (π : ℝ),
          ApproximatesOnMostPrimes S Z w y e p m → IsAdapted Z Z' π → ApproximatesOnMostPrimes S Z' w y e (p - π) m

def ApproximationChangeTarget : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntegerObservable) (w : PrimewiseCoordinateMap A n σ) (y : A.M.F) (e p m : ℝ) (y' : A.M.F) (e' : ℝ),
          ApproximatesOnMostPrimes S Z w y e p m → dist y' y ≤ e' → ApproximatesOnMostPrimes S Z w y' (e + e') p m

def ApproximationChangeFamily : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      IntegerObservable) (w : PrimewiseCoordinateMap A n σ) (y : A.M.F) (e p m : ℝ) (w' : PrimewiseCoordinateMap A n σ) (e' : ℝ), ApproximatesOnMostPrimes S Z w y e p m →
    (∀ P ∈ S.W, ∀ E, Uniform2 (fun ω α => E α ω) → dist (w P E) (w' P E) ≤ e') →
        ApproximatesOnMostPrimes S Z w' y (e + e') p m

def CoordinateTransferPrecondition : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → IntegerObservable) (Y : τ → IntegerObservable) (v : PrimewiseCoordinateMap A n τ)
      (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    ApproximatesOnMostPrimes S Y v y e p m →
    S.ForMostGoodPrimes m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (Z α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Y β ω : ZMod ((P : ℕ) ^ n))) →
    ApproximatesOnMostPrimes S Z (fun P E => v P fun β ω => Φ P (fun α => E α ω) β) y e p (m + m')

def PairedHeightTransfer : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      IntegerObservable) (w : PrimewiseCoordinateMap A n σ) (y : A.M.F) (e p m : ℝ) (w' : PrimewiseCoordinateMap A n σ) (y' : A.M.F) (e' m' : ℝ),
    ApproximatesOnMostPrimes S Z w y e p m → ApproximatesOnMostPrimes S Z w' y' e' p m' → S.ActiveKeysBounded y → S.ActiveKeysBounded y' →
    ApproximatesOnMostPrimes S Z (fun P E => w P E ⊞₂ w' P E) (y ⊞₂ y') (e + e' + S.translateWitt) p (m + m' + S.levelBounds3)

def ApproximationDistanceWitness : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      IntegerObservable) (w : PrimewiseCoordinateMap A n σ) (y : A.M.F) (e p m : ℝ) (w' : PrimewiseCoordinateMap A n σ) (y' : A.M.F) (e' m' m'' : ℝ),
    ApproximatesOnMostPrimes S Z w y e p m → ApproximatesOnMostPrimes S Z w' y' e' p m' → S.ActiveKeysBounded y → S.ActiveKeysBounded y' → StructuralData S Z p m'' →
    m + m' + m'' + S.levelBounds3 < S.W.card →
    ∃ P ∈ S.W, ∃ E, Uniform2 (fun ω α => E α ω) ∧ |dist y y' - dist (w P E) (w' P E)| ≤ e + e' + S.translateWitt

def WittRepresentationCentering : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntegerObservable) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    IsWittRepresentation S Z a y e p m → IsWittRepresentation S Z a y.centerByFirstMoment e p m

def WittRepresentationZeroExtension : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ ↪ σ) (Z : σ → IntegerObservable) (a : σ × Fin n → ℝ≥0)
      (y : A.M.F) (e p m : ℝ),
    IsWittRepresentation S (Z ∘ i) (fun x => a (i x.1, x.2)) y e p m → (∀ x, x.1 ∉ Set.range i → a x = 0) →
        IsWittRepresentation S Z a y e p m

def WittRepresentationTransvection : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntegerObservable) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        (∀ l, tailWeight (fun j => a (α, j)) l ≤ tailWeight (fun j => a (γ, j)) l) →
    (IsWittRepresentation S Z a y e p m → IsWittRepresentation S (transvectionElem Z α γ β χ) a y e p (m + 2 * T)) ∧
      (IsWittRepresentation S (transvectionElem Z α γ β χ) a y e p m → IsWittRepresentation S Z a y e p (m + 2 * T))

def WittRepresentationDiagonalScaling : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntegerObservable) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (β : σ → ℤ) (T : ℝ),
    IsWittRepresentation S Z a y e p m → ∏ α, β α ≠ 0 → |((∏ α, β α : ℤ) : ℝ)| ≤ Real.exp T →
    IsWittRepresentation S (fun α ω => β α * Z α ω) a y e p (m + 2 * T)

def WittRepresentationAddition : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntegerObservable) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
    IsWittRepresentation S Z a y e p m → IsWittRepresentation S Z b y' e' p m' → S.ActiveKeysBounded y → S.ActiveKeysBounded y' →
    IsWittRepresentation S Z (a + b) (y ⊞₂ y') (e + e' + S.translateWitt) p (m + m' + S.levelBounds3)

def WittRepresentationSmul : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntegerObservable) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0),
    IsWittRepresentation S Z a y e p m → IsWittRepresentation S Z (ξ • a) (ξ • y) (ξ * e) p m

def WittDistanceAndGramBounds : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntegerObservable) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    IsWittRepresentation S Z a y e p m → IsWittRepresentation S Z b y' e' p m' → S.ActiveKeysBounded y → S.ActiveKeysBounded y' → StructuralData S Z p m'' →
    m + m' + m'' + S.levelBounds3 < S.W.card →
    |dist y y' - weightDist S a b| ≤ e + e' + S.translateWitt ∧
      |pairing2 y y' - blockMinGramForm S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
               e * weightDist S b 0 + e' * norm2 y + S.translateWitt ^ 2 / 2

def FunctionTransfer : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntegerObservable) (w : PrimewiseCoordinateMap A n σ) (y : A.M.F) (e p m : ℝ) (f : A.M.F → A.M.F)
      (localMap2 : ∀ P : Nat.Primes, (A.res P).M.F → (A.res P).M.F),
    (∀ P ∈ S.W, LipschitzWith 1 (localMap2 P)) → (∀ P ∈ S.W, ∀ x, A.reduceFiltration P (f x) = localMap2 P (A.reduceFiltration P x)) →
    ApproximatesOnMostPrimes S Z w y e p m → ApproximatesOnMostPrimes S Z (fun P E => localMap2 P (w P E)) (f y) e p m

def JointEstimateCombination : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntegerObservable) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    IsWittRepresentation S Z a y e p m → IsWittRepresentation S Z b y' e' p m' → S.ActiveKeysBounded y → S.ActiveKeysBounded y' → StructuralData S Z p m'' →
    m + m' + m'' + S.levelBounds3 < S.W.card →
    |pairing2 y.centerByFirstMoment y'.centerByFirstMoment - blockMinGramForm S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
             e * weightDist S b 0 + e' * norm2 y + S.translateWitt ^ 2 / 2 + e * e'

def WittNormAndFirstMomentBounds : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntegerObservable) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m m'' : ℝ),
    IsWittRepresentation S Z a y e p m → StructuralData S Z p m'' → m + m'' < S.W.card →
    |norm2 y - weightDist S a 0| ≤ e ∧ |norm2 y.centerByFirstMoment - weightDist S a 0| ≤ e ∧ |y.firstMoment| ≤ e

def WittAlternateCombinationApprox : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntegerObservable) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    IsWittRepresentation S Z a y e p m → ApproximatesOnMostPrimes S Z (fun P E => S.ζ' P E a) y (e + S.firstStandardForm * ∑ x, (a x : ℝ)) p m

def DegreeRenamingInvariance : Prop :=
  ∀ {A : ArithmeticModel} (d : DegreeTheory A) (y : A.M.F) (R : ℕ) (g : finiteRenamingGroup), A.isFiniteBasic y → LocalModels.IsIntegerStep y R →
    A.isFiniteBasic (g • y) ∧ LocalModels.IsIntegerStep (g • y) R ∧ d.D (g • y) = d.D y

def DegreeNatScalingBound : Prop :=
  ∀ {A : ArithmeticModel} (d : DegreeTheory A) (y : A.M.F) (R k : ℕ), A.isFiniteBasic y → LocalModels.IsIntegerStep y R →
    A.isFiniteBasic ((k : ℝ≥0) • y) ∧ LocalModels.IsIntegerStep ((k : ℝ≥0) • y) (k * R) ∧ d.D ((k : ℝ≥0) • y) ≤ k * d.D y

def DegreeTransferLaws : Prop :=
  GradedFamilyOfGeodesicProfile ∧ GradedFamilyTransvection ∧ GradedFamilyMatrixTransfer ∧ HeightTransfer2 ∧ PrimePowerCombinationBounds ∧ CombinationGramIdentities ∧ GramDistanceBlockBound ∧ RenamingCombinationConsequences ∧ LogWeightedPrimeTransfer ∧ CombinationActionLaws ∧
  ApproximationMono ∧ ApproximationCentering ∧ UniformRenamingApproximation ∧ ActionTransfer ∧ ApproximationAdaptedTransfer ∧ ApproximationChangeTarget ∧ ApproximationChangeFamily ∧ CoordinateTransferPrecondition ∧ PairedHeightTransfer ∧
      ApproximationDistanceWitness ∧
  WittRepresentationCentering ∧ WittRepresentationZeroExtension ∧ WittRepresentationTransvection ∧ WittRepresentationDiagonalScaling ∧ WittRepresentationAddition ∧ WittRepresentationSmul ∧ WittDistanceAndGramBounds ∧ WittNormAndFirstMomentBounds ∧ WittAlternateCombinationApprox ∧
      FunctionTransfer ∧ JointEstimateCombination ∧ DegreeRenamingInvariance ∧ DegreeNatScalingBound

def GeodesicGradingEstimate : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → IntegerObservable) (z : σ → ℝ) (π : ℝ),
    ParameterSet S b J t → LargeParameterBounds n b C S.c₀ J t → JointLawApproximation Z z π → (∀ α, t ^ 2 ≤ z α) → (Fintype.card σ : ℝ) ≤ J →
    StructuralData S Z (π + J⁻¹) 0

def WittMassEstimate : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → IntegerObservable) (z : σ → ℝ) (π : ℝ) (a : σ × Fin n → ℝ≥0),
    ParameterSet S b J t → LargeParameterBounds n b C S.c₀ J t → (∀ α, z α ∈ S.sizes ∧ LawApproximation (Z α) (z α) π) → π ≤
            J ^ (-1 / 2 : ℝ) →
    ((Fintype.card σ : ℝ) * n ≤ t ^ 7) → ∑ x, (a x : ℝ) ≤ t ^ 3 →
    ∃ y, A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y ⌊t ^ (b + 16)⌋₊ ∧ S.ActiveKeysBounded y ∧
      d.D y ≤ (1 + 3 / √(t)) * ∑ α, weightedLevelMass n S.κ (fun j => a (α, j)) * z α +
          (S.lam : ℝ) ^ 2 * J / t ^ 13 ∧
      IsWittRepresentation S Z a y (S.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5)

def DegreeTransferConsequences : Prop := GeodesicGradingEstimate ∧ WittMassEstimate

end ArithmeticCore.E.DegreeCompatible
