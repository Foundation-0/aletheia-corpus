/- Reading edition
Defines graded families, equivariant coordinate maps, primewise approximations, and Witt
representations, together with a coefficient Gram form, its associated distance, and a
weighted degree budget.
-/

import P.Arithmetic.F.FrobeniusParametersAndExceptionalPrimes
import P.Arithmetic.C.CoupledRandomIntegerVectorDefinitions

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.DegreeCompatible
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

def StructuralData (S : PrimePowerApproximationData d n) (Z : σ → IntegerObservable) (p m : ℝ) : Prop :=
  S.ForMostGoodPrimes m fun P => ∃ E, ModApprox ((P : ℕ) ^ n) Z E p

abbrev PrimewiseCoordinateMap (A : ArithmeticModel) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → SampleDomain → ZMod ((P : ℕ) ^ n)) → (A.res P).M.F

def IsEquivariant (S : PrimePowerApproximationData d n) (w : PrimewiseCoordinateMap A n σ) : Prop :=
  ∀ P ∈ S.W, ∀ E (g : finiteRenamingGroup), Uniform2 (fun ω α => E α ω) → g • w P E = w P fun α => rename2 g (E α)

def ApproximatesOnMostPrimes (S : PrimePowerApproximationData d n) (Z : σ → IntegerObservable) (w : PrimewiseCoordinateMap A n σ) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.ForMostGoodPrimes m fun P => ∀ E, ModApprox ((P : ℕ) ^ n) Z E p → dist (A.reduceFiltration P y) (w P E) ≤ e

def IsWittRepresentation (S : PrimePowerApproximationData d n) (Z : σ → IntegerObservable) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  ApproximatesOnMostPrimes S Z (fun P E => S.ζ P E a) y e p m

def blockMinGramForm (S : PrimePowerApproximationData d n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * blockMinGram σ n S.κ x y * b y

def weightDist (S : PrimePowerApproximationData d n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(blockMinGramForm S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

def weightedDegreeBudget (S : PrimePowerApproximationData d n) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, (a x : ℝ) * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.bounds_spec) +
    Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.depth5 : ℝ) ^ 2)

end ArithmeticCore.E.DegreeCompatible
