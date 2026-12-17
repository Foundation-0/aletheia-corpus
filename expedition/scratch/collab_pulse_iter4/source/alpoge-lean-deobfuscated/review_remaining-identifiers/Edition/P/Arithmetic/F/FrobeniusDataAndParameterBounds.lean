/- Reading edition
Defines approximation data for combinations modulo prime powers, admissible parameter ranges,
exceptional prime bounds, and error terms involving degree, width and binary entropy.
-/

import P.Arithmetic.I.IntegerCoordinateLawsAndModularApproximation
import P.Arithmetic.P.PlainLimitDataAndScaleGrowth
import P.PrimeCoordinates.M.ModularBoxesAndUniformIntegerApproximations
import P.Auxiliary.D.DisjointPrimeBlocksWithBoundedLog
import P.Auxiliary.Z.ZetaSingletonAndTruncationLemmas
import P.Auxiliary.F.FiniteFieldSchemeShearEstimates
import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLattices

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels AuxiliaryTheory.GrowthScaleModels.ScaleAssembly MetricCone

structure PrimePowerApproximationData {A : ArithmeticModel} (d : DegreeTheory A) (n : ℕ) where
  c₀ : ℝ
  hA : d.DegreeEstimates c₀
  W : Finset Nat.Primes
  pmin : ℕ
  logP2 : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ logP2
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  kappa_nonneg3 : 0 ≤ κ
  firstStandardForm : ℝ
  ζ : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n
  scheme_tensor_admissible : ∀ P ∈ W, PrimePowerCombinationLaws (ζ P) κ κ₁ lam
  unit : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) a
    (β : σ → (ZMod ((P : ℕ) ^ n))ˣ), Uniform2 (fun ω α => E α ω) → ζ P (fun α ω => β α * E α ω) a = ζ P E a
  exact : ∀ P ∈ W, CoordinateModels.IsAdmissibleZeta (ζ' P) κ'
  controlled_approx_of_same_point : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    Uniform2 (fun ω α => E α ω) → dist (ζ' P E a) (ζ P E a) ≤ firstStandardForm * ∑ q, (a q : ℝ)
  scaled_bound : ℕ → ℝ → ℝ
  covers4 : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ pmin → CoordinateUpdateGramBound (ζ P) κ α γ a k (scaled_bound k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  sizes_nonneg : ∀ z ∈ sizes, 0 ≤ z
  step_le : ℕ
  hL : ℝ
  bounds_spec : ℝ
  eL : ℝ
  scale25 : ℝ
  lift : ℝ → Fin n → A.M.F
  lift_spec3 : ∀ z ∈ sizes, ∀ j : Fin n, A.isFiniteBasic (lift z j) ∧ LocalModels.IsIntegerStep (lift z j) step_le ∧
    d.D (lift z j) ≤ (1 + hL) * ((j : ℕ) + 1) * κ * z + bounds_spec ∧
    ∀ P ∈ W, ∃ E, ModApprox ((P : ℕ) ^ n) (fun _ : Unit => PrimeCoordinates.centeredCoord z 0) E scale25 ∧
      dist (A.reduceFiltration P (lift z j)) (ζ P E (Pi.single ((), j) 1)) ≤ eL
  depth5 : ℕ
  Db : ℝ
  η : ℝ
  one_le : 1 ≤ depth5
  inv_sq_pos : 0 < η

namespace PrimePowerApproximationData
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n)

def ActiveKeysBounded (y : A.M.F) : Prop := A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y S.depth5 ∧ d.D y ≤ S.Db
def levelBounds3 : ℝ := 4 * (S.Db + S.c₀ * (S.depth5 : ℝ) ^ 2) / S.η
def translateWitt : ℝ := √(8 * S.depth5 * S.η)
def entropyErrorBound (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.logP2))
def ForMostGoodPrimes (m : ℝ) (q : Nat.Primes → Prop) : Prop := ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.W, P ∉ B → q P
end PrimePowerApproximationData

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ}
structure ParameterSet (S : PrimePowerApproximationData d n) (b : ℕ) (J t : ℝ) : Prop where
  card : J ^ 9 / 2 ≤ S.W.card
  joinShiftedUnit : ∀ P ∈ S.W, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  pmin : J ^ 10 ≤ S.pmin
  logP2 : S.logP2 = 11 * t
  c₀ : S.c₀ ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  ackermannBound2 : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧ S.κ' ≤ 2 / 5 * (S.lam : ℝ) ^ 2
  firstStandardForm : 0 ≤ S.firstStandardForm ∧ S.firstStandardForm ≤ √(2 * n) * S.lam / t ^ 2
  scaled_bound : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J → 0 ≤ S.scaled_bound k s ∧ S.scaled_bound k s ≤ n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  step_le : (S.step_le : ℝ) ≤ t ^ (b + 5)
  hL : S.hL = 3 / √(t)
  bounds_spec : 0 ≤ S.bounds_spec ∧ S.bounds_spec ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  eL : S.eL ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  scale25 : 0 ≤ S.scale25 ∧ S.scale25 ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  depth5 : S.depth5 = ⌊J ^ (1 / 4 : ℝ)⌋₊
  Db : S.Db = J ^ 3
  η : S.η = J⁻¹ ^ 2
end ArithmeticCore.E
