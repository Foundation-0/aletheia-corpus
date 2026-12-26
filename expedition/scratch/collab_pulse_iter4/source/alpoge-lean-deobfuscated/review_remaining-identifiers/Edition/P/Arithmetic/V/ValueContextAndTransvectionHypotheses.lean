/- Reading edition
Defines the numerical context, bounded Witt representations, and transvection hypotheses
governing prime power displacement and shifted relations between filtration steps.
-/

import P.Arithmetic.F.FrobeniusDataAndParameterBounds
import P.Arithmetic.I.IndependentApproximationAndRenaming
import P.Arithmetic.L.LocalDegreeAndFiltrationFunctionals
import P.Arithmetic.I.InfiniteDepthLatticeModel

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta

structure ValueContext {A : ArithmeticModel} (d : DegreeTheory A) (n : ℕ) where
  S : PrimePowerApproximationData d n
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  hXAux : ℝ
  kernelMap : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  k : ℕ

def map_mem2 {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → IntegerObservable) : τ → IntegerObservable := fun β ω => φ (fun α => Z α ω) β
def coordinateShear2 {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ) (v : σ → ℤ) : σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0
def SeparatedByPoints {B σ : Type} (top bot : B → σ) : Prop := Function.Injective top ∧ ∀ β β', top β ≠ bot β'
def HasAdaptedRenamingWithSmallDisplacement {A : ArithmeticModel} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → IntegerObservable) (pt : A.X q) (φ : (σ → ℤ) → σ → ℤ) (p δ : ℝ) : Prop :=
  ∃ g : finiteRenamingGroup, IsAdapted (renameFamily2 g Z) (map_mem2 φ Z) p ∧ dist (g • pt) pt ≤ δ

namespace ValueContext
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (K : ValueContext d n)
def lam : ℝ := K.S.lam
def invLogPow (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
def L : ℝ := K.J / (K.Q : ℝ) ^ 13
def sig : ℝ := √K.S.κ'
def HasScaledBounds (c : ℕ) (y : A.M.F) : Prop := A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y (c * K.ρ) ∧ d.D y ≤ c * K.D₀
def UniformlyBounded (y : A.M.F) : Prop := LocalModels.IsIntegerStep y K.ρ₀ ∧ d.D y ≤ K.D₁
def TowerSandwichBounds (y : A.M.F) : Prop := A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y (K.Q ^ 10 * K.ρ) ∧ d.D y ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀
def WittRepresentable {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerObservable) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop :=
  K.HasScaledBounds c y ∧ IsWittRepresentation K.S Z a y e (i * K.π) (c * K.μ)
def affineHeight2 {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, GrowthScaleModels.weightedLevelMass n K.S.κ (fun j => a (α, j)) * z α

structure Admissible6 : Prop where
  Q_lower_bound : 100 ≤ K.Q
  bitsBound : 0 < n
  scaled_linear_term_le_fourth_pow : n ≤ K.Q
  powerBound3 : (K.Q : ℝ) ^ 60 ≤ K.J
  logEventually : (K.Q : ℝ) ^ 60 ≤ K.lam
  ackermannBound2 : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ K.S.κ' ∧ K.S.κ' ≤ 2 / 5 * K.lam ^ 2
  firstStandardForm : 0 ≤ K.S.firstStandardForm ∧ K.S.firstStandardForm * (K.Q : ℝ) ^ 2 ≤ K.invLogPow 60
  tr : K.S.translateWitt ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  sizeLogCost : 2 * K.S.c₀ * (K.S.depth5 : ℝ) ^ 2 ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 60 * K.ρ ≤ K.S.depth5 ∧ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ ≤ K.S.Db ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  levelBounds3 : 0 ≤ K.S.levelBounds3 ∧ K.S.levelBounds3 ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ
  width_params_exist : (K.Q : ℝ) ^ 60 * K.μ < K.S.W.card
  piBound2 : 0 < K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (-K.hXAux) ≤ K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (n * K.S.logP2 - K.hXAux) ≤ K.π
  xs2 : 0 ≤ K.hXAux ∧ 0 ≤ K.S.logP2 ∧ K.hXAux + K.S.logP2 ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 2 * K.hXAux ≤ K.kernelMap ∧ K.kernelMap ≤ 2 * (K.J / (K.Q : ℝ) ^ 12)
  sizes : K.hXAux ∈ K.S.sizes ∧ ∀ i : ℕ, i ≤ K.Q ^ 13 + 1 → K.kernelMap + i * K.L ∈ K.S.sizes
  joinShiftedUnit : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : 2 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀

def hasBoundedWittRepresentatives : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerObservable) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  (∀ α, z α ∈ K.S.sizes ∧ Sized2 (Z α) (z α) 0) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.UniformlyBounded y ∧ K.WittRepresentable Z a y (K.invLogPow 60) 100 1 ∧ d.D y ≤ K.affineHeight2 z a + K.invLogPow 60 * K.lam * K.J
structure TransvectionHypotheses {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerObservable) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) : Prop where
  hCoordFamily : JointLawApproximation Z z 0
  hundred_le_lam : ∀ δ, K.hXAux ≤ z δ
  card : Fintype.card σ ≤ K.Q ^ 15
  ne : α ≠ γ
  widthGap : z γ + K.hXAux ≤ z α
  hCardBound4 : K.UniformlyBounded y
  shifted_power_root_bound : K.WittRepresentable Z a y (K.invLogPow 60) 100 1
  isPairCompatible : InterlacingTails (fun j => a (α, j)) fun j => a (γ, j)
  sum : ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28
def hasPrimePowerTransvectionControl : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerObservable) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
  (y : A.M.F), K.TransvectionHypotheses Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ u : ℕ, (u : ℝ) ≤ Real.exp K.J → K.WittRepresentable (transvectionElem Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.invLogPow 60)) 98 2) ∧
    K.S.ForMostGoodPrimes K.μ fun q => ∀ m : ℕ, dist ((A.pl q).centeredLift ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0))
      ((A.pl q).centeredLift ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h ((q : ℕ) ^ m))) ≤ m * K.invLogPow 60
def hasShiftedTransvectionBound : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerObservable) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
  (y : A.M.F), K.TransvectionHypotheses Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ s : ℕ, (s : ℝ) ≤ Real.exp (3 * K.J) →
      K.WittRepresentable (transvectionElem Z α γ 1 (-(s : ℤ))) ((K.k : ℝ≥0) • a) (h s) (K.k * (2 * K.invLogPow 60)) 98 2) ∧
    ∀ (s u G L : ℕ) (a₀ : ℤ), 0 < s → u ∣ s → 0 < L → ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + L ∧
      L * Preliminaries.weightedShiftedRelation A u G ((h 0).step c) ((h s).step ((c : ℝ) - G * K.k)) ≤ K.k * d.D y - d.D (h 0) + K.J
structure Std : Prop where
  num : K.Admissible6
  lift16 : K.hasBoundedWittRepresentatives
  step : K.hasPrimePowerTransvectionControl
  con : K.hasShiftedTransvectionBound
end ValueContext

def baseSize (J t : ℝ) (Q : ℕ) : ℝ := J / (Q : ℝ) ^ 12 + 2 * t ^ 2
open Classical in
def sizeGrid (J t : ℝ) (Q : ℕ) : Finset ℝ :=
  insert (t ^ 2) ((Finset.range (Q ^ 13 + 2)).image fun i : ℕ => baseSize J t Q + i * (J / (Q : ℝ) ^ 13))
def frameValueContext {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) (b : ℕ) (J t : ℝ) (Q : ℕ) : ValueContext d n where
  S := S
  J := J
  Q := Q
  π := J ^ (-1 / 2 : ℝ)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  hXAux := t ^ 2
  kernelMap := baseSize J t Q
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := ⌊t ^ (b + 16)⌋₊
  k := Q ^ 122
structure FrameReduction {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n) (b C : ℕ) (J t : ℝ) (Q : ℕ) : Prop where
  num : ParameterSet S b J t
  hundred_le_lam : ContainsSpecialLinear2 n b C S.c₀ J t
  Q_lower_bound : 100 ≤ Q
  bitsBound : 0 < n
  scaled_linear_term_le_fourth_pow : n ≤ Q
  t_lower_bound : (Q : ℝ) ^ 200 ≤ t
  sizes : S.sizes = sizeGrid J t Q

end ArithmeticCore.E.InfiniteDepthScaling
