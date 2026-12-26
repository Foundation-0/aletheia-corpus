/- Reading edition
Defines layered coordinate chains, weighted representations, prime frames, and
admissibility conditions for evaluating stage data and comparing their reductions at other
primes.
-/

import P.Arithmetic.V.ValueContextAndTransvectionHypotheses
import P.Auxiliary.S.SingleLevelElementsAndShearBounds

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

structure RectangleRepresentation (K : ValueContext d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  dep_bounds : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (SignedDigitExpansion dep) ≤ K.Q

def scaledCoordWeight {n : ℕ} (o i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) = o then i else if (j : ℕ) < o then 1 else 0

section DepthSection
variable (K : ValueContext d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
abbrev DigitLayerIndex : Type := SignedDigitExpansion dep × Fin (K.Q ^ 13 + 1)
abbrev LayeredIndex : Type := DigitLayerIndex K dep ⊕ IsPlaneNorm dep
def slotExponent (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
def chainIndex (β : SignedDigitExpansion dep) : ℕ → LayeredIndex K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)
def budget : LayeredIndex K dep → ℝ
  | .inl x => K.kernelMap + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.kernelMap
  | .inr (_, true) => K.hXAux
def activeLayerWeight (x : DigitLayerIndex K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ slotExponent K τ (G.SignedDigitExpansion.slot x.1.1) then scaledCoordWeight (G.SignedDigitExpansion.depth3 x.1.1) ((x.1.2 : ℕ) + 1) x.2 else 0
def prodA : LayeredIndex K dep × Fin n → ℝ≥0
  | (.inl x, j) => activeLayerWeight K dep τ (x, j)
  | (.inr _, _) => 0
def action2 : LayeredIndex K dep × Fin n → ℝ≥0
  | (.inl x, j) => activeLayerWeight K dep τ (x, j)
  | (.inr (β, false), j) => scaledCoordWeight (G.SignedDigitExpansion.depth3 β) 0 j
  | (.inr (_, true), _) => 0
def base_proof : IsPlaneNorm dep → LayeredIndex K dep
  | (β, false) => chainIndex K dep β (slotExponent K τ (G.SignedDigitExpansion.slot β))
  | (β, true) => .inr (β, true)
def exceptionRateNNReal (ω : ι → ℝ≥0) : IsPlaneNorm dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.SignedDigitExpansion.slot β) = τ (G.SignedDigitExpansion.slot β) then scaledCoordWeight (G.SignedDigitExpansion.depth3 β) (slotExponent K τ (G.SignedDigitExpansion.slot β)) j else 0
  | ((_, false), _) => 0
def rightLayerWeights (ω : ι → ℝ≥0) : LayeredIndex K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => exceptionRateNNReal K dep τ ω (x, j)
def chainPowerSum (u : ℤ) (v : LayeredIndex K dep → ℤ) : LayeredIndex K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ slotExponent K τ (G.SignedDigitExpansion.slot x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (chainIndex K dep x.1 k) else v (.inl x)
  | .inr x => v (.inr x)
def embeddedDigitShear (z : ι → ℤ) : (LayeredIndex K dep → ℤ) → LayeredIndex K dep → ℤ :=
  coordinateShear2 (fun β : SignedDigitExpansion dep => base_proof K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.SignedDigitExpansion.slot β)
def rightDigitShear (y : ι → ℤ) : (LayeredIndex K dep → ℤ) → LayeredIndex K dep → ℤ :=
  coordinateShear2 (fun β : SignedDigitExpansion dep => (Sum.inr (β, false) : LayeredIndex K dep)) (fun β => .inr (β, true)) fun β => y (G.SignedDigitExpansion.slot β)

structure boundedProductExpansion where
  I : Finset CoordSlot
  I' : Finset CoordSlot
  Z : LayeredIndex K dep → IntegerObservable
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  hDisjoint7 : Disjoint I I'
  hBasis16 : ∀ x, DependsOn (Z (.inl x)) (I : Set CoordSlot)
  hFinrankEq7 : ∀ x, DependsOn (Z (.inr x)) (I' : Set CoordSlot)
  hCoordFamily : JointLawApproximation Z (budget K dep) 0
  hFrameFixed2 : JointLawApproximation (Z ∘ base_proof K dep τ) (budget K dep ∘ base_proof K dep τ) 0
  hBase45 : K.WittRepresentable (Z ∘ Sum.inl) (activeLayerWeight K dep τ) y₀ (K.invLogPow 60) 100 1
  extension9 : K.WittRepresentable Z (prodA K dep τ) y₀ (K.invLogPow 60) 100 1
  hYp : K.UniformlyBounded yp ∧ K.WittRepresentable Z (action2 K dep τ) yp (K.invLogPow 60) 100 1
  thetaProp : ∀ ω, K.WittRepresentable (Z ∘ base_proof K dep τ) (exceptionRateNNReal K dep τ ω) (Θ ω) (K.invLogPow 60) 100 1
  consistency : ∀ ω, K.WittRepresentable Z (rightLayerWeights K dep τ ω) (Θ ω) (K.invLogPow 60) 100 1
variable {K dep τ}
def boundedProductExpansion.F (R : boundedProductExpansion K dep τ) : IsPlaneNorm dep → IntegerObservable := R.Z ∘ base_proof K dep τ
def boundedProductExpansion.point2 (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.pl q).centeredLift ((m : ℝ≥0) • R.y₀)
def boundedProductExpansion.towerSpan (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q := (A.pl q).centeredLift ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))
structure Good (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  mem : q ∈ K.S.W
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.hXAux
  step : ∀ (β : SignedDigitExpansion dep) (i : ℕ), i + 1 ≤ slotExponent K τ (G.SignedDigitExpansion.slot β) → HasAdaptedRenamingWithSmallDisplacement (A := A) (q := q) R.Z ((A.pl q).centeredLift ((m : ℝ≥0) • R.yp))
    (fun v => Function.update v (chainIndex K dep β (i + 1)) (v (chainIndex K dep β (i + 1)) + ((q : ℕ) : ℤ) ^ m * v (chainIndex K dep β i)))
    (K.π / (K.Q : ℝ) ^ 20) (m * K.invLogPow 59)
def boundedProductExpansion.DefectVanishesOn (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.localBoxDefect q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
def boundedProductExpansion.ForwardChain (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  HasAdaptedRenamingWithSmallDisplacement R.Z (R.point2 q m) (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) (K.π / 4) (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end DepthSection

section Laws
variable (K : ValueContext d n) {dep : ι → ℕ} (q : Nat.Primes) (SubmodulesInCoordinateSpan : ι → ℕ) (Λ : A.X q) (F : IsPlaneNorm dep → IntegerObservable)
def HasScaledCoefficientBound (z : ι → ℤ) : Prop := ∀ l, |(z l : ℝ)| ≤ ((q : ℕ) : ℝ) ^ SubmodulesInCoordinateSpan l * Real.exp (K.J / (K.Q : ℝ) ^ 12)
def HasBoundedPrimePowerFactorization (z : ι → ℤ) : Prop := ∃ y : ι → ℤ, (∀ l, |(y l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
  z = fun l => y l * ((q : ℕ) : ℤ) ^ SubmodulesInCoordinateSpan l
def LogWeightedDistanceBound : Prop := Real.log (q : ℕ) * dist Λ IntegrableChain.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
def NegLocalFiltrationValueUpperBound : Prop := ∀ (y : A.M.F) (e : ℝ), K.TowerSandwichBounds y → 0 ≤ e → HasBoundedFibers.HasModApproxInvariantApprox K.S F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -localFiltrationValue d q Λ y ≤ K.invLogPow 10 * K.J * norm2 y.centerByFirstMoment + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.invLogPow 40 * K.J
def LocalPairingAffineHeightLowerBound (finiteBlockFiltration : IsPlaneNorm dep → ℝ) : Prop := ∀ (N : ℕ) (s t : SignedDigitExpansion dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.WittRepresentable F ((N : ℝ≥0) • G.wt dep s t) y (N * K.invLogPow 50) 10 (K.Q ^ 10) →
  N * (K.affineHeight2 finiteBlockFiltration (G.wt dep s t) - K.invLogPow 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.pl q).b y Λ
def HasSmallAdaptedShears : Prop := ∀ z, HasBoundedPrimePowerFactorization K q SubmodulesInCoordinateSpan z →
  ∃ h : finiteRenamingGroup, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.invLogPow 10 * K.J ∧ IsAdapted (renameFamily2 h F) (G.survives dep z F) K.π
def HasWeightedPointBounds (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.WittRepresentable F (G.wt dep 0 fun β => ω (G.SignedDigitExpansion.slot β)) x (K.invLogPow 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (norm2 x.centerByFirstMoment + K.invLogPow 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.pl q).b v Λ + K.J * pairing2 v.centerByFirstMoment x.centerByFirstMoment - K.invLogPow 10 * K.J * norm2 v.centerByFirstMoment ≤ Real.log (q : ℕ) * (A.pl q).b v p
end Laws

structure LocalGeodesicModel (K : ValueContext d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : IsPlaneNorm dep → IntegerObservable
  finiteBlockFiltration : IsPlaneNorm dep → ℝ
  SubmodulesInCoordinateSpan : ι → ℕ
  mv : (ι → ℤ) → finiteRenamingGroup
  mem : q ∈ K.S.W
  volume3 : (A.pl q).relativeVolume Λ = 0
  hCoordFamily : JointLawApproximation F finiteBlockFiltration 0
  size : ∀ α, finiteBlockFiltration α ∈ K.S.sizes ∧ K.hXAux ≤ finiteBlockFiltration α
  widthGap : ∀ β, finiteBlockFiltration (β, true) + K.hXAux ≤ finiteBlockFiltration (β, false)
  hMax2 : ∀ l, τ l * K.J ≤ SubmodulesInCoordinateSpan l * Real.log (q : ℕ) ∧ SubmodulesInCoordinateSpan l * Real.log (q : ℕ) ≤ 2 * K.J
  actOn_zero : mv 0 = 1
  hAdapted9 : ∀ z, HasScaledCoefficientBound K q SubmodulesInCoordinateSpan z → IsAdapted (renameFamily2 (mv z) F) (G.survives dep z F) K.π
  distBound2 : LogWeightedDistanceBound K q Λ
  top : NegLocalFiltrationValueUpperBound K q Λ F
  auxiliary_structure_of_components : LocalPairingAffineHeightLowerBound K q Λ F finiteBlockFiltration
  small : HasSmallAdaptedShears K q SubmodulesInCoordinateSpan Λ F

def linear_theta_comparison {dep : ι → ℕ} {N : ℕ} (q : ℕ) (SubmodulesInCoordinateSpan : ι → ℕ) (z : ι → ℤ) (E : IsPlaneNorm dep → SampleDomain → ZMod N) : IsPlaneNorm dep → SampleDomain → ZMod N
  | (β, false) => fun ω => E (β, false) ω + (z (G.SignedDigitExpansion.slot β) : ZMod N) * E (β, true) ω
  | (β, true) => fun ω => (q : ZMod N) ^ SubmodulesInCoordinateSpan (G.SignedDigitExpansion.slot β) * E (β, true) ω
abbrev LocalSubmoduleFamily (A : ArithmeticModel) (n : ℕ) (σ : Type) := ∀ P : Nat.Primes, (σ → SampleDomain → ZMod ((P : ℕ) ^ n)) → (A.res P).M.Sub Unit
def hasNormalizedWeights {dep : ι → ℕ} (s t : SignedDigitExpansion dep → ℝ≥0) : Prop := (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ ∃ β, 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β

namespace LocalGeodesicModel
variable {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : LocalGeodesicModel K dep τ)
abbrev IsAdmissibleExtension (z : ι → ℤ) : Prop := HasScaledCoefficientBound K a.q a.SubmodulesInCoordinateSpan z
def HasAlmostFixedWeightedPoint (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.pl a.q).relativeVolume p = 0 ∧ HasWeightedPointBounds K a.q a.Λ a.F ω p ∧
  ∀ z, a.IsAdmissibleExtension z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤ K.invLogPow 10 * K.J
def withinBounds (x : G.StageDatum dep (ι → ℤ)) : Prop := a.IsAdmissibleExtension x.y ∧ hasNormalizedWeights x.s x.t
def latticeValue (z : ι → ℤ) (T : A.M.Sub Unit) : ℝ := constrainedValue d a.q (a.mv z • a.Λ) T
def exponent_arith_bound (z : ι → ℤ) (s t : SignedDigitExpansion dep → ℝ≥0) (b : ℝ) : LocalSubmoduleFamily A n (IsPlaneNorm dep) :=
  fun P E => (K.S.ζ' P (linear_theta_comparison a.q a.SubmodulesInCoordinateSpan z E) (G.wt dep s t)).step b
def HasLocalSubmoduleApproximation (T : A.M.Sub Unit) (U : LocalSubmoduleFamily A n (IsPlaneNorm dep)) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.Generated T ∧ -d.deg T + 4 ≤ c * K.D₀ ∧ K.S.ForMostGoodPrimes (c * K.μ) fun P => P ≠ a.q ∧
    ∀ E, ModApprox ((P : ℕ) ^ n) a.F E (90 * K.π) → ValuedLattice.dist2 (A.red P T) (U P E) ≤ ϱ
def IsStabilizerInvariant (U : LocalSubmoduleFamily A n (IsPlaneNorm dep)) : Prop := ∀ P ∈ K.S.W, P ≠ a.q → ∀ E, Uniform2 (fun ω α => E α ω) →
  ∀ h : finiteRenamingGroup, (∀ α, rename2 h (E α) = E α) → ((A.res P).act.hom h).app Unit (U P E) = U P E
structure WeightedFiltrationData where
  x : (SignedDigitExpansion dep → ℝ≥0) → (SignedDigitExpansion dep → ℝ≥0) → A.M.F
  level2 : (SignedDigitExpansion dep → ℝ≥0) → (SignedDigitExpansion dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.isFiniteBasic (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.UniformlyBounded (x s t) ∧ K.WittRepresentable a.F (G.wt dep s t) (x s t) (K.invLogPow 60) 100 1 ∧
    d.D (x s t) ≤ K.affineHeight2 a.finiteBlockFiltration (G.wt dep s t) + K.invLogPow 60 * K.lam * K.J ∧ norm2 (x s t).centerByFirstMoment ≤ K.Q * K.lam ∧
    localFiltrationValue d a.q a.Λ (x s t) ≤ 2 * K.invLogPow 9 * K.lam * K.J
  joinShiftedUnit : ∀ s t b, b * K.sig ≤ level2 s t b ∧ level2 s t b ≤ b * K.sig + 2 * K.invLogPow 4
  hFlat8 : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.invLogPow 4 * K.J) ≤ constrainedValue d a.q a.Λ ((x s t).step (level2 s t b))
variable {a}
def WeightedFiltrationData.val (V : a.WeightedFiltrationData) (x : G.StageDatum dep (ι → ℤ)) : A.M.Sub Unit :=
  actOnSub A (a.mv x.y) ((V.x x.s x.t).step (V.level2 x.s x.t x.β))
def WeightedFiltrationData.agreeOn (V : a.WeightedFiltrationData) (x : G.StageDatum dep (ι → ℤ)) : LocalSubmoduleFamily A n (IsPlaneNorm dep) := a.exponent_arith_bound x.y x.s x.t (V.level2 x.s x.t x.β)
end LocalGeodesicModel

end ArithmeticCore.E.InfiniteDepthScaling
