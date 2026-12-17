/- Reading edition
Defines value contexts, layered coordinate shears, bounded product expansions, prime
frames and weighted filtrations with explicit representation and displacement conditions.
-/

import P.NumberFields.R.RelativeNearInvarianceAmplification
import P.NumberFields.C.ConstantTaylorJetsAndDifferent

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 coordinateShear2 SeparatedByPoints)
open ArithmeticCore.E.InfiniteDepthScaling (scaledCoordWeight hasNormalizedWeights)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

structure ValueContext (A : LocalExpansionData) (n : ℕ) where
  S : IntervalDimensionModel A n
  r : ℕ
  mon : Finset (Fin r) → A.CoordPolynomial
  monEmpty : mon ∅ = 1
  x : ℝ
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
  ρ₁ : ℕ
  k : ℕ
  j₀ : ℕ

class IndexIntegrality (σ : Type) where
  int : σ → Bool
def HasAdaptedRenamingWithSmallDisplacement {X : Type} [MetricSpace X] [MulAction finiteRenamingGroup X] {σ : Type} [Fintype σ] (Z : σ → IntegerObservable) (pt : X) (φ : (σ → ℤ) → σ → ℤ)
    (p δ : ℝ) : Prop := ∃ g : finiteRenamingGroup, IsAdapted (renameFamily2 g Z) (map_mem2 φ Z) p ∧ dist (g • pt) pt ≤ δ
def mapEmptyColumn {σ : Type} {r : ℕ} (φ : (σ → ℤ) → σ → ℤ) (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ :=
  fun l => if l.2 = ∅ then φ (fun α => v (α, ∅)) l.1 else v l
def singleCoordinateShear {σ : Type} [DecidableEq σ] (α γ : σ) (u : ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + u * v γ)
def emptyComponentShear {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → Finset (Fin r) → ℤ)
    (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ :=
  fun l => v l + ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0

namespace ValueContext
variable {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n)
abbrev C : Type := Finset (Fin K.r)
def lam : ℝ := K.S.lam
def invLogPow (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
def L : ℝ := K.J / (K.Q : ℝ) ^ 13
def sig : ℝ := √K.S.κ
def row (b : Bool) (I : K.C) : A.CoordPolynomial := if b then (if I = ∅ then 1 else 0) else K.mon I
def val (c : K.C → ℤ) : A.CoordPolynomial := ∑ I, (c I : A.CoordPolynomial) * K.mon I
def indexedBlockRow (σ : Type) [DecidableEq σ] [IndexIntegrality σ] (α : σ) (l : σ × K.C) : A.CoordPolynomial := if l.1 = α then K.row (IndexIntegrality.int α) l.2 else 0
def agreeOff (I : K.C) : ℝ := if I = ∅ then 0 else K.x
def r₀ : ℕ := ⌈2 * K.x / K.L⌉₊
def flipFirstBlock {σ : Type} (z : σ → ℝ) (l : σ × K.C) : ℝ := max K.hXAux (z l.1 - K.agreeOff l.2)
def Size2 (b : Bool) (z : ℝ) : Prop :=
  (b = true ∧ z = K.hXAux) ∨ ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ (b = false → K.r₀ ≤ i) ∧ z = K.kernelMap + i * K.L
def width_params_exist (t : ℝ) (I : K.C) : ℝ := if 3 * K.x ≤ t then K.J / (K.Q : ℝ) ^ 12 - K.agreeOff I else -3 * K.J
def HasScaledBounds (c : ℕ) (y : A.M.F) : Prop := A.AdmissibleData (c * K.ρ) (c * K.D₀) y
def UniformlyBounded (y : A.M.F) : Prop := A.AdmissibleData K.ρ₀ K.D₁ y
def TowerSandwichBounds (y : A.M.F) : Prop := A.AdmissibleData (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) y
def WittRepresentable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] (Z : 𝒜 → IntegerObservable) (w : σ → 𝒜 → A.CoordPolynomial) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop := K.HasScaledBounds c y ∧ K.S.IsWittRepresentation Z w a y e (i * K.π) (c * K.μ)
def affineHeight2 {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, GrowthScaleModels.weightedLevelMass n K.S.κ (fun j => a (α, j)) * z α

structure Admissible6 : Prop where
  Q_lower_bound : 100 ≤ K.Q
  bitsBound : 0 < n
  scaled_linear_term_le_fourth_pow : n ≤ K.Q
  powerBound3 : (K.Q : ℝ) ^ 60 ≤ K.J
  logEventually : (K.Q : ℝ) ^ 60 ≤ K.lam
  ackermannBound2 : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ 2 / 5 * K.lam ^ 2
  tr : K.S.translateWitt ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  sizeLogCost : K.S.sizeLogCost ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 200 * K.ρ ≤ K.S.depth5 ∧ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ ≤ K.S.Db ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  levelBounds3 : 0 ≤ K.S.levelBounds3 ∧ (K.Q : ℝ) ^ 20 * K.S.levelBounds3 ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * (K.ρ * K.D₀) ≤ K.S.η * K.μ
  width_params_exist : (K.Q : ℝ) ^ 60 * K.μ < K.S.card
  piBound2 : 0 < K.π ∧ (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.logP2 - K.hXAux) ≤ K.π
  xs2 : 1 ≤ K.hXAux ∧ 0 ≤ K.S.logP2 ∧ K.hXAux + K.S.logP2 ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 3 * K.hXAux ≤ K.kernelMap ∧ K.kernelMap ≤ 2 * (K.J / (K.Q : ℝ) ^ 12) ∧ 0 ≤ K.x
  joinShiftedUnit : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P.1 : ℕ) ∧ ((P.1 : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : K.Q ^ 122 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀ ∧ 2 * K.k < K.S.pmin ∧ (K.k : ℝ) ≤ Real.exp K.hXAux ∧
    boxErrorTerm K.S.c₀ K.k K.ρ₀ K.k ≤ K.J ∧ 20 * (K.ρ : ℝ) ^ 2 * K.J ≤ K.D₀ ∧ (K.ρ : ℝ) ≤ K.J
  hCardBound4 : K.Q ^ 45 * K.ρ₁ ≤ K.ρ₀ ∧ 1 ≤ K.ρ₁ ∧ (K.Q : ℝ) ^ 30 * K.lam ^ 2 * K.J ≤ K.D₁ ∧ 6 * √(K.ρ₀ : ℝ) ≤ K.invLogPow 60
  field : degreeErrorConstant A.F ≤ K.J ∧ (K.r : ℝ) ≤ K.J / K.Q ∧ ∀ I, logHouse (K.mon I) ≤ K.agreeOff I
  flat : 3 * K.x ≤ taylorJetHeightBound n A.F ∧ 3 * K.x ≤ K.J
  depth : K.Q ^ 42 ≤ 2 ^ K.j₀ ∧ 2 ^ K.j₀ ≤ 2 * K.Q ^ 42 ∧ K.j₀ ≤ K.Q ^ 2
def RowRepresentationExistence : Prop := ∀ (b : Bool) (z : ℝ) (j : Fin n) (V : K.C → IntegerObservable), K.Size2 b z →
  JointLawApproximation V (fun I => max K.hXAux (z - K.agreeOff I)) 0 →
  ∃ y, A.AdmissibleData K.ρ₁ (((j : ℕ) + 1) * K.S.κ * z + K.invLogPow 90 * K.lam * K.J) y ∧
    K.S.IsWittRepresentation V (fun _ : Unit => K.row b) (Pi.single ((), j) 1) y (K.invLogPow 90) (100 * K.π) (K.μ / (K.Q : ℝ) ^ 20)
def BoundedRepresentation2 : Prop := ∀ (y : A.CoordPolynomial) (z : ℝ), HasConstantTaylorJet n y → logHouse y ≤ z → 2 * K.x ≤ z → ∃ c : K.C → ℤ, y = K.val c ∧
  (y = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ Real.exp (z + K.J / (K.Q : ℝ) ^ 13 - K.x)
structure Std : Prop where
  num : K.Admissible6
  one : K.RowRepresentationExistence
  coeffRepresentation : K.BoundedRepresentation2
end ValueContext

variable {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
instance {dep : ι → ℕ} : IndexIntegrality (IsPlaneNorm dep) := ⟨Prod.snd⟩
structure RectangleRepresentation (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  dep_bounds : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (SignedDigitExpansion dep) ≤ K.Q

section DepthSection
variable (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
abbrev DigitLayerIndex : Type := SignedDigitExpansion dep × Fin (K.Q ^ 13 + 1)
abbrev LayeredIndex : Type := DigitLayerIndex K dep ⊕ IsPlaneNorm dep
def slotExponent (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
def top (l : ι) : ℕ := max (slotExponent K τ l) K.r₀
def chainIndex (β : SignedDigitExpansion dep) : ℕ → LayeredIndex K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ (top K τ (G.SignedDigitExpansion.slot β) - (i + 1)))
def budget : LayeredIndex K dep → ℝ
  | .inl x => K.kernelMap + ((top K τ (G.SignedDigitExpansion.slot x.1) - x.2 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.kernelMap
  | .inr (_, true) => K.hXAux
def activeLayerWeight (x : DigitLayerIndex K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) < top K τ (G.SignedDigitExpansion.slot x.1.1) then scaledCoordWeight (G.SignedDigitExpansion.depth3 x.1.1) (top K τ (G.SignedDigitExpansion.slot x.1.1) - x.1.2) x.2 else 0
def prodA : LayeredIndex K dep × Fin n → ℝ≥0
  | (.inl x, j) => activeLayerWeight K dep τ (x, j)
  | (.inr _, _) => 0
def action2 : LayeredIndex K dep × Fin n → ℝ≥0
  | (.inl x, j) => activeLayerWeight K dep τ (x, j)
  | (.inr (β, false), j) => scaledCoordWeight (G.SignedDigitExpansion.depth3 β) 0 j
  | (.inr (_, true), _) => 0
def base_proof : IsPlaneNorm dep → LayeredIndex K dep
  | (β, false) => chainIndex K dep τ β (top K τ (G.SignedDigitExpansion.slot β))
  | (β, true) => .inr (β, true)
def exceptionRateNNReal (ω : ι → ℝ≥0) : IsPlaneNorm dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.SignedDigitExpansion.slot β) = τ (G.SignedDigitExpansion.slot β) then scaledCoordWeight (G.SignedDigitExpansion.depth3 β) (slotExponent K τ (G.SignedDigitExpansion.slot β)) j else 0
  | ((_, false), _) => 0
def rightLayerWeights (ω : ι → ℝ≥0) : LayeredIndex K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => exceptionRateNNReal K dep τ ω (x, j)
def chainPowerSum (u : ℤ) (v : LayeredIndex K dep → ℤ) : LayeredIndex K dep → ℤ
  | .inl x => if (x.2 : ℕ) < top K τ (G.SignedDigitExpansion.slot x.1) then ∑ k ∈ Finset.range (top K τ (G.SignedDigitExpansion.slot x.1) - x.2 + 1),
      u ^ (top K τ (G.SignedDigitExpansion.slot x.1) - x.2 - k) * v (chainIndex K dep τ x.1 k) else v (.inl x)
  | .inr x => v (.inr x)

instance : IndexIntegrality (DigitLayerIndex K dep) := ⟨fun x => decide ((x.2 : ℕ) ≠ 0)⟩
instance : IndexIntegrality (LayeredIndex K dep) := ⟨Sum.elim IndexIntegrality.int fun _ => true⟩
def embeddedDigitShear (z : ι → K.C → ℤ) : (LayeredIndex K dep × K.C → ℤ) → LayeredIndex K dep × K.C → ℤ :=
  emptyComponentShear (fun β : SignedDigitExpansion dep => base_proof K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.SignedDigitExpansion.slot β)
def rightDigitShear (y : ι → K.C → ℤ) : (LayeredIndex K dep × K.C → ℤ) → LayeredIndex K dep × K.C → ℤ :=
  emptyComponentShear (fun β : SignedDigitExpansion dep => (Sum.inr (β, false) : LayeredIndex K dep)) (fun β => .inr (β, true)) fun β => y (G.SignedDigitExpansion.slot β)
def pairedCoordinateShear (z : ι → K.C → ℤ) : (IsPlaneNorm dep × K.C → ℤ) → IsPlaneNorm dep × K.C → ℤ :=
  emptyComponentShear (fun β : SignedDigitExpansion dep => ((β, false) : IsPlaneNorm dep)) (fun β => (β, true)) fun β => z (G.SignedDigitExpansion.slot β)
def shearedCoordinateRows (z : ι → K.C → ℤ) : IsPlaneNorm dep → IsPlaneNorm dep × K.C → A.CoordPolynomial := G.survives dep (fun l => K.val (z l)) (K.indexedBlockRow (IsPlaneNorm dep))

structure boundedProductExpansion where
  I₀ : Finset CoordSlot
  I : Finset CoordSlot
  I' : Finset CoordSlot
  Z : LayeredIndex K dep × K.C → IntegerObservable
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  U : ℕ → A.M.F
  h : ℕ → finiteRenamingGroup
  hDisjoint7 : Disjoint I I'
  hBasis16 : ∀ x c, DependsOn (Z (.inl x, c)) (I : Set CoordSlot)
  hFinrankEq7 : ∀ x, DependsOn (Z (.inr x, ∅)) (I' : Set CoordSlot)
  side : I₀ ⊆ I ∧ (∀ x c, c ≠ ∅ → DependsOn (Z (x, c)) (I₀ : Set CoordSlot)) ∧ ∀ l, CancelsOnSteps I₀ (h l)
  hCoordFamily : JointLawApproximation Z (K.flipFirstBlock (budget K dep τ)) 0
  hFrameFixed2 : JointLawApproximation (Z ∘ Prod.map (base_proof K dep τ) id) (K.flipFirstBlock (budget K dep τ ∘ base_proof K dep τ)) 0
  hBase45 : K.WittRepresentable (Z ∘ Prod.map Sum.inl id) (K.indexedBlockRow (DigitLayerIndex K dep)) (activeLayerWeight K dep τ) y₀ (K.invLogPow 60) 100 1
  extension9 : K.WittRepresentable Z (K.indexedBlockRow _) (prodA K dep τ) y₀ (K.invLogPow 60) 100 1
  hYp : K.UniformlyBounded yp ∧ K.WittRepresentable Z (K.indexedBlockRow _) (action2 K dep τ) yp (K.invLogPow 60) 100 1
  thetaProp : ∀ ω, K.WittRepresentable (Z ∘ Prod.map (base_proof K dep τ) id) (K.indexedBlockRow (IsPlaneNorm dep)) (exceptionRateNNReal K dep τ ω) (Θ ω) (K.invLogPow 60) 100 1
  consistency : ∀ ω, K.WittRepresentable Z (K.indexedBlockRow _) (rightLayerWeights K dep τ ω) (Θ ω) (K.invLogPow 60) 100 1
  replicate2 : U 0 = y₀ ∧ (∀ l, U (l + 1) = U l ⊞₂ h l • U l) ∧ ∀ l ≤ K.j₀, K.HasScaledBounds (K.Q ^ 43) (U l) ∧
    norm2 (U l).centerByFirstMoment ≤ √2 ^ l * hRelation3 K.S (prodA K dep τ) 0 + 2 ^ l * (2 * K.invLogPow 60)
variable {K dep τ}
def boundedProductExpansion.F (R : boundedProductExpansion K dep τ) : IsPlaneNorm dep × K.C → IntegerObservable := R.Z ∘ Prod.map (base_proof K dep τ) id
def boundedProductExpansion.point2 (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.bracket2 q).centeredLift ((m : ℝ≥0) • R.y₀)
def boundedProductExpansion.towerSpan (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q := (A.bracket2 q).centeredLift ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))
structure Good (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.hXAux
  step : ∀ (β : SignedDigitExpansion dep) (i : ℕ), i + 1 ≤ top K τ (G.SignedDigitExpansion.slot β) → HasAdaptedRenamingWithSmallDisplacement (X := A.X q) R.Z ((A.bracket2 q).centeredLift ((m : ℝ≥0) • R.yp))
    (mapEmptyColumn (singleCoordinateShear (chainIndex K dep τ β (i + 1)) (chainIndex K dep τ β i) (((q : ℕ) : ℤ) ^ m))) (K.π / (K.Q : ℝ) ^ 20) (m * K.invLogPow 59)
  merge : ∀ l < K.j₀, A.B.mapVector q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
    A.B.mapVector q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η
def boundedProductExpansion.DefectVanishesOn (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.B.mapVector q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
def boundedProductExpansion.ForwardChain (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  HasAdaptedRenamingWithSmallDisplacement R.Z (R.point2 q m) (mapEmptyColumn (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m))) (K.π / 4) (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end DepthSection

section Laws
variable (K : ValueContext A n) {dep : ι → ℕ} (q : Nat.Primes) (SubmodulesInCoordinateSpan : ι → ℕ) (Λ : A.X q) (F : IsPlaneNorm dep × K.C → IntegerObservable)
def HasScaledCoefficientBound (c : ℕ) (z : ι → K.C → ℤ) : Prop :=
  ∀ l I, |(z l I : ℝ)| ≤ c * (((q : ℕ) : ℝ) ^ SubmodulesInCoordinateSpan l * Real.exp (K.width_params_exist (SubmodulesInCoordinateSpan l * Real.log (q : ℕ)) I))
def HasBoundedPrimePowerFactorization (z : ι → K.C → ℤ) : Prop := ∃ y : ι → K.C → ℤ,
  (∀ l I, |(y l I : ℝ)| ≤ if I = ∅ then Real.exp (K.width_params_exist (SubmodulesInCoordinateSpan l * Real.log (q : ℕ)) ∅) else 0) ∧
  z = fun l I => y l I * ((q : ℕ) : ℤ) ^ SubmodulesInCoordinateSpan l
def LogWeightedDistanceBound : Prop := Real.log (q : ℕ) * dist Λ IntegrableChain.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
def NegLocalFiltrationValueUpperBound : Prop := ∀ (y : A.M.F) (e : ℝ), K.TowerSandwichBounds y → 0 ≤ e → K.S.HasModApproxInvariantApprox F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -A.localFiltrationValue q Λ y ≤ K.invLogPow 10 * K.J * norm2 y.centerByFirstMoment + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.invLogPow 40 * K.J
def LocalPairingAffineHeightLowerBound (finiteBlockFiltration : IsPlaneNorm dep → ℝ) : Prop := ∀ (N : ℕ) (s t : SignedDigitExpansion dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.WittRepresentable F (K.indexedBlockRow (IsPlaneNorm dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.invLogPow 50) 10 (K.Q ^ 10) →
  N * (K.affineHeight2 finiteBlockFiltration (G.wt dep s t) - K.invLogPow 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.bracket2 q).b y Λ
def HasSmallAdaptedShears : Prop := ∀ z, HasBoundedPrimePowerFactorization K q SubmodulesInCoordinateSpan z →
  ∃ h : finiteRenamingGroup, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.invLogPow 10 * K.J ∧ IsAdapted (renameFamily2 h F) (map_mem2 (pairedCoordinateShear K dep z) F) K.π
def HasWeightedPointBounds (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.WittRepresentable F (K.indexedBlockRow (IsPlaneNorm dep)) (G.wt dep 0 fun β => ω (G.SignedDigitExpansion.slot β)) x (K.invLogPow 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (norm2 x.centerByFirstMoment + K.invLogPow 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.bracket2 q).b v Λ + K.J * pairing2 v.centerByFirstMoment x.centerByFirstMoment - K.invLogPow 10 * K.J * norm2 v.centerByFirstMoment ≤ Real.log (q : ℕ) * (A.bracket2 q).b v p
end Laws

structure LocalGeodesicModel (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : IsPlaneNorm dep × K.C → IntegerObservable
  finiteBlockFiltration : IsPlaneNorm dep → ℝ
  SubmodulesInCoordinateSpan : ι → ℕ
  mv : (ι → K.C → ℤ) → finiteRenamingGroup
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  volume3 : (A.bracket2 q).relativeVolume Λ = 0
  hCoordFamily : JointLawApproximation F (K.flipFirstBlock finiteBlockFiltration) 0
  size : ∀ α, K.Size2 α.2 (finiteBlockFiltration α) ∧ K.hXAux ≤ finiteBlockFiltration α
  hMax2 : ∀ l, τ l * K.J ≤ SubmodulesInCoordinateSpan l * Real.log (q : ℕ) ∧ SubmodulesInCoordinateSpan l * Real.log (q : ℕ) ≤ 2 * K.J
  actOn_zero : mv 0 = 1
  hAdapted9 : ∀ z, HasScaledCoefficientBound K q SubmodulesInCoordinateSpan 2 z → IsAdapted (renameFamily2 (mv z) F) (map_mem2 (pairedCoordinateShear K dep z) F) K.π
  distBound2 : LogWeightedDistanceBound K q Λ
  top : NegLocalFiltrationValueUpperBound K q Λ F
  auxiliary_structure_of_components : LocalPairingAffineHeightLowerBound K q Λ F finiteBlockFiltration
  small : HasSmallAdaptedShears K q SubmodulesInCoordinateSpan Λ F

abbrev LocalSubmoduleFamily (K : ValueContext A n) (dep : ι → ℕ) := ∀ P : A.pairConsistencyIndicator, PrimePowerApproximation A n P (IsPlaneNorm dep × K.C) → (A.upper_companion P).M.Sub Unit
def exponent_arith_bound (K : ValueContext A n) {dep : ι → ℕ} (z : ι → K.C → ℤ) (s t : SignedDigitExpansion dep → ℝ≥0) (b : ℝ) : LocalSubmoduleFamily K dep :=
  fun P E => (K.S.point2 (shearedCoordinateRows K dep z) (G.wt dep s t) P E).step b
def IsStabilizerInvariant {K : ValueContext A n} {dep : ι → ℕ} (U : LocalSubmoduleFamily K dep) : Prop := ∀ P ∈ K.S.W, ∀ E, Uniform2 (fun ω α => E α ω) →
  ∀ h : finiteRenamingGroup, (∀ α, rename2 h (E α) = E α) → ((A.upper_companion P).act.hom h).app Unit (U P E) = U P E

namespace LocalGeodesicModel
variable {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : LocalGeodesicModel K dep τ)
abbrev IsAdmissibleExtension (z : ι → K.C → ℤ) : Prop := HasScaledCoefficientBound K a.q a.SubmodulesInCoordinateSpan 1 z
def HasAlmostFixedWeightedPoint (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.bracket2 a.q).relativeVolume p = 0 ∧ HasWeightedPointBounds K a.q a.Λ a.F ω p ∧
  ∀ z, a.IsAdmissibleExtension z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤ K.invLogPow 10 * K.J
def withinBounds (x : G.StageDatum dep (ι → K.C → ℤ)) : Prop := a.IsAdmissibleExtension x.y ∧ hasNormalizedWeights x.s x.t
def latticeValue (z : ι → K.C → ℤ) (T : A.M.Sub Unit) : ℝ := A.constrainedValue a.q (a.mv z • a.Λ) T
def HasLocalSubmoduleApproximation (T : A.M.Sub Unit) (U : LocalSubmoduleFamily K dep) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.Generated T ∧ -A.indexWeight T + 4 ≤ c * K.D₀ ∧ K.S.ForMostGoodPrimes (c * K.μ) fun P =>
    ∀ E, ModApprox ((P.1 : ℕ) ^ n) a.F E (90 * K.π) → ValuedLattice.dist2 (A.reduce2 P T) (U P E) ≤ ϱ
structure WeightedFiltrationData where
  x : (SignedDigitExpansion dep → ℝ≥0) → (SignedDigitExpansion dep → ℝ≥0) → A.M.F
  level2 : (SignedDigitExpansion dep → ℝ≥0) → (SignedDigitExpansion dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.isFiniteBasic (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.UniformlyBounded (x s t) ∧ K.WittRepresentable a.F (K.indexedBlockRow (IsPlaneNorm dep)) (G.wt dep s t) (x s t) (K.invLogPow 60) 100 1 ∧
    A.D (x s t) ≤ K.affineHeight2 a.finiteBlockFiltration (G.wt dep s t) + K.invLogPow 60 * K.lam * K.J ∧ norm2 (x s t).centerByFirstMoment ≤ K.Q * K.lam ∧
    A.localFiltrationValue a.q a.Λ (x s t) ≤ 2 * K.invLogPow 9 * K.lam * K.J
  joinShiftedUnit : ∀ s t b, b * K.sig ≤ level2 s t b ∧ level2 s t b ≤ b * K.sig + 2 * K.invLogPow 4
  hFlat8 : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.invLogPow 4 * K.J) ≤ A.constrainedValue a.q a.Λ ((x s t).step (level2 s t b))
variable {a}
def WeightedFiltrationData.val (V : a.WeightedFiltrationData) (x : G.StageDatum dep (ι → K.C → ℤ)) : A.M.Sub Unit :=
  A.actOnSub (a.mv x.y) ((V.x x.s x.t).step (V.level2 x.s x.t x.β))
def WeightedFiltrationData.agreeOn (V : a.WeightedFiltrationData) (x : G.StageDatum dep (ι → K.C → ℤ)) : LocalSubmoduleFamily K dep := exponent_arith_bound K x.y x.s x.t (V.level2 x.s x.t x.β)
end LocalGeodesicModel

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
