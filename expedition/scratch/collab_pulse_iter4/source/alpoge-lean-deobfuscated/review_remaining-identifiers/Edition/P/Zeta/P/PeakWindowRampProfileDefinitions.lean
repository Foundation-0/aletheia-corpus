/- Reading edition
Defines the level count ⌈60r/β⌉, a peak center 7h/5, peak windows on the exponential grid,
ramp profile values, averaged and excess weight families, and the wide box equivalence
with a three-point combination.
-/

module
public import P.Zeta.S.ShiftedProfileBlockWeights
public import P.Zeta.P.PushedGradedFamilyConstruction
public import P.Zeta.P.PathApproximationStability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

open Classical

section BoundLemmas

def segmentDegree (β : ℝ) (r : ℕ) : ℕ := ⌈60 * (r : ℝ) / β⌉₊

def shiftedLevelCount (β : ℝ) (r : ℕ) : ℕ := segmentDegree β r + 2 * r

def segmentOffset (β : ℝ) (r : ℕ) : ℝ := (2 - β / 2) * segmentDegree β r / (3 * shiftedLevelCount β r)

def scaledHeight2 (h : ℝ) : ℝ := 7 / 5 * h

def gridRightEndpoint (h η : ℝ) (k : ℤ) : ℝ := h * Real.exp ((k + 1) * η)

def isPeakWindow (h η β : ℝ) (k : ℤ) : Prop :=
  scaledHeight2 h * (1 - β) ≤ h * Real.exp (k * η) ∧ gridRightEndpoint h η k ≤ scaledHeight2 h * (1 + β)

def logTwoIndex (η : ℝ) : ℤ := ⌈Real.log 2 / η⌉

def InLowerRange (η : ℝ) (k₀ k : ℤ) : Prop := k₀ ≤ k ∧ k < logTwoIndex η

def shellInterval (h η : ℝ) (k₀ : ℤ) : Set ℝ :=
  {μ | h * Real.exp (k₀ * η) < μ ∧ μ ≤ h * Real.exp (logTwoIndex η * η)}

end BoundLemmas

section Preliminaries10

variable (h η β : ℝ) (r : ℕ)

def rampProfileValue (b c : ℝ) (l : ℕ) (μ : ℝ) : ℝ :=
  (3 * scaledHeight2 h * (c + segmentDegree β r * b / 2) +
      max 0 (6 * min (scaledHeight2 h * b) μ - 3 * scaledHeight2 h * b - 2 * μ) * ((segmentDegree β r : ℝ) / 2 - l)) /
    (3 * scaledHeight2 h * shiftedLevelCount β r)

def rampGridProfile (b c : WeightSystem) (l : ℕ) : WeightSystem := fun j k =>
  Real.toNNReal (rampProfileValue h β r (b j k) (c j k) l (gridRightEndpoint h η k))

def scaledSegmentWeights (ω : WeightSystem) (l : ℕ) : WeightSystem := rampGridProfile h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l

variable (k₀ : ℤ)

def modifiedWeights (ω : WeightSystem) : WeightSystem := fun j k =>
  if isPeakWindow h η β k then ω j k else if InLowerRange η k₀ k then (if j < r then 1 else 0) else 0

def extendedScaledWeights (ω : WeightSystem) : WeightSystem := fun j k =>
  if isPeakWindow h η β k then (r : ℝ≥0) * ω j k
  else if InLowerRange η k₀ k then (if j < r then ((2 * r - j : ℕ) : ℝ≥0) else 0) else 0

def averagedWeightProfile (ω : WeightSystem) (l : ℕ) : WeightSystem := fun j k =>
  (((segmentDegree β r - l : ℕ) : ℝ≥0) * modifiedWeights h η β r k₀ ω j k + extendedScaledWeights h η β r k₀ ω j k) / (shiftedLevelCount β r : ℝ≥0)

def extendedSegmentWeights (ω : WeightSystem) (l : ℕ) : WeightSystem := fun j k =>
  if isPeakWindow h η β k then rampGridProfile h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k
  else if InLowerRange η k₀ k then
    (if j < r then Real.toNNReal ((2 - 4 / 5 * β) * segmentDegree β r / (3 * shiftedLevelCount β r)) else 0)
  else 0

def shiftedSegmentWeights (l : ℕ) : WeightSystem := fun ν k =>
  if isPeakWindow h η β k then
    Real.toNNReal (rampProfileValue h β r (max 0 (1 - (ν : ℝ) / r)) (r * max 0 (1 - (ν : ℝ) / r)) l (gridRightEndpoint h η k) -
      segmentOffset β r)
  else 0

end Preliminaries10

section EncodesPermutation

variable (Φ : Type) (β : ℝ) (r : ℕ)

abbrev GridParameters : Type := (Φ × Fin (r + 1)) × Fin (segmentDegree β r + 1)

variable {Φ β r} (h η : ℝ) (k₀ : ℤ)

def liftedStepFamily (stepFamily : Φ × Fin (r + 1) → WeightSystem) : GridParameters Φ β r → WeightSystem := fun x =>
  scaledSegmentWeights h η β r (stepFamily x.1) x.2

def excessWeightFamily : GridParameters Φ β r → WeightSystem := fun x => extendedSegmentWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ x.1.2) x.2

def averagedExcessFamily : GridParameters Φ β r → WeightSystem := fun x => averagedWeightProfile h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ x.1.2) x.2

def shiftedUnitFamily : GridParameters Φ β r → WeightSystem := fun x j k => shiftedSegmentWeights h η β r x.2 (x.1.2 + j) k

end EncodesPermutation

section Map

variable {w : ZeroEstimates.Setup2} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

def levelFraction (β : ℝ) (r : ℕ) (l : Fin (segmentDegree β r + 1)) : ℝ≥0 :=
  ((segmentDegree β r - l + r : ℕ) : ℝ≥0) / (shiftedLevelCount β r : ℝ≥0)

def wideBoxEquiv (q : ℕ) :
    WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => q) ≃ (Fin (segmentDegree β r + 1) → WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q) where
  toFun X l α := X (α, l)
  invFun Y x := Y x.2 x.1
  left_inv X := rfl
  right_inv Y := rfl

def stackScaledComap {q : ℕ} [NeZero q] (y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q)) :
    StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => q) :=
  TransferCertificate.comap2 (wideBoxEquiv q) (TransferCertificate.uniform_fibers_equiv _) (StructuralData.stack fun l => StructuralData.smul (levelFraction β r l) y)

def coordinateSetoid {q : ℕ} [NeZero q] (v : IntegralProjectivePoint) (q' : ℕ) [NeZero q'] (Y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => q)) :
    StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => q') :=
  StructuralData.smul ((shiftedLevelCount β r : ℝ≥0)⁻¹)
    (GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => q') v (2 * r : ℝ≥0) (StructuralData.smul (shiftedLevelCount β r : ℝ≥0) Y))

def threePoints : Fin 3 → ℤ := ![1, 2, -1]

theorem threePoints_injective : Function.Injective threePoints := by
  unfold Function.Injective threePoints
  decide

def threePointCombination (h : ℝ) {q : ℕ} [NeZero q] (q' : ℕ) [NeZero q'] (R₀ : ℕ)
    (Y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => q)) : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => q') :=
  TransferCertificate.averagedStructuralData threePoints_injective (0, 1) (Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r)) R₀ fun i =>
    coordinateSetoid (some (threePoints i)) q' Y

end Map

section Hyp

structure ParameterSet (h η β : ℝ) (r : ℕ) (k₀ : ℤ) : Prop where
  h_pos : 0 < h
  betaPos : 0 < β
  beta_le_one_twentieth : β ≤ 1 / 20
  etaPos : 0 < η
  etaLe : η ≤ β / 100
  one_le_r : 1 ≤ r
  hKZeroNonpos : k₀ ≤ 0

end Hyp

end ZetaTheory.SieveParams
