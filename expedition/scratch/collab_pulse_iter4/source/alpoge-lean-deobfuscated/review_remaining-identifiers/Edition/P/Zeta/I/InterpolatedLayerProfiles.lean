/- Reading edition
Defines interpolated weight profiles between modified weights and a scaled companion, an
indicator step profile, a rounding radius, and block and prime-fibre interpolation
families built from these profiles.
-/

module

public import P.Zeta.R.RampProfileLayerConstruction
public import P.Zeta.P.ProjectiveNodeInterpolation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.averagedWeightProfile

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

variable (h η β : ℝ) (r : ℕ) (k₀ : ℤ)

def segmentScale : ℝ≥0 := Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r)

def interpolatedProfile (i l : ℕ) : WeightSystem := fun j k =>
  (((segmentDegree β r - l : ℕ) : ℝ≥0) * modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) j k + extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) j k) /
    (((segmentDegree β r - l : ℕ) : ℝ≥0) + 2 * r)

def segmentStepProfile (i l : ℕ) : ℕ → ℝ → ℝ≥0 := (interpolatedProfile h η β r k₀ i l).toBoundedStep h η

open Classical in
def indicatorStep : ℕ → ℝ → ℝ≥0 :=
  WeightSystem.toBoundedStep (fun j k => if j < r ∧ InLowerRange η k₀ k then 1 else 0) h η

def ModulusBounds2 (sc : InfiniteDepthScaling) (radius3 US : ℝ) (modulus7 Q : ℕ) : Prop :=
  (4 : ℝ) ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q ≤ modulus7 ∧ radius3 ≤ Real.log modulus7 ∧ Real.log modulus7 ≤ US ∧
    2 * Real.log modulus7 ≤ sc.T ^ (1 / 1000 : ℝ) ∧ 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q

def splitByRowEquiv (Φ : Type) (Q : ℕ) :
    WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => Q) ≃ (Φ × Fin (r + 1) → WeightedStepFiberCompatibility.Box fun _ : Unit × Fin (segmentDegree β r + 1) => Q) where
  toFun X α b := X (α, b.2)
  invFun Y x := Y x.1 ((), x.2)
  left_inv _ := rfl
  right_inv _ := rfl

def roundingRadius (sc : InfiniteDepthScaling) : ℕ := ⌈scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2⌉₊ + 2

def matrixBlock {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {modulus7 : ℕ} [NeZero modulus7] (Q : ℕ) [NeZero Q]
    (J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 (segmentStepProfile h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (α : Φ × Fin (r + 1)) :
    StructuralData w (WeightedStepFiberCompatibility.Box fun _ : Unit × Fin (segmentDegree β r + 1) => Q) :=
  TransferCertificate.averagedStructuralData threePoints_injective (0, 1) (segmentScale h β r) (roundingRadius h β r sc) fun v =>
    StructuralData.smul ((shiftedLevelCount β r : ℝ≥0)⁻¹)
      (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (segmentDegree β r + 1) => Q) (some (threePoints v)) (2 * r : ℝ≥0)
        (GradedFlag.weightedStackFamily (Q := fun _ : Unit × Fin (segmentDegree β r + 1) => modulus7) (2 * r : ℝ≥0) fun b => J (α, b.2)))

open Classical in
def primeFibreInterp (w : ZeroEstimates.Setup2) (n i : ℕ) (P : Nat.Primes)
    (E : SampleDomain → Unit × Fin (segmentDegree β r + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  (((3 : ℕ) : ℝ≥0) * segmentScale h β r)⁻¹ •
    fibreInterp (P : ℕ) (Finset.univ.image fun v : Fin 3 => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints v)))
      (GradedFlag.nodeInterpValues (w := w) P n threePoints (fun v => some (threePoints v)) (segmentScale h β r) (fun _ => (shiftedLevelCount β r : ℝ≥0)⁻¹)
        (fun _ => (2 * r : ℝ≥0)) (fun _ b => segmentStepProfile h η β r k₀ i (b.2 : ℕ)) E)
      (GradedFlag.projectivePoint2 (P : ℕ) (0, 1))

end ZetaTheory.SieveParams.averagedWeightProfile
