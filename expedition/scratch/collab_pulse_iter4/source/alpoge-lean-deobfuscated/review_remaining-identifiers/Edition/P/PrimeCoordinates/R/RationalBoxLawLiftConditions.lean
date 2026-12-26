/- Reading edition
Defines rational approximation requirements for bounded integer variables and box laws,
including a lift bound that grows linearly with the box parameter.
-/

import P.PrimeCoordinates.H.HeightTransferPushforwardsAndBoxEstimates
import P.Arithmetic.S.ScaleFilterAndPowerEstimates
import P.PrimeCoordinates.G.GoodApproximationAndProjectionBounds
import P.PrimeCoordinates.R.RationalLiftAndBoxApproximationConditions

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable [ArithmeticCore.Scale3.logT]
open MetricCone
variable {A : ArithmeticModel} (d : DegreeTheory A) (n C₀ : ℕ)
def _root_.ArithmeticCore.Scale3.HasBoundedInputLifts (j a c : ℕ) : Prop :=
  ∀ᶠ s : Sc in ArithmeticCore.Scale3.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scale3.StructuralData A n C₀ s) (V : SampleDomain → ℤ), HasUniformPrimePowerApproximations s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.budget n C₀ (ex n j)) →
  ∃ y, IsRat d y ((ArithmeticCore.Scale3.tOfScale s) + 1) (s.lam ^ c) ∧
      ArithmeticCore.Scale3.GoodApprox 𝒮 ((ArithmeticCore.Scale3.invLogPow s) a) ((ArithmeticCore.Scale3.invLogPow s) a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
variable (n C₀)
variable {n C₀}
def _root_.ArithmeticCore.Scale3.HasBoxLawLifts {s : Sc} (𝒮 : ArithmeticCore.Scale3.StructuralData A n C₀ s)
    (x : ∀ p : PrimeInDyadicInterval C₀ s.J, (SampleDomain → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, BoxLaw s.J z L → ∃ y, IsRat d y ((ArithmeticCore.Scale3.tOfScale s) + 1) D ∧ ArithmeticCore.Scale3.GoodApprox 𝒮 ε ε y x L
def _root_.ArithmeticCore.Scale3.residueRatio (s : Sc) : ℝ :=
  (1 + 3 / √(ArithmeticCore.Scale3.tOfScale s)) * lo (ArithmeticCore.Scale3.etaOfScale s) s.lam * windowLogWidth (ArithmeticCore.Scale3.etaOfScale s)
variable (n C₀)
def _root_.ArithmeticCore.Scale3.HasLinearBoxLiftBound (C₁ : ℝ) (j a c : ℕ) : Prop :=
  ∀ᶠ s : Sc in ArithmeticCore.Scale3.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scale3.StructuralData A n C₀ s) (z : ℝ), 10 * s.logSizeBound n C₀ ≤ z →
  z ≤ C₁ * s.J → ArithmeticCore.Scale3.HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G j) z ((ArithmeticCore.Scale3.invLogPow s) a)
      ((ArithmeticCore.Scale3.residueRatio s) * j * z + s.lam ^ c)
end AuxiliaryTheory.PrimeCoordinates
