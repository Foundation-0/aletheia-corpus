module

public import Mathlib

public section

namespace TruncatedSieveFluxSpectrographComparator

open WithTop.LinearOrderedAddCommGroup

/-- The signed sum of fractional parts of the divisions by d ≤ B. -/
noncomputable def roundingError (m B : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 B,
    (ArithmeticFunction.moebius d : ℝ) * ((m % d : ℕ) / (d : ℝ))

/-- The mean over the residues from zero to T−1. -/
noncomputable def errorMean (B T : ℕ) : ℝ :=
  (∑ m ∈ Finset.range T, roundingError m B) / (T : ℝ)

/-- The empirical covariance with the same rounding signal at cutoff two. -/
noncomputable def covariance (B T : ℕ) : ℝ :=
  (∑ m ∈ Finset.range T,
    (roundingError m B - errorMean B T) *
    (roundingError m (1+1) - errorMean (1+1) T)) / (T : ℝ)

/-- The fixed-cutoff covariance sampled on the complete factorial period. -/
noncomputable def canonicalCovariance (B : ℕ) : ℝ :=
  covariance B (max B (1+1)).factorial

/-- The rescaled increment read at the even cutoff 2k. -/
noncomputable def covarianceIncrement (k : ℕ) : ℝ :=
  ((16 : ℕ) : ℝ) * (k : ℝ) *
    (canonicalCovariance ((1+1)*k) - canonicalCovariance ((1+1)*k-1))

/-- The Euler factor that removes the prime two from the zeta product. -/
noncomputable def eulerFactor (z : ℂ) : ℂ :=
  1 - ((2 : ℕ) : ℂ)^(-(((2 : ℕ) : ℂ)*z))

/-- The normalized holomorphic zero representation. Here Mathlib's
riemannZeta₁ is (s−1)ζ(s) with its removable value filled in at one. -/
noncomputable def zeroSpectrum (z : ℂ) : ℂ :=
  eulerFactor z * riemannZeta₁ (((2 : ℕ) : ℂ)*z)

/-- The proposed meromorphic continuation of the series of increments. -/
noncomputable def poleSpectrum (z : ℂ) : ℂ :=
  (((2 : ℕ) : ℂ)*z-1) / zeroSpectrum z

/-- The covariance on any positive complete common period gives the same
coefficients. The rescaled increments at even cutoffs give an absolutely
convergent Dirichlet series on Re z > 1/2. Its continuation and normalized
holomorphic representation recover exactly the half-scaled nontrivial zeta
zeros, with their full multiplicities, in Re z > 0. -/
theorem fixed_cutoff_two_spectrograph :
    (∀ B T : ℕ, 0 < T → (∀ d ∈ Finset.Icc 1 B, d ∣ T) → 2 ∣ T →
      canonicalCovariance B = covariance B T) ∧
    (∀ z : ℂ, (1 / (1+1) : ℝ) < z.re →
      LSeriesHasSum (fun k => (covarianceIncrement k : ℂ)) (((2 : ℕ) : ℂ)*z)
        (poleSpectrum z)) ∧
    (∀ z : ℂ, ((2 : ℕ) : ℂ)*z ≠ 1 →
      poleSpectrum z = 1 / (eulerFactor z * riemannZeta (((2 : ℕ) : ℂ)*z))) ∧
    (∀ z : ℂ, MeromorphicAt poleSpectrum z ∧ AnalyticAt ℂ zeroSpectrum z) ∧
    zeroSpectrum (1 / (1+1)) = 1 / (1+1) ∧
    (∀ z : ℂ, 0 < z.re →
      (zeroSpectrum z = 0 ↔
        riemannZeta (((2 : ℕ) : ℂ)*z) = 0 ∧
          0 < (((2 : ℕ) : ℂ)*z).re ∧ (((2 : ℕ) : ℂ)*z).re < 1) ∧
      (zeroSpectrum z = 0 →
        analyticOrderAt zeroSpectrum z = analyticOrderAt riemannZeta (((2 : ℕ) : ℂ)*z))) ∧
    (∀ (z : ℂ) (r : ℕ), 0 < z.re → 0 < r →
      (meromorphicOrderAt poleSpectrum z = -((r : ℤ) : WithTop ℤ) ↔
        riemannZeta (((2 : ℕ) : ℂ)*z) = 0 ∧
          0 < (((2 : ℕ) : ℂ)*z).re ∧ (((2 : ℕ) : ℂ)*z).re < 1 ∧
          analyticOrderAt riemannZeta (((2 : ℕ) : ℂ)*z) = r)) := by
  sorry

end TruncatedSieveFluxSpectrographComparator
