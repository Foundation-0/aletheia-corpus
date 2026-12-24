module

public import Mathlib

public section

namespace TruncatedSieveFluxGeneralSpectrographComparator

open WithTop.LinearOrderedAddCommGroup

/-- The signed sum of fractional parts of the divisions by d ≤ B. -/
noncomputable def roundingError (m B : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 B,
    (ArithmeticFunction.moebius d : ℝ) * ((m % d : ℕ) / (d : ℝ))

/-- The mean over the residues from zero to T−1. -/
noncomputable def errorMean (B T : ℕ) : ℝ :=
  (∑ m ∈ Finset.range T, roundingError m B) / (T : ℝ)

/-- Complete-period covariance of the two centered rounding signals. -/
noncomputable def covariance (B R T : ℕ) : ℝ :=
  (∑ m ∈ Finset.range T,
    (roundingError m B - errorMean B T) *
    (roundingError m R - errorMean R T)) / (T : ℝ)

noncomputable def Q (B R : ℕ) : ℝ :=
  covariance B R (max B R).factorial

noncomputable def W (n R : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 R,
    (ArithmeticFunction.moebius d : ℝ) *
      (((Nat.gcd n d : ℝ)^2 - 1) / (d : ℝ))

def L (R : ℕ) : ℕ := (Finset.Icc 1 R).lcm id

noncomputable def decode (k R : ℕ) (u v : ℝ) : ℝ :=
  -(((24 : ℕ) : ℝ) * (k : ℝ) * (u-v)) / W (2*k) R

noncomputable def coefficient (k R : ℕ) : ℝ :=
  decode k R (Q (2*k) R) (Q (2*k-1) R)

def P (R : ℕ) : ℕ := ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, p

noncomputable def calibrated (k R : ℕ) : ℝ :=
  if Nat.Coprime k (P R) then
    (k : ℝ) * (Q (2*k) R - Q (2*k-1) R) / Q 2 R
  else 0

noncomputable def eulerFactor (R : ℕ) (z : ℂ) : ℂ :=
  ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, (1 - (p : ℂ)^(-(((2 : ℕ) : ℂ)*z)))

noncomputable def zeroSpectrum (R : ℕ) (z : ℂ) : ℂ :=
  eulerFactor R z * riemannZeta₁ (((2 : ℕ) : ℂ)*z)

noncomputable def poleSpectrum (R : ℕ) (z : ℂ) : ℂ :=
  (((2 : ℕ) : ℂ)*z-1) / zeroSpectrum R z

/-- Universal noncancellation of the even reference weights, including
indices sharing primes with the reference, with a uniform lower bound. -/
theorem universal_covariance_inversion :
    (∀ B R T : ℕ, 0 < T →
      (∀ d ∈ Finset.Icc 1 B, d ∣ T) →
      (∀ d ∈ Finset.Icc 1 R, d ∣ T) →
      Q B R = covariance B R T) ∧
    (∀ n R : ℕ, 0 < n →
      12 * (n : ℝ) * (Q n R - Q (n-1) R) =
        (ArithmeticFunction.moebius n : ℝ) * W n R) ∧
    (∀ k R : ℕ, 0 < k → 2 ≤ R →
      W (2*k) R ≠ 0 ∧
      1 / (L R : ℝ) ≤ |W (2*k) R| ∧
      coefficient k R = -(ArithmeticFunction.moebius (2*k) : ℝ)) := by
  sorry

/-- Two perturbed observations per index determine the exact integer
coefficients on any finite range with independently chosen references. -/
theorem finite_noisy_covariance_recovery (N : ℕ) (r : ℕ → ℕ)
    (u v : ℕ → ℝ)
    (hr : ∀ k ∈ Finset.Icc 1 N, 2 ≤ r k)
    (hu : ∀ k ∈ Finset.Icc 1 N,
      |u k - Q (2*k) (r k)| < 1 / (96 * (k : ℝ) * (L (r k) : ℝ)))
    (hv : ∀ k ∈ Finset.Icc 1 N,
      |v k - Q (2*k-1) (r k)| < 1 / (96 * (k : ℝ) * (L (r k) : ℝ))) :
    ∀ k ∈ Finset.Icc 1 N, ∀ a : ℤ,
      (|decode k (r k) (u k) (v k) - (a : ℝ)| < 1/2 ↔
        a = -ArithmeticFunction.moebius (2*k)) := by
  sorry

/-- Exact spectral recovery from either varying references or a single
calibration, without losing zeros, adding zeros, or changing multiplicities. -/
theorem calibrated_exact_spectral_correspondence :
    (∀ R : ℕ, 2 ≤ R → Q 2 R ≠ 0 ∧
      ∀ k : ℕ, 0 < k → calibrated k R =
        if Nat.Coprime k (P R) then (ArithmeticFunction.moebius k : ℝ) else 0) ∧
    (∀ r : ℕ → ℕ, (∀ k, 0 < k → 2 ≤ r k) →
      ∀ z : ℂ, 1/2 < z.re →
        LSeriesHasSum (fun k => (coefficient k (r k) : ℂ)) (((2 : ℕ) : ℂ)*z)
          (1 / ((1 - ((2 : ℕ) : ℂ)^(-(((2 : ℕ) : ℂ)*z))) * riemannZeta (((2 : ℕ) : ℂ)*z)))) ∧
    (∀ R : ℕ, 2 ≤ R → ∀ z : ℂ, 1/2 < z.re →
      LSeriesHasSum (fun k => (calibrated k R : ℂ)) (((2 : ℕ) : ℂ)*z)
        (poleSpectrum R z)) ∧
    (∀ (R : ℕ) (z : ℂ), ((2 : ℕ) : ℂ)*z ≠ 1 →
      poleSpectrum R z = 1 / (eulerFactor R z * riemannZeta (((2 : ℕ) : ℂ)*z))) ∧
    (∀ (R : ℕ) (z : ℂ), MeromorphicAt (poleSpectrum R) z ∧
      AnalyticAt ℂ (zeroSpectrum R) z) ∧
    (∀ R : ℕ, zeroSpectrum R (1/2 : ℂ) =
      ∏ p ∈ (Finset.Icc 1 R).filter Nat.Prime, (1 - (p : ℂ)⁻¹)) ∧
    (∀ R : ℕ, zeroSpectrum R (1/2 : ℂ) ≠ 0) ∧
    (∀ (R : ℕ) (z : ℂ), 0 < z.re →
      (zeroSpectrum R z = 0 ↔
        riemannZeta (((2 : ℕ) : ℂ)*z) = 0 ∧ 0 < (((2 : ℕ) : ℂ)*z).re ∧ (((2 : ℕ) : ℂ)*z).re < 1) ∧
      (zeroSpectrum R z = 0 →
        analyticOrderAt (zeroSpectrum R) z = analyticOrderAt riemannZeta (((2 : ℕ) : ℂ)*z))) ∧
    (∀ (R : ℕ) (z : ℂ) (m : ℕ), 0 < z.re → 0 < m →
      (meromorphicOrderAt (poleSpectrum R) z = -((m : ℤ) : WithTop ℤ) ↔
        riemannZeta (((2 : ℕ) : ℂ)*z) = 0 ∧ 0 < (((2 : ℕ) : ℂ)*z).re ∧ (((2 : ℕ) : ℂ)*z).re < 1 ∧
          analyticOrderAt riemannZeta (((2 : ℕ) : ℂ)*z) = m)) := by
  sorry


/-- Admissible unknown signs: only the sign at two is fixed. -/
def SignModel (f : ℕ → ℝ) : Prop :=
  f 1 = 1 ∧ f 2 = -1 ∧
  (∀ m n : ℕ, Nat.Coprime m n → f (m*n) = f m * f n) ∧
  (∀ p : ℕ, Nat.Prime p → f p = 1 ∨ f p = -1) ∧
  (∀ n : ℕ, ¬ Squarefree n → f n = 0)

noncomputable def signedSignal (f : ℕ → ℝ) (m B : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 B, f d * (((m % d : ℕ) : ℝ) / (d : ℝ))

noncomputable def signedMean (f : ℕ → ℝ) (B T : ℕ) : ℝ :=
  (∑ m ∈ Finset.range T, signedSignal f m B) / (T : ℝ)

/-- Actual complete-period diagonal variance of the unknown signal. -/
noncomputable def diagonalVariance (f : ℕ → ℝ) (B : ℕ) : ℝ :=
  (∑ m ∈ Finset.range B.factorial,
    (signedSignal f m B - signedMean f B B.factorial)^2) / (B.factorial : ℝ)

noncomputable def oddResponse (f : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ j ∈ (Finset.Icc 1 (p-1)).filter (fun j => ¬ 2 ∣ j), f j / (j : ℝ)

/-- All earlier diagonal observations are independent of later prime
signs. At twice the next odd prime the response never vanishes and its
sign becomes identifiable, without supplying any later signs. -/
theorem diagonal_first_observable_cutoff (f g : ℕ → ℝ)
    (hf : SignModel f) (hg : SignModel g)
    (p : ℕ) (hp : Nat.Prime p) (hp2 : 2 < p)
    (hprev : ∀ q : ℕ, Nat.Prime q → q < p → f q = g q) :
    (∀ B : ℕ, B < 2*p → diagonalVariance f B = diagonalVariance g B) ∧
    oddResponse f p ≠ 0 ∧
    (16 * (p : ℝ)^2 * (diagonalVariance f (2*p) - diagonalVariance f (2*p-1)) =
      1 + 2 * (p : ℝ) * f p * oddResponse f p) ∧
    (diagonalVariance f (2*p) = diagonalVariance g (2*p) ↔ f p = g p) := by
  sorry

/-- One complete-period variance observation per odd prime up to N
identifies every positive coefficient up to N, with no supplied odd
prime signs and no off-diagonal observations. -/
theorem diagonal_sparse_exact_identifiability (f g : ℕ → ℝ)
    (hf : SignModel f) (hg : SignModel g) (N : ℕ)
    (h : ∀ p : ℕ, Nat.Prime p → 2 < p → p ≤ N →
      diagonalVariance f (2*p) = diagonalVariance g (2*p)) :
    ∀ n : ℕ, 0 < n → n ≤ N → f n = g n := by
  sorry

/-- A common set of noisy diagonal observations identifies the same
coefficients whenever each candidate is within its strict half-gap
tolerance. The bound depends on earlier signs, not on later signs. -/
theorem diagonal_sparse_noisy_identifiability (f g : ℕ → ℝ)
    (hf : SignModel f) (hg : SignModel g) (N : ℕ) (x : ℕ → ℝ)
    (hx : ∀ p : ℕ, Nat.Prime p → 2 < p → p ≤ N →
      |x p - diagonalVariance f (2*p)| < |oddResponse f p / (8 * (p : ℝ))|)
    (hy : ∀ p : ℕ, Nat.Prime p → 2 < p → p ≤ N →
      |x p - diagonalVariance g (2*p)| < |oddResponse g p / (8 * (p : ℝ))|) :
    ∀ n : ℕ, 0 < n → n ≤ N → f n = g n := by
  sorry

 
/-- Rational finite-product completion and exact covariance kernel. -/
def rationalCompletion (s : ℕ → ℚ) (n : ℕ) : ℚ :=
  if Squarefree n then ∏ q ∈ n.primeFactors, s q else 0

def rationalVariance (f : ℕ → ℚ) (B : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc 1 B,
    (f i * f j) * (((Nat.gcd i j : ℚ)^2 - 1) / (((12 : ℕ) : ℚ) * (i : ℚ) * (j : ℚ)))

def rationalOddResponse (f : ℕ → ℚ) (p : ℕ) : ℚ :=
  ∑ j ∈ (Finset.Icc 1 (p-1)).filter (fun j => ¬ 2 ∣ j), f j / (j : ℚ)

def nearestSign (x base response : ℚ) : ℚ :=
  if |x - (base + (1 : ℚ)*response)| ≤ |x - (base + (-1 : ℚ)*response)|
  then 1 else -1

def predictSign (x : ℕ → ℚ) (p : ℕ) (s : ℕ → ℚ) : ℚ :=
  nearestSign (x p)
    (rationalVariance (rationalCompletion s) (2*p-1) +
      1 / (((16 : ℕ) : ℚ) * (p : ℚ)^2))
    (rationalOddResponse (rationalCompletion s) p / (((8 : ℕ) : ℚ) * (p : ℚ)))

def greedyStep (x : ℕ → ℚ) (p : ℕ) (s : ℕ → ℚ) : ℕ → ℚ :=
  fun q => if Nat.Prime p ∧ 2 < p ∧ q = p then predictSign x p s else s q

def greedySigns (x : ℕ → ℚ) (N : ℕ) : ℕ → ℚ :=
  Nat.rec (motive := fun _ => ℕ → ℚ)
    (fun q => if q = 2 then -1 else 1)
    (fun n s => greedyStep x (n+1) s) N

def rationalDecode (x : ℕ → ℚ) (N n : ℕ) : ℚ :=
  rationalCompletion (greedySigns x N) n

/-- Compatibility is expressed using the actual complete-period variance,
not the quadratic kernel used by the executable inverse. -/
def Compatible (x : ℕ → ℚ) (N : ℕ) (f : ℕ → ℝ) : Prop :=
  SignModel f ∧ ∀ p : ℕ, Nat.Prime p → 2 < p → p ≤ N →
    |(x p : ℝ) - diagonalVariance f (2*p)| <
      |oddResponse f p / (((8 : ℕ) : ℝ) * (p : ℝ))|

/-- The explicit rational inverse is correct for every compatible unknown
sign model, with just one observation per odd prime. -/
theorem rational_diagonal_decoder_correct (x : ℕ → ℚ) (f : ℕ → ℝ)
    (N : ℕ) (hf : Compatible x N f) :
    ∀ n : ℕ, 0 < n → n ≤ N → (rationalDecode x N n : ℝ) = f n := by
  sorry

/-- Ideal arithmetic spectrometer: exact rational data exist, the same
decoder works for arbitrary compatible signs, and its output for compatible
Möbius observations determines the complete meromorphic spectrum. -/
theorem ideal_zeta_spectrometer :
    (∃ x : ℕ → ℚ, ∀ N : ℕ, Compatible x N (fun n => (ArithmeticFunction.moebius n : ℝ))) ∧
    (∀ (x : ℕ → ℚ) (f : ℕ → ℝ) (N n : ℕ), Compatible x N f →
      0 < n → n ≤ N → (rationalDecode x N n : ℝ) = f n) ∧
    (∀ x : ℕ → ℚ,
      (∀ N : ℕ, Compatible x N (fun n => (ArithmeticFunction.moebius n : ℝ))) →
      ∃ H Z : ℂ → ℂ,
        (∀ z : ℂ, 1/2 < z.re →
          LSeriesHasSum (fun n => ((rationalDecode x n n : ℝ) : ℂ)) (2*z) (H z)) ∧
        (∀ z : ℂ, 2*z ≠ 1 → H z = 1 / riemannZeta (2*z)) ∧
        (∀ z : ℂ, H z = (2*z-1) / Z z) ∧
        (∀ z : ℂ, MeromorphicAt H z ∧ AnalyticAt ℂ Z z) ∧
        Z (1/2 : ℂ) = 1 ∧
        (∀ z : ℂ, 0 < z.re →
          (Z z = 0 ↔ riemannZeta (2*z) = 0 ∧ 0 < (2*z).re ∧ (2*z).re < 1) ∧
          (Z z = 0 → analyticOrderAt Z z = analyticOrderAt riemannZeta (2*z))) ∧
        (∀ (z : ℂ) (m : ℕ), 0 < z.re → 0 < m →
          (meromorphicOrderAt H z = -((m : ℤ) : WithTop ℤ) ↔
            riemannZeta (2*z) = 0 ∧ 0 < (2*z).re ∧ (2*z).re < 1 ∧
              analyticOrderAt riemannZeta (2*z) = m))) := by
  sorry

end TruncatedSieveFluxGeneralSpectrographComparator
