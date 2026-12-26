/- Reading edition
Defines prime share systems, dense modulus sets, kernel‑weighted prime sum inequalities,
Frobenius densities in a Galois extension, totally split primes, and smoothed logarithmic
prime sums with their integrated deviations.
-/

module

public import P.ZeroEstimates.Z.ZeroFreeRegionsForDedekindZeta
public import P.ZeroEstimates.Q.QuarticKernelPrimeSumGaps
public import Mathlib.RingTheory.Frobenius
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter NumberField

section Bounds8

variable {Γ : Type*} [Fintype Γ]

def isShareSystem (sh : Γ → ℕ → ℝ) : Prop :=
  (∀ c p, 0 ≤ sh c p) ∧ (∀ p, ∑ c, sh c p ≤ 1) ∧
    {p : ℕ | p.Prime ∧ ∑ c, sh c p ≠ 1}.Finite

open scoped Classical in
def isLogDenseModuli (𝒬 : Set ℕ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    c ≤ ∑ q ∈ Finset.Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊ with q ∈ 𝒬, (1 : ℝ) / q

def shareKernelBound (sh : Γ → ℕ → ℝ) (𝒬 : Set ℕ) (δ : ℝ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ q ∈ 𝒬, x ^ A ≤ q → (q : ℝ) ≤ x ^ B →
    ∀ c : Γ, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∑ p ∈ S, sh c p * Real.log p *
          (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (q * x / p) / (q * x)) ≤
        4 / Fintype.card Γ * Real.log q + C * x ^ (-δ)

def shareTruncatedKernelBound (sh : Γ → ℕ → ℝ) (𝒬 : Set ℕ) (δ : ℝ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ q ∈ 𝒬, x ^ A ≤ q → (q : ℝ) ≤ x ^ B →
    ∀ c : Γ, ∃ Z ≥ ((q : ℝ) * x) ^ 2, ∃ x' : ℝ, q * x * (1 - x ^ (-δ)) ≤ x' ∧ x' ≤ q * x ∧
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh c p * Real.log p *
          (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (x' / p) / x') ≤
        4 / Fintype.card Γ * Real.log q + C * x ^ (-δ)

end Bounds8

section Frobenius

variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

noncomputable def primesOfNormCount (K : Type*) [Field K] [NumberField K] (p : ℕ) : ℕ :=
  Nat.card {P : Ideal (𝓞 K) // P.IsPrime ∧ Ideal.absNorm P = p}

noncomputable def frobeniusShare (c : L ≃ₐ[ℚ] L) (p : ℕ) : ℝ :=
  if p.Prime ∧ ¬ (p : ℤ) ∣ discr L then
    (Nat.card {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ c P} : ℝ) /
      Nat.card {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L)}
  else 0

def splitPrimes : Set ℕ :=
  {p : ℕ | p.Prime ∧ frobeniusShare L 1 p = 1}

end Frobenius

section Weighted

noncomputable def logWeightedPrimeSum (a : ℕ → ℝ) (X : ℝ) : ℝ :=
  ∑ p ∈ Finset.Ioc 0 ⌊X⌋₊ with p.Prime, a p * Real.log p * Real.log (X / p)

noncomputable def integratedDeviation (a : ℕ → ℝ) (α : ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, (logWeightedPrimeSum a (rexp u) * rexp (-u) - α)

noncomputable def smoothedDeviation (a : ℕ → ℝ) (α : ℝ) : ℝ → ℝ :=
  expKernelSumTransform ![12, -24, 12] ![1, 2, 3] (integratedDeviation a α)

end Weighted

end ZeroEstimates
