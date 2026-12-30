module

public import AbcConjecture.NumberFields.Effective.FiltrationSteps.NormalIntervals
import AbcConjecture.Foundations.WittJets.LiouvillePoints.RelativeLengths.OnePrime

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace AbcNumberFields.E.Steps
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets HCone ValLat
open AbcFoundations.Heights.Setup (supp)

namespace PIndex

theorem log_mul_eq_sum (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ supp m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem sum_log_le {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

theorem exponent_nonneg {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

end PIndex

open PIndex in
theorem e1 : E1 := by
  intro A m φ U U' hφ
  refine ⟨?_, ?_⟩
  · unfold lenAt
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [log_mul_eq_sum]
    unfold lenAt
    exact sum_log_le fun ℓ => WindowLength.windowLengthAtPrime_le ℓ (exponent_nonneg hφ ℓ) U U'

open PIndex in
theorem e2 : E2 := by
  intro A m φ U U' U'' hφ
  simp only [lenAt, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_le fun ℓ => WindowLength.windowLengthAtPrime_triangle ℓ (exponent_nonneg hφ ℓ) U U' U''

end AbcNumberFields.E.Steps
