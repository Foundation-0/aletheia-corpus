module

public import Mathlib

public section

namespace TruncatedSieveFluxComparator

/-- The classical integer Möbius function, embedded into the reals. -/
noncomputable def moebiusReal (d : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius d : ℤ) : ℝ)

/-- The signed sum of fractional parts, with integer remainder notation. -/
noncomputable def roundingError (m B : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 B,
    moebiusReal d * (((m % d : ℕ) : ℝ) / (d : ℝ))

/-- The mean on the integers from zero to T-1. -/
noncomputable def empiricalErrorMean (B T : ℕ) : ℝ :=
  (∑ m ∈ Finset.range T, roundingError m B) / (T : ℝ)

/-- The mean squared deviation from that mean. -/
noncomputable def empiricalSecondMoment (B T : ℕ) : ℝ :=
  (∑ m ∈ Finset.range T,
    (roundingError m B - empiricalErrorMean B T) ^ 2) / (T : ℝ)

/-- Positive linear variance asymptotic, with an explicit positive
lower bound on the leading coefficient and a universal square-root error.
The same constants work for all positive cutoffs and full common periods. -/
theorem variance_asymptotic :
    ∃ C K : ℝ, (1/384 : ℝ) ≤ C ∧ 0 ≤ K ∧
      ∀ B T : ℕ, 0 < B → 0 < T →
        (∀ d ∈ Finset.Icc 1 B, d ∣ T) →
        |empiricalSecondMoment B T - C*(B : ℝ)| ≤ K*Real.sqrt (B : ℝ) := by
  sorry

end TruncatedSieveFluxComparator
