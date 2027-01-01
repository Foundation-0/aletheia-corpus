import Ising.PaperII.Moments.Thermodynamics.Main
import Ising.PaperII.Moments.Heights.Main
import Ising.PaperII.Moments.Measures.Main

/-!
# Stage ExAP: the pressure in a uniform magnetic field (definitions and bridges)

Section 4.1-4.2 of `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`
("On the exact solution of the three-dimensional Ising model"), tex 687-758 and 3959-3991.

Conventions (E2, E3 of the stage plan): `K ≥ 0` is the isotropic coupling, `h` the dimensionless
field, `ψ₃(K, h) = pressure (fun _ ↦ K) h`, `y = e^{-4K} = exAE_y K`,
`d = d(K) = (1 - y)/4 = exAE_d K`, `x = sech² h` is written `1 / Real.cosh h ^ 2`, and
`d x = exAE_d K / Real.cosh h ^ 2`. The moments are `M_n(K) = exAE_M n K = 2 d^n B_n(y)`, the
thermodynamic measure is `ν_K = exAG_nu K`, the magnetization is `m(K, h) = exAG_mag K h`.

Definitions of this stage:

* `exAP_chi K = 1 + Σ_{n ≥ 1} M_n(K)`, the zero-field susceptibility `χ(K)` of tex 750 as a real
  number (a `tsum`: meaningful where the moments are summable);
* `exAP_chiE K`, the same sum in `[0, ∞]`, in which the divergence of `χ` can be stated;
* `exAP_psiSeries R K h`, `exAP_psiProduct R K h`: the truncated pressures `ψ_{3,R}(K, h)` of
  (field:tail), keeping `R` terms of the series, respectively `R` factors of the product.

Bridges proved here:

* `exAP_sech_sq_mem`, `exAP_one_sub_abs_tanh_sq`: `0 < sech² h ≤ 1` and
  `1 - |tanh h|² = sech² h`;
* `exAP_c_eq`: the scaled product coefficients `c_n = d^n A_n(y)` of tex 3959 are the product
  coefficients `exAB_c` of the moment sequence of `ν_K` (stage ExAB), by uniqueness of the
  solution of the divisor relation;
* `exAP_M_nonneg`, `exAP_M_le_one`, `exAP_M_antitone`: the moments are nonnegative, at most `1`
  and nonincreasing;
* `exAP_chiE_eq_ofReal`: `exAP_chiE K = exAP_chi K` when the moments are summable.
-/

open Filter Topology MeasureTheory Polynomial

open scoped ENNReal

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The zero-field susceptibility `χ(K) = 1 + Σ_{n ≥ 1} M_n(K)` of tex 750 (with respect to the
dimensionless field `h`), as a real number. The index `n ≥ 1` is written `n + 1`. The value is a
`tsum`: it is the genuine sum where `Σ M_n(K)` converges and `1` otherwise; statements about it
carry the summability. -/
def exAP_chi (K : ℝ) : ℝ := 1 + ∑' n : ℕ, exAE_M (n + 1) K

/-- The zero-field susceptibility `χ(K) = 1 + Σ_{n ≥ 1} M_n(K)` of tex 750 as an element of
`[0, ∞]`; for `K ≥ 0` the moments are nonnegative, so this is the sum of the series whether or
not it converges. -/
def exAP_chiE (K : ℝ) : ℝ≥0∞ := 1 + ∑' n : ℕ, ENNReal.ofReal (exAE_M (n + 1) K)

/-- The truncated pressure `ψ_{3,R}(K, h)` of (field:tail) obtained by keeping the first `R`
terms of the series (field:global-series):
`3K + log(2 cosh h) - Σ_{n=1}^{R} (B_n(y)/n) (d sech² h)^n`. -/
def exAP_psiSeries (R : ℕ) (K h : ℝ) : ℝ :=
  3 * K + Real.log (2 * Real.cosh h) - ∑ n ∈ Finset.range R,
    aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) * (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)

/-- The truncated pressure `ψ_{3,R}(K, h)` of (field:tail) obtained by keeping the first `R`
factors of the product (field:global-product):
`log (2 e^{3K} cosh h ∏_{n=1}^{R} [1 - A_n(y) (d sech² h)^n])`. -/
def exAP_psiProduct (R : ℕ) (K h : ℝ) : ℝ :=
  Real.log (2 * Real.exp (3 * K) * Real.cosh h * ∏ n ∈ Finset.range R,
    (1 - aeval (exAE_y K) (exAE_A (n + 1)) * (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)))

end

/-! ### The field variable `x = sech² h` -/

/-- `0 < sech² h ≤ 1` for every real `h`. -/
theorem exAP_sech_sq_mem (h : ℝ) : 0 < 1 / Real.cosh h ^ 2 ∧ 1 / Real.cosh h ^ 2 ≤ 1 := by
  have h1 : 1 ≤ Real.cosh h := Real.one_le_cosh h
  have h2 : (1 : ℝ) ≤ Real.cosh h ^ 2 := one_le_pow₀ h1
  exact ⟨by positivity, (div_le_one (by positivity)).2 h2⟩

/-- `1 - |tanh h|² = sech² h`: the lower limit `|tanh h|` of (field:global-integral) corresponds
to `x = sech² h` under `x = 1 - u²`. -/
theorem exAP_one_sub_abs_tanh_sq (h : ℝ) : 1 - |Real.tanh h| ^ 2 = 1 / Real.cosh h ^ 2 := by
  rw [sq_abs, exAG_one_div_cosh_sq]

/-- `0 ≤ |tanh h| < 1`. -/
theorem exAP_abs_tanh_mem (h : ℝ) : 0 ≤ |Real.tanh h| ∧ |Real.tanh h| < 1 :=
  ⟨abs_nonneg _, abs_lt.2 ⟨Real.neg_one_lt_tanh h, Real.tanh_lt_one h⟩⟩

/-- `d sech² h = d · sech² h`, and its powers: `(d / cosh² h)^n = d^n (1/cosh² h)^n`. -/
theorem exAP_dx_pow (K h : ℝ) (n : ℕ) :
    (exAE_d K / Real.cosh h ^ 2) ^ n = exAE_d K ^ n * (1 / Real.cosh h ^ 2) ^ n := by
  rw [div_eq_mul_one_div, mul_pow]

/-! ### The moments -/

/-- The tail estimate (ons:measure-tail) for `ν_K`, in the form used by stage ExAB. -/
theorem exAP_htail (K : ℝ) (hK : 0 ≤ K) :
    ∀ s : ℝ, 0 < s → s ≤ 1 → (exAG_nu K).real (Set.Icc (1 - s) 1) ≤ 2 * Real.sqrt s :=
  fun s hs0 hs1 ↦ exAG_tail K hK s hs0 hs1

/-- `M_n(K) ≥ 0` for `K ≥ 0` and every `n`. -/
theorem exAP_M_nonneg (K : ℝ) (hK : 0 ≤ K) (n : ℕ) : 0 ≤ exAE_M n K := by
  rw [← exAG_moment_eq K hK n]
  exact exAB_moment_nonneg _ (exAG_nu_support K) n

/-- `M_n(K) ≤ 1` for `K ≥ 0` and every `n`. -/
theorem exAP_M_le_one (K : ℝ) (hK : 0 ≤ K) (n : ℕ) : exAE_M n K ≤ 1 := by
  rw [← exAG_moment_eq K hK n]
  exact exAB_moment_le_one _ (exAG_nu_support K) n

/-- The moments `M_n(K)` are nonincreasing in `n` (tex 3987: "the sequence `M_n` is nonnegative
and nonincreasing"), for `K ≥ 0`. -/
theorem exAP_M_antitone (K : ℝ) (hK : 0 ≤ K) : Antitone fun n : ℕ ↦ exAE_M n K := by
  have h := exAB_moment_antitone (exAG_nu K) (exAG_nu_support K)
  intro a b hab
  have := h hab
  rwa [exAG_moment_eq K hK, exAG_moment_eq K hK] at this

/-- `M_0(K) = 1`. -/
theorem exAP_M_zero (K : ℝ) : exAE_M 0 K = 1 := by
  simp [exAE_M]

/-- The summability of `Σ M_n(K)/n` (the majorant of tex 743), for `K ≥ 0`. -/
theorem exAP_summable_moment_div (K : ℝ) (hK : 0 ≤ K) :
    Summable fun n : ℕ ↦ exAB_moment (exAG_nu K) (n + 1) / (n + 1) :=
  exAB_summable_moment_div _ (exAG_nu_support K) (exAP_htail K hK)

/-- The summability of `Σ M_n(K) x^n/n` at `x = sech² h`, for `K ≥ 0` and every real `h`
(including `h = 0`, where `x = 1`). -/
theorem exAP_summable_moment_pow_div (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    Summable fun n : ℕ ↦
      exAB_moment (exAG_nu K) (n + 1) * (1 / Real.cosh h ^ 2) ^ (n + 1) / (n + 1) :=
  exAB_summable_moment_pow_div_of_le _ (exAG_nu_support K) _ (exAP_sech_sq_mem h).1.le
    (exAP_sech_sq_mem h).2 (exAP_summable_moment_div K hK)

/-- The `n`-th term of (field:global-series) is half the `n`-th term of the logarithm expansion:
`(B_n(y)/n) (d sech² h)^n = ½ M_n(K) (sech² h)^n / n`, for `n ≥ 1` written `n + 1`. -/
theorem exAP_series_term (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (n : ℕ) :
    aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) * (exAE_d K / Real.cosh h ^ 2) ^ (n + 1) =
      1 / 2 * (exAB_moment (exAG_nu K) (n + 1) * (1 / Real.cosh h ^ 2) ^ (n + 1) / (n + 1)) := by
  rw [exAG_moment_eq K hK, exAG_M_eq K (n + 1) (by omega), exAP_dx_pow]
  ring

/-! ### The scaled product coefficients `c_n = d^n A_n(y)` -/

/-- **The scaled product coefficients (tex 3959, 3973).** For `K ≥ 0` and `n ≥ 1`,
`c_n = d^n A_n(y)` is the `n`-th product coefficient `exAB_c` of the sequence `b_n = M_n(K)/2`
of half-moments of `ν_K`: both solve the scaled divisor relation
`b_N = Σ_{n ∣ N} n c_n^{N/n}`, which has a unique solution. -/
theorem exAP_c_eq (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    exAE_d K ^ n * aeval (exAE_y K) (exAE_A n) = exAB_c (exAB_b (exAG_nu K)) n := by
  refine exAB_c_unique (exAB_b (exAG_nu K))
    (fun n ↦ exAE_d K ^ n * aeval (exAE_y K) (exAE_A n)) (fun N hN ↦ ?_) n hn
  have hdiv := congrArg (aeval (exAE_y K)) (exAE_divisor N hN)
  rw [map_sum] at hdiv
  rw [exAB_b, exAG_moment_eq K hK, exAG_M_eq K N hN, mul_assoc, mul_div_cancel_left₀ _
    (two_ne_zero), hdiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mem_divisors hm
  have hm0 : 0 < m := Nat.pos_of_mem_divisors hm
  rw [Nat.mul_div_cancel_left q hm0, map_mul, map_pow, map_natCast, mul_pow, ← pow_mul]
  ring

/-- The `n`-th factor of (field:global-product) in terms of `c_n` and `x = sech² h`:
`A_n(y) (d sech² h)^n = c_n x^n`. -/
theorem exAP_factor_eq (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    aeval (exAE_y K) (exAE_A n) * (exAE_d K / Real.cosh h ^ 2) ^ n =
      exAB_c (exAB_b (exAG_nu K)) n * (1 / Real.cosh h ^ 2) ^ n := by
  rw [← exAP_c_eq K hK n hn, exAP_dx_pow]
  ring

/-! ### The susceptibility sum -/

/-- For `K ≥ 0`, if the moments are summable then the extended susceptibility is the real one:
`exAP_chiE K = exAP_chi K`. -/
theorem exAP_chiE_eq_ofReal (K : ℝ) (hK : 0 ≤ K)
    (hs : Summable fun n : ℕ ↦ exAE_M (n + 1) K) :
    exAP_chiE K = ENNReal.ofReal (exAP_chi K) := by
  have h0 : ∀ n : ℕ, 0 ≤ exAE_M (n + 1) K := fun n ↦ exAP_M_nonneg K hK _
  rw [exAP_chiE, exAP_chi, ENNReal.ofReal_add zero_le_one (tsum_nonneg h0),
    ENNReal.ofReal_one, ENNReal.ofReal_tsum_of_nonneg h0 hs]

/-- For `K ≥ 0`, the extended susceptibility is finite exactly when the moments are summable. -/
theorem exAP_chiE_ne_top_iff (K : ℝ) (hK : 0 ≤ K) :
    exAP_chiE K ≠ ⊤ ↔ Summable fun n : ℕ ↦ exAE_M (n + 1) K := by
  have h0 : ∀ n : ℕ, 0 ≤ exAE_M (n + 1) K := fun n ↦ exAP_M_nonneg K hK _
  constructor
  · intro h
    have h1 : ∑' n : ℕ, ENNReal.ofReal (exAE_M (n + 1) K) ≠ ⊤ := by
      intro htop
      exact h (by rw [exAP_chiE, htop, add_top])
    have h2 := ENNReal.summable_toReal h1
    refine h2.congr fun n ↦ ?_
    rw [ENNReal.toReal_ofReal (h0 n)]
  · intro hs
    rw [exAP_chiE_eq_ofReal K hK hs]
    exact ENNReal.ofReal_ne_top

end Ising3D
