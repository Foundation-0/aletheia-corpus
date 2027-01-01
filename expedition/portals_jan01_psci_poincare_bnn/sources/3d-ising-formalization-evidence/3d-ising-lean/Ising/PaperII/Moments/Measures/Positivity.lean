import Ising.PaperII.Moments.Measures.Bound
import Ising.PaperII.Moments.Measures.Unit
import Ising.PaperII.Moments.Measures.Factor
import Ising.PaperII.Moments.Measures.Product

/-!
# Stage ExAB: positivity of the product factors for the moments of a measure on `[0,1]`

Generic form of tex 3959-3977 of `cubic_ising_onsager.tex`. For a probability measure `ν`
carried by `[0,1]` put `b_n = M_n/2` (`exAB_b`), let `g(x) = exp(-∑ b_n x^n/n) = 1 - ∑ u_n x^n`
(`exAB_unit`, `exAB_u`) and let `c_n` be the product coefficients of `b` (`exAB_c`), so that
formally `g(x) = ∏ (1 - c_n x^n)` (`exAB_factorisation`).

* `exAB_moment_logconvex`: `M_{n+1}² ≤ M_n M_{n+2}` (Cauchy-Schwarz);
* `exAB_u_nonneg`: `u_n ≥ 0`;
* `exAB_c_bounds`: `0 ≤ c_n ≤ M_n/(2n) ≤ 1/(2n)`;
* `exAB_factor_bounds`: the factors `1 - c_n x^n` are at least `1/2` on `0 ≤ x ≤ 1`;
* `exAB_summable_abs_log`: `∑ |log(1 - c_n x^n)| ≤ 2 ∑ c_n < ∞`;
* `exAB_product_hasSum`: `∑ -log(1 - c_n x^n) = (1/2) ∑ M_N x^N / N`;
* `exAB_product_tendsto`, `exAB_product_tendsto_integral`: the partial products converge to
  `exp(-(1/2) ∑ M_N x^N/N) = exp((1/2) ∫ log(1 - t x) dν)`;
* `exAB_product_truncation`, `exAB_product_tail`: the truncation error of the product is between
  `0` and the tail of the moment series, hence at most `√(π/R)` under the tail estimate.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Ising3D

/-- The sequence `b_n = M_n/2` of a measure on the line (tex 3959). -/
noncomputable def exAB_b (ν : Measure ℝ) (n : ℕ) : ℝ := exAB_moment ν n / 2

/-- **Log-convexity of the moments (tex 3967).** For a finite measure carried by `[0,1]`,
`M_{n+1}² ≤ M_n M_{n+2}` (Cauchy-Schwarz, in the form `∫ t^n (z - t)² dν ≥ 0` for all `z`). -/
theorem exAB_moment_logconvex (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (n : ℕ) : exAB_moment ν (n + 1) ^ 2 ≤ exAB_moment ν n * exAB_moment ν (n + 2) := by
  have hq : ∀ z : ℝ, 0 ≤ exAB_moment ν n * (z * z) + -2 * exAB_moment ν (n + 1) * z +
      exAB_moment ν (n + 2) := by
    intro z
    have hi := exAB_integrable_pow ν hν
    have heq : exAB_moment ν n * (z * z) + -2 * exAB_moment ν (n + 1) * z +
        exAB_moment ν (n + 2) = ∫ t, t ^ n * (z - t) ^ 2 ∂ν := by
      have hpt : ∀ t : ℝ, t ^ n * (z - t) ^ 2 =
          z * z * t ^ n + -2 * z * t ^ (n + 1) + t ^ (n + 2) := fun t ↦ by ring
      have h1 : Integrable (fun t : ℝ ↦ z * z * t ^ n) ν := (hi n).const_mul _
      have h2 : Integrable (fun t : ℝ ↦ -2 * z * t ^ (n + 1)) ν := (hi (n + 1)).const_mul _
      have h12 : Integrable (fun t : ℝ ↦ z * z * t ^ n + -2 * z * t ^ (n + 1)) ν := h1.add h2
      simp_rw [hpt]
      rw [integral_add h12 (hi (n + 2)), integral_add h1 h2, integral_const_mul,
        integral_const_mul]
      simp only [exAB_moment]
      ring
    rw [heq]
    refine integral_nonneg_of_ae ?_
    filter_upwards [exAB_ae_mem ν hν] with t ht
    exact mul_nonneg (pow_nonneg ht.1 n) (sq_nonneg _)
  have h := discrim_le_zero hq
  rw [discrim] at h
  nlinarith [h]

/-- **Nonnegativity of the `u_n` (tex 3959-3971).** For a probability measure carried by
`[0,1]` and `b_n = M_n/2`, the coefficients of
`g(x) = exp(-∑ b_n x^n/n) = 1 - ∑_{n ≥ 1} u_n x^n` satisfy `u_n ≥ 0` for all `n ≥ 1`. -/
theorem exAB_u_nonneg (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (n : ℕ) (hn : 1 ≤ n) : 0 ≤ exAB_u (exAB_b ν) n :=
  exAB_u_nonneg_of_logConvex (exAB_moment ν) (exAB_moment_zero ν) (exAB_moment_nonneg ν hν)
    (exAB_moment_logconvex ν hν) n hn

/-- **The formal factorisation of the unit.** For every real sequence `b`, the unit
`g(x) = exp(-∑ b_n x^n/n)` and the finite product `∏_{n=1}^{R} (1 - c_n x^n)` have the same
coefficients through degree `R`: formally `g(x) = ∏_{n ≥ 1} (1 - c_n x^n)`. -/
theorem exAB_factorisation (b : ℕ → ℝ) (R k : ℕ) (hk : k ≤ R) :
    PowerSeries.coeff k (exAB_unit b) = PowerSeries.coeff k
      (∏ n ∈ Finset.Icc 1 R, (1 - PowerSeries.C (exAB_c b n) * PowerSeries.X ^ n)) :=
  exAB_factor_coeff b (exAB_unit b) (exAB_unit_coeff_zero b) (exAB_unit_rec b) R k hk

/-- The product coefficients are nonnegative as soon as all `u_n`, `n ≥ 1`, are (tex 3973). -/
theorem exAB_c_nonneg_of_u (b : ℕ → ℝ) (hu : ∀ n : ℕ, 1 ≤ n → 0 ≤ exAB_u b n) (n : ℕ) :
    0 ≤ exAB_c b n :=
  exAB_c_nonneg_of_series b (exAB_unit b) (exAB_unit_coeff_zero b) (exAB_unit_rec b)
    (fun k hk ↦ by
      have h := hu k hk
      unfold exAB_u at h
      linarith) n

/-- **`c_n ≥ 0` (tex 3973-3974).** For a probability measure carried by `[0,1]`, the product
coefficients of `b_n = M_n/2` are nonnegative. -/
theorem exAB_c_nonneg (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (n : ℕ) : 0 ≤ exAB_c (exAB_b ν) n :=
  exAB_c_nonneg_of_u (exAB_b ν) (exAB_u_nonneg ν hν) n

/-- **The bounds `0 ≤ c_n ≤ b_n/n = M_n/(2n) ≤ 1/(2n)` (tex 3974-3976).** -/
theorem exAB_c_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ exAB_c (exAB_b ν) n ∧ exAB_c (exAB_b ν) n ≤ exAB_moment ν n / (2 * n) ∧
      exAB_moment ν n / (2 * n) ≤ 1 / (2 * n) := by
  refine ⟨exAB_c_nonneg ν hν n, ?_, ?_⟩
  · have h := exAB_c_le_of_nonneg (exAB_b ν) (exAB_c_nonneg ν hν) n hn
    rwa [exAB_b, div_div] at h
  · exact div_le_div_of_nonneg_right (exAB_moment_le_one ν hν n) (by positivity)

/-- The divisor sum of the product coefficients of `b` is `b` itself (the divisor relation). -/
theorem exAB_divSum_c (b : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) : exAB_divSum (exAB_c b) N = b N :=
  (exAB_c_divisor b N hN).symm

/-- **The scaled divisor relation `M_N/2 = ∑_{n ∣ N} n c_n^{N/n}` (tex 716-718, 3974).** -/
theorem exAB_divisor_relation (ν : Measure ℝ) (N : ℕ) (hN : 1 ≤ N) :
    exAB_moment ν N / 2 = ∑ n ∈ N.divisors, (n : ℝ) * exAB_c (exAB_b ν) n ^ (N / n) :=
  exAB_c_divisor (exAB_b ν) N hN

/-- **The factors are at least `1/2` (tex 3976).** For `0 ≤ x ≤ 1` and `n ≥ 1`,
`0 ≤ c_n x^n ≤ 1/2`, hence `1 - c_n x^n ≥ 1/2`; in particular the factors are positive. -/
theorem exAB_factor_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ exAB_c (exAB_b ν) n * x ^ n ∧ exAB_c (exAB_b ν) n * x ^ n ≤ 1 / 2 ∧
      1 / 2 ≤ 1 - exAB_c (exAB_b ν) n * x ^ n := by
  obtain ⟨h0, h1, h2⟩ := exAB_c_bounds ν hν n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : exAB_c (exAB_b ν) n ≤ 1 / 2 := by
    refine (h1.trans h2).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hle : exAB_c (exAB_b ν) n * x ^ n ≤ 1 / 2 :=
    (mul_le_of_le_one_right h0 (pow_le_one₀ hx0 hx1)).trans hc
  exact ⟨mul_nonneg h0 (pow_nonneg hx0 n), hle, by linarith⟩

/-- **`∑ c_n < ∞` (tex 3976).** If `∑ M_n/n` converges then so does `∑ c_n`. -/
theorem exAB_summable_c (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (hsum : Summable fun n : ℕ ↦ exAB_moment ν (n + 1) / (n + 1)) :
    Summable fun n : ℕ ↦ exAB_c (exAB_b ν) (n + 1) := by
  refine Summable.of_nonneg_of_le (fun n ↦ exAB_c_nonneg ν hν _) (fun n ↦ ?_)
    (hsum.mul_left (1 / 2))
  have h := (exAB_c_bounds ν hν (n + 1) (Nat.succ_pos n)).2.1
  rw [Nat.cast_add_one] at h
  calc exAB_c (exAB_b ν) (n + 1) ≤ exAB_moment ν (n + 1) / (2 * ((n : ℝ) + 1)) := h
    _ = 1 / 2 * (exAB_moment ν (n + 1) / ((n : ℝ) + 1)) := by field_simp

/-- **`∑ |log(1 - c_n x^n)| ≤ 2 ∑ c_n < ∞` (tex 3976).** For `0 ≤ x ≤ 1`, each
`|log(1 - c_n x^n)|` is at most `2 c_n`; if `∑ M_n/n` converges, the logarithmic sum converges
absolutely and is bounded by `2 ∑ c_n`. -/
theorem exAB_summable_abs_log (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∀ n : ℕ, 1 ≤ n → |Real.log (1 - exAB_c (exAB_b ν) n * x ^ n)| ≤
      2 * exAB_c (exAB_b ν) n) ∧
    ((Summable fun n : ℕ ↦ exAB_moment ν (n + 1) / (n + 1)) →
      (Summable fun n : ℕ ↦ |Real.log (1 - exAB_c (exAB_b ν) (n + 1) * x ^ (n + 1))|) ∧
      ∑' n : ℕ, |Real.log (1 - exAB_c (exAB_b ν) (n + 1) * x ^ (n + 1))| ≤
        2 * ∑' n : ℕ, exAB_c (exAB_b ν) (n + 1)) := by
  have hpt : ∀ n : ℕ, 1 ≤ n → |Real.log (1 - exAB_c (exAB_b ν) n * x ^ n)| ≤
      2 * exAB_c (exAB_b ν) n := by
    intro n hn
    obtain ⟨h0, h1, -⟩ := exAB_factor_bounds ν hν x hx0 hx1 n hn
    refine (exAB_abs_log_le _ h0 h1).trans ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (exAB_c_nonneg ν hν n) (pow_le_one₀ hx0 hx1)) (by norm_num)
  refine ⟨hpt, fun hsum ↦ ?_⟩
  have hc := (exAB_summable_c ν hν hsum).mul_left 2
  have hs : Summable fun n : ℕ ↦ |Real.log (1 - exAB_c (exAB_b ν) (n + 1) * x ^ (n + 1))| :=
    Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ hpt (n + 1) (Nat.succ_pos n)) hc
  refine ⟨hs, ?_⟩
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun n ↦ hpt (n + 1) (Nat.succ_pos n)) hs hc

/-- The general term of the moment series in the notation of `exAB_divSum`. -/
theorem exAB_divSum_term (ν : Measure ℝ) (x : ℝ) (N : ℕ) :
    exAB_divSum (exAB_c (exAB_b ν)) (N + 1) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ) =
      1 / 2 * (exAB_moment ν (N + 1) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) := by
  rw [exAB_divSum_c _ _ (Nat.succ_pos N), exAB_b]
  ring

/-- **The logarithms of the factors sum to the moment series (tex 3976).** Let `0 ≤ x ≤ 1` and
assume `∑ M_N x^N / N < ∞` (automatic for `x < 1`). Then
`∑_{n ≥ 1} -log(1 - c_n x^n) = (1/2) ∑_{N ≥ 1} M_N x^N / N = ∑_N b_N x^N / N`. -/
theorem exAB_product_hasSum (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hS : Summable fun N : ℕ ↦ exAB_moment ν (N + 1) * x ^ (N + 1) / (N + 1)) :
    HasSum (fun n : ℕ ↦ -Real.log (1 - exAB_c (exAB_b ν) (n + 1) * x ^ (n + 1)))
      (1 / 2 * ∑' N : ℕ, exAB_moment ν (N + 1) * x ^ (N + 1) / (N + 1)) := by
  have hS2 : Summable fun N : ℕ ↦
      exAB_divSum (exAB_c (exAB_b ν)) (N + 1) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ) := by
    simp_rw [exAB_divSum_term, Nat.cast_add_one]
    exact hS.mul_left _
  have h := exAB_hasSum_neg_log (exAB_c (exAB_b ν)) x (exAB_c_nonneg ν hν) hx0
    (fun n hn ↦ lt_of_le_of_lt (exAB_factor_bounds ν hν x hx0 hx1 n hn).2.1 (by norm_num)) hS2
  simp_rw [exAB_divSum_term, Nat.cast_add_one] at h
  rwa [tsum_mul_left] at h

/-- **Convergence of the product (`field:global-product`, generic form; tex 709-711, 3977).**
Under the hypotheses of `exAB_product_hasSum`, the partial products
`∏_{n=1}^{R} (1 - c_n x^n)` converge to `exp(-(1/2) ∑_{N ≥ 1} M_N x^N / N)`. -/
theorem exAB_product_tendsto (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hS : Summable fun N : ℕ ↦ exAB_moment ν (N + 1) * x ^ (N + 1) / (N + 1)) :
    Tendsto (fun R : ℕ ↦ ∏ n ∈ Finset.range R, (1 - exAB_c (exAB_b ν) (n + 1) * x ^ (n + 1)))
      atTop (𝓝 (Real.exp (-(1 / 2 * ∑' N : ℕ,
        exAB_moment ν (N + 1) * x ^ (N + 1) / (N + 1))))) := by
  have h := (exAB_product_hasSum ν hν x hx0 hx1 hS).tendsto_sum_nat
  have h2 := (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp h
  refine h2.congr fun R ↦ ?_
  simp only [Function.comp, Finset.sum_neg_distrib, neg_neg]
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  exact Real.exp_log (by
    linarith [(exAB_factor_bounds ν hν x hx0 hx1 (n + 1) (Nat.succ_pos n)).2.2])

/-- **The product and the logarithmic integral (`field:global-product`, generic form).** Under
the hypotheses of `exAB_product_hasSum`, the partial products `∏_{n=1}^{R} (1 - c_n x^n)`
converge to `exp((1/2) ∫ log(1 - t x) dν)`. -/
theorem exAB_product_tendsto_integral (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hS : Summable fun N : ℕ ↦ exAB_moment ν (N + 1) * x ^ (N + 1) / (N + 1)) :
    Tendsto (fun R : ℕ ↦ ∏ n ∈ Finset.range R, (1 - exAB_c (exAB_b ν) (n + 1) * x ^ (n + 1)))
      atTop (𝓝 (Real.exp (1 / 2 * ∫ t, Real.log (1 - t * x) ∂ν))) := by
  have h := exAB_product_tendsto ν hν x hx0 hx1 hS
  rw [(exAB_log_expansion_general ν hν x hx0 hx1 hS).2.tsum_eq] at h
  have he : -(1 / 2 * -∫ t, Real.log (1 - t * x) ∂ν) =
      1 / 2 * ∫ t, Real.log (1 - t * x) ∂ν := by ring
  rwa [he] at h

/-- **Truncation of the product (tex 3977).** Under the hypotheses of `exAB_product_hasSum`,
for every `R` the sum of the logarithms of the first `R` factors exceeds its limit
`-(1/2) ∑_{N ≥ 1} M_N x^N / N` by an amount between `0` and the tail
`(1/2) ∑_{N > R} M_N x^N / N` of the moment series. -/
theorem exAB_product_truncation (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hS : Summable fun N : ℕ ↦ exAB_moment ν (N + 1) * x ^ (N + 1) / (N + 1)) (R : ℕ) :
    0 ≤ ∑ n ∈ Finset.range R, Real.log (1 - exAB_c (exAB_b ν) (n + 1) * x ^ (n + 1)) +
        1 / 2 * ∑' N : ℕ, exAB_moment ν (N + 1) * x ^ (N + 1) / (N + 1) ∧
      ∑ n ∈ Finset.range R, Real.log (1 - exAB_c (exAB_b ν) (n + 1) * x ^ (n + 1)) +
        1 / 2 * ∑' N : ℕ, exAB_moment ν (N + 1) * x ^ (N + 1) / (N + 1) ≤
        1 / 2 * ∑' N : ℕ,
          exAB_moment ν (N + R + 1) * x ^ (N + R + 1) / ((N + R + 1 : ℕ) : ℝ) := by
  have hS2 : Summable fun N : ℕ ↦
      exAB_divSum (exAB_c (exAB_b ν)) (N + 1) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ) := by
    simp_rw [exAB_divSum_term, Nat.cast_add_one]
    exact hS.mul_left _
  have h := exAB_prod_truncation (exAB_c (exAB_b ν)) x (exAB_c_nonneg ν hν) hx0
    (fun n hn ↦ lt_of_le_of_lt (exAB_factor_bounds ν hν x hx0 hx1 n hn).2.1 (by norm_num)) hS2 R
  have hmain : ∑' N : ℕ,
      exAB_divSum (exAB_c (exAB_b ν)) (N + 1) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ) =
      1 / 2 * ∑' N : ℕ, exAB_moment ν (N + 1) * x ^ (N + 1) / ((N : ℝ) + 1) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun N ↦ by rw [exAB_divSum_term, Nat.cast_add_one]
  have htl : ∑' N : ℕ, exAB_divSum (exAB_c (exAB_b ν)) (N + R + 1) * x ^ (N + R + 1) /
      ((N + R + 1 : ℕ) : ℝ) =
      1 / 2 * ∑' N : ℕ,
        exAB_moment ν (N + R + 1) * x ^ (N + R + 1) / ((N + R + 1 : ℕ) : ℝ) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun N ↦ exAB_divSum_term ν x (N + R)
  rw [hmain, htl] at h
  exact h

/-- **The uniform tail estimate for the product (`field:tail`, generic form; tex 720-723,
3977).** Let `ν` be a probability measure carried by `[0,1]` with `ν([1-s,1]) ≤ 2√s` for
`0 < s ≤ 1`, let `0 ≤ x ≤ 1` and `R ≥ 1`. Keeping the first `R` factors of the product changes
the logarithm `(1/2) ∫ log(1 - t x) dν` by an amount between `0` and `√(π/R)`. -/
theorem exAB_product_tail (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (htail : ∀ s : ℝ, 0 < s → s ≤ 1 → ν.real (Set.Icc (1 - s) 1) ≤ 2 * Real.sqrt s)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (R : ℕ) (hR : 1 ≤ R) :
    0 ≤ ∑ n ∈ Finset.range R, Real.log (1 - exAB_c (exAB_b ν) (n + 1) * x ^ (n + 1)) -
        1 / 2 * ∫ t, Real.log (1 - t * x) ∂ν ∧
      ∑ n ∈ Finset.range R, Real.log (1 - exAB_c (exAB_b ν) (n + 1) * x ^ (n + 1)) -
        1 / 2 * ∫ t, Real.log (1 - t * x) ∂ν ≤ Real.sqrt (Real.pi / R) := by
  have hS := exAB_summable_moment_pow_div_of_le ν hν x hx0 hx1
    (exAB_summable_moment_div ν hν htail)
  obtain ⟨h0, h1⟩ := exAB_product_truncation ν hν x hx0 hx1 hS R
  rw [(exAB_log_expansion_general ν hν x hx0 hx1 hS).2.tsum_eq] at h0 h1
  obtain ⟨-, -, h2, h3⟩ := exAB_moment_tail_le ν hν htail R hR x hx0 hx1
  constructor
  · linarith
  · linarith

/-- **The degenerate case (tex 3977, "at `K = 0` all `c_n = 0`").** If `M_1 = 0` (that is,
`ν = δ_0`), every product coefficient vanishes. -/
theorem exAB_c_eq_zero_of_moment (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (h1 : exAB_moment ν 1 = 0) (n : ℕ) :
    exAB_c (exAB_b ν) n = 0 :=
  exAB_c_eq_zero (exAB_b ν) (fun k hk ↦ by
    rw [exAB_b, exAB_moment_eq_zero ν hν h1 k hk, zero_div]) n

end Ising3D
