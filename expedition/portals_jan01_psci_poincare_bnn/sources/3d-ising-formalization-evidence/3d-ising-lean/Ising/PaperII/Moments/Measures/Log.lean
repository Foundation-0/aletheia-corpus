import Ising.PaperII.Moments.Measures.Moments

/-!
# Stage ExAB: logarithm expansions, the resolvent kernel and its termwise integration

Generic real analysis behind tex 671-680 of `cubic_ising_onsager.tex`, for a probability measure
`ν` carried by `[0,1]` with moments `M_n` (`exAB_moment`).

* `exAB_log_expansion`: for `0 ≤ x < 1`, `-∫ log(1 - t x) dν = ∑_{n ≥ 1} M_n x^n / n`.
* `exAB_log_expansion_one`: if `∑ M_n/n < ∞` then `ν` has no atom at `1`, `log(1 - t)` is
  integrable and `-∫ log(1 - t) dν = ∑_{n ≥ 1} M_n/n` (`ons:log-expansion`).
* `exAB_kernel`, `exAB_kernel_resolvent`: `A(x) = (1/2) ∑ M_n x^n = (1/2) ∫ t x/(1 - t x) dν`
  for `0 ≤ x < 1` (`ons:kernel-resolvent`).
* `exAB_kernel_integral`, `exAB_kernel_integral_improper`: termwise integration against `dx/x`,
  `∫_0^X A(x) dx/x = (1/2) ∑ M_n X^n/n`, also as an improper integral at `X = 1`.
* `exAB_log_integral_tendsto`: `∫ log(1 - t x) dν → ∫ log(1 - t) dν` as `x ↑ 1`.

The same integrals in the variable `x = 1 - u²` are in `ExABRegKernel.lean`.

Series are stated with `HasSum`; integrals over an interval ending at `1` come with their
integrability statements, because the integrands may be unbounded there.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Ising3D

/-- **Termwise integration of a series of nonnegative functions (Tonelli).** If the `F n` are
integrable and almost everywhere nonnegative and `∑_n ∫ F n` converges, then `∑_n F n` is
integrable and `∑_n ∫ F n = ∫ ∑_n F n`. -/
theorem exAB_integral_tsum_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : ℕ → α → ℝ) (hint : ∀ n, Integrable (F n) μ) (hnn : ∀ n, 0 ≤ᵐ[μ] F n)
    (hsum : Summable fun n ↦ ∫ a, F n a ∂μ) :
    Integrable (fun a ↦ ∑' n, F n a) μ ∧
      HasSum (fun n ↦ ∫ a, F n a ∂μ) (∫ a, ∑' n, F n a ∂μ) := by
  have hnorm : ∀ n, ∫ a, ‖F n a‖ ∂μ = ∫ a, F n a ∂μ := fun n ↦ by
    refine integral_congr_ae ?_
    filter_upwards [hnn n] with a ha
    exact Real.norm_of_nonneg ha
  refine ⟨?_, hasSum_integral_of_summable_integral_norm hint (by simpa only [hnorm] using hsum)⟩
  have hall : ∀ᵐ a ∂μ, ∀ n, 0 ≤ F n a := ae_all_iff.2 hnn
  have hmeas : AEMeasurable (fun a ↦ ∑' n, ENNReal.ofReal (F n a)) μ :=
    AEMeasurable.tsum fun n ↦ (hint n).aemeasurable.ennreal_ofReal
  have hfin : ∫⁻ a, ∑' n, ENNReal.ofReal (F n a) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum fun n ↦ (hint n).aemeasurable.ennreal_ofReal]
    have h1 : ∀ n, ∫⁻ a, ENNReal.ofReal (F n a) ∂μ = ENNReal.ofReal (∫ a, F n a ∂μ) := fun n ↦
      (ofReal_integral_eq_lintegral_ofReal (hint n) (hnn n)).symm
    simp_rw [h1]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg_of_ae (hnn n)) hsum]
    exact ENNReal.ofReal_ne_top
  refine (integrable_toReal_of_lintegral_ne_top hmeas hfin).congr ?_
  filter_upwards [hall] with a ha
  rw [ENNReal.tsum_toReal_eq fun n ↦ ENNReal.ofReal_ne_top]
  exact tsum_congr fun n ↦ ENNReal.toReal_ofReal (ha n)

/-- The mass of the point `1` is a lower bound for every moment: `ν({1}) ≤ M_n`. -/
theorem exAB_atom_le_moment (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (n : ℕ) : ν.real {1} ≤ exAB_moment ν n := by
  rw [← integral_indicator_one (measurableSet_singleton (1 : ℝ))]
  refine integral_mono_ae ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton 1))
    (exAB_integrable_pow ν hν n) ?_
  filter_upwards [exAB_ae_mem ν hν] with t ht
  by_cases h1 : t = 1
  · simp [h1]
  · simpa [Set.indicator_of_notMem (show t ∉ ({1} : Set ℝ) from h1)] using pow_nonneg ht.1 n

/-- **No atom at `1` (tex 661, generic form).** If `∑ M_n/n` converges then `ν({1}) = 0`. -/
theorem exAB_null_one (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (hsum : Summable fun n : ℕ ↦ exAB_moment ν (n + 1) / (n + 1)) : ν {1} = 0 := by
  by_contra hne
  have hp : 0 < ν.real {1} := by
    rcases (measureReal_nonneg (μ := ν) (s := {1})).lt_or_eq with h | h
    · exact h
    · exact absurd ((measureReal_eq_zero_iff (by finiteness)).1 h.symm) hne
  have h1 : Summable fun n : ℕ ↦ ν.real {1} * (1 / ((n + 1 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsum
    rw [mul_one_div]
    push_cast
    exact div_le_div_of_nonneg_right (exAB_atom_le_moment ν hν _) (by positivity)
  rw [summable_mul_left_iff hp.ne'] at h1
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1).1 h1)

/-- `∑ M_n x^n` converges for `0 ≤ x < 1`. -/
theorem exAB_summable_moment_pow (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable fun n : ℕ ↦ exAB_moment ν (n + 1) * x ^ (n + 1) := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (exAB_moment_nonneg ν hν _) (pow_nonneg hx0 _)) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one hx0 hx1).mul_left x)
  rw [pow_succ']
  exact mul_le_of_le_one_left (mul_nonneg hx0 (pow_nonneg hx0 n)) (exAB_moment_le_one ν hν _)

/-- `∑ M_n x^n / n` converges for `0 ≤ x < 1`. -/
theorem exAB_summable_moment_pow_div (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable fun n : ℕ ↦ exAB_moment ν (n + 1) * x ^ (n + 1) / (n + 1) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    (exAB_summable_moment_pow ν hν x hx0 hx1)
  · exact div_nonneg (mul_nonneg (exAB_moment_nonneg ν hν _) (pow_nonneg hx0 _)) (by positivity)
  · exact div_le_self (mul_nonneg (exAB_moment_nonneg ν hν _) (pow_nonneg hx0 _))
      (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

/-- If `∑ M_n / n` converges then so does `∑ M_n x^n / n` for every `0 ≤ x ≤ 1`. -/
theorem exAB_summable_moment_pow_div_of_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hsum : Summable fun n : ℕ ↦ exAB_moment ν (n + 1) / (n + 1)) :
    Summable fun n : ℕ ↦ exAB_moment ν (n + 1) * x ^ (n + 1) / (n + 1) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hsum
  · exact div_nonneg (mul_nonneg (exAB_moment_nonneg ν hν _) (pow_nonneg hx0 _)) (by positivity)
  · exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (exAB_moment_nonneg ν hν _) (pow_le_one₀ hx0 hx1)) (by positivity)

/-- `∫ (t x)^n c dν = M_n x^n c`. -/
theorem exAB_integral_mul_pow (ν : Measure ℝ) (x c : ℝ) (n : ℕ) :
    ∫ t, (t * x) ^ n * c ∂ν = exAB_moment ν n * x ^ n * c := by
  simp_rw [mul_pow, mul_assoc]
  rw [integral_mul_const, exAB_moment]

/-- **Logarithm expansion, general form.** Let `0 ≤ x ≤ 1` and assume that
`∑_{n ≥ 1} M_n x^n / n` converges (automatic for `x < 1`). Then `t ↦ log(1 - t x)` is
`ν`-integrable and `-∫ log(1 - t x) dν = ∑_{n ≥ 1} M_n x^n / n`. For `x = 1` the hypothesis
forces `ν({1}) = 0`, so the value of the integrand at `t = 1` is irrelevant. -/
theorem exAB_log_expansion_general (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hS : Summable fun n : ℕ ↦ exAB_moment ν (n + 1) * x ^ (n + 1) / (n + 1)) :
    Integrable (fun t : ℝ ↦ Real.log (1 - t * x)) ν ∧
      HasSum (fun n : ℕ ↦ exAB_moment ν (n + 1) * x ^ (n + 1) / (n + 1))
        (-∫ t, Real.log (1 - t * x) ∂ν) := by
  have hae := exAB_ae_mem ν hν
  have hlt : ∀ᵐ t ∂ν, t * x < 1 := by
    rcases hx1.lt_or_eq with hx | rfl
    · filter_upwards [hae] with t ht
      calc t * x ≤ 1 * x := mul_le_mul_of_nonneg_right ht.2 hx0
        _ < 1 := by rwa [one_mul]
    · have hnull : ν {1} = 0 := exAB_null_one ν hν (by simpa using hS)
      have hne : ∀ᵐ t ∂ν, t ≠ 1 := by
        rw [ae_iff]
        simpa using hnull
      filter_upwards [hae, hne] with t ht ht1
      rw [mul_one]
      exact lt_of_le_of_ne ht.2 ht1
  have hF_int : ∀ n : ℕ, Integrable (fun t : ℝ ↦ (t * x) ^ (n + 1) / ((n : ℝ) + 1)) ν := by
    intro n
    refine exAB_integrable_of_bound ν hν _ (by fun_prop) 1 fun t ht ↦ ?_
    have htx0 : 0 ≤ t * x := mul_nonneg ht.1 hx0
    have htx1 : t * x ≤ 1 :=
      (mul_le_mul_of_nonneg_right ht.2 hx0).trans (by rwa [one_mul])
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_self (pow_nonneg htx0 _) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).trans
      (pow_le_one₀ htx0 htx1)
  have hF_nn : ∀ n : ℕ, 0 ≤ᵐ[ν] fun t : ℝ ↦ (t * x) ^ (n + 1) / ((n : ℝ) + 1) := by
    intro n
    filter_upwards [hae] with t ht
    have htx0 : 0 ≤ t * x := mul_nonneg ht.1 hx0
    positivity
  have hF_val : ∀ n : ℕ, ∫ t, (t * x) ^ (n + 1) / ((n : ℝ) + 1) ∂ν =
      exAB_moment ν (n + 1) * x ^ (n + 1) / (n + 1) := by
    intro n
    simp_rw [div_eq_mul_inv]
    exact exAB_integral_mul_pow ν x _ _
  obtain ⟨hI, hH⟩ := exAB_integral_tsum_nonneg ν _ hF_int hF_nn (by simpa only [hF_val] using hS)
  have hpt : ∀ᵐ t ∂ν, ∑' n : ℕ, (t * x) ^ (n + 1) / ((n : ℝ) + 1) = -Real.log (1 - t * x) := by
    filter_upwards [hae, hlt] with t ht htx
    exact (Real.hasSum_pow_div_log_of_abs_lt_one
      (by rwa [abs_of_nonneg (mul_nonneg ht.1 hx0)])).tsum_eq
  refine ⟨?_, ?_⟩
  · simpa using (hI.congr hpt).neg
  · rw [← integral_neg, ← integral_congr_ae hpt]
    simpa only [hF_val] using hH

/-- **Logarithm expansion for `0 ≤ x < 1` (tex 646-650 and 671-674, generic form).**
`t ↦ log(1 - t x)` is `ν`-integrable and `-∫ log(1 - t x) dν = ∑_{n ≥ 1} M_n x^n / n`. -/
theorem exAB_log_expansion (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Integrable (fun t : ℝ ↦ Real.log (1 - t * x)) ν ∧
      HasSum (fun n : ℕ ↦ exAB_moment ν (n + 1) * x ^ (n + 1) / (n + 1))
        (-∫ t, Real.log (1 - t * x) ∂ν) :=
  exAB_log_expansion_general ν hν x hx0 hx1.le (exAB_summable_moment_pow_div ν hν x hx0 hx1)

/-- **The expansion at `x = 1` (`ons:log-expansion`, tex 672-674).** If `∑_{n ≥ 1} M_n/n`
converges, then `ν` has no atom at `1`, `t ↦ log(1 - t)` is `ν`-integrable, and
`-∫ log(1 - t) dν = ∑_{n ≥ 1} M_n/n`. -/
theorem exAB_log_expansion_one (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (hsum : Summable fun n : ℕ ↦ exAB_moment ν (n + 1) / (n + 1)) :
    ν {1} = 0 ∧ Integrable (fun t : ℝ ↦ Real.log (1 - t)) ν ∧
      HasSum (fun n : ℕ ↦ exAB_moment ν (n + 1) / (n + 1)) (-∫ t, Real.log (1 - t) ∂ν) := by
  have h := exAB_log_expansion_general ν hν 1 zero_le_one le_rfl (by simpa using hsum)
  simp only [mul_one, one_pow] at h
  exact ⟨exAB_null_one ν hν hsum, h⟩

/-- **Resolvent form of the moment series (tex 676-679).** For `0 ≤ x < 1`, the function
`t ↦ t x/(1 - t x)` is `ν`-integrable and `∑_{n ≥ 1} M_n x^n = ∫ t x/(1 - t x) dν`. -/
theorem exAB_resolvent (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Integrable (fun t : ℝ ↦ t * x / (1 - t * x)) ν ∧
      HasSum (fun n : ℕ ↦ exAB_moment ν (n + 1) * x ^ (n + 1))
        (∫ t, t * x / (1 - t * x) ∂ν) := by
  have hae := exAB_ae_mem ν hν
  have hF_int : ∀ n : ℕ, Integrable (fun t : ℝ ↦ (t * x) ^ (n + 1)) ν := by
    intro n
    refine exAB_integrable_of_bound ν hν _ (by fun_prop) 1 fun t ht ↦ ?_
    have htx0 : 0 ≤ t * x := mul_nonneg ht.1 hx0
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ htx0
      ((mul_le_mul_of_nonneg_right ht.2 hx0).trans (by rw [one_mul]; exact hx1.le))
  have hF_nn : ∀ n : ℕ, 0 ≤ᵐ[ν] fun t : ℝ ↦ (t * x) ^ (n + 1) := by
    intro n
    filter_upwards [hae] with t ht
    have htx0 : 0 ≤ t * x := mul_nonneg ht.1 hx0
    positivity
  have hF_val : ∀ n : ℕ, ∫ t, (t * x) ^ (n + 1) ∂ν = exAB_moment ν (n + 1) * x ^ (n + 1) := by
    intro n
    simpa using exAB_integral_mul_pow ν x 1 (n + 1)
  obtain ⟨hI, hH⟩ := exAB_integral_tsum_nonneg ν _ hF_int hF_nn
    (by simpa only [hF_val] using exAB_summable_moment_pow ν hν x hx0 hx1)
  have hpt : ∀ᵐ t ∂ν, ∑' n : ℕ, (t * x) ^ (n + 1) = t * x / (1 - t * x) := by
    filter_upwards [hae] with t ht
    have htx0 : 0 ≤ t * x := mul_nonneg ht.1 hx0
    have htx1 : t * x < 1 := (mul_le_mul_of_nonneg_right ht.2 hx0).trans_lt (by rwa [one_mul])
    have hg := (hasSum_geometric_of_lt_one htx0 htx1).mul_left (t * x)
    simp_rw [← pow_succ', ← div_eq_mul_inv] at hg
    exact hg.tsum_eq
  refine ⟨hI.congr hpt, ?_⟩
  rw [← integral_congr_ae hpt]
  simpa only [hF_val] using hH

/-- The moment kernel `A(x) = (1/2) ∑_{n ≥ 1} M_n x^n` (the generic form of
`𝒜_iso(y, d(K) x)`, tex 676-678). The series converges for `0 ≤ x < 1`
(`exAB_kernel_resolvent`); outside that range the value is the `tsum` convention. -/
noncomputable def exAB_kernel (ν : Measure ℝ) (x : ℝ) : ℝ :=
  1 / 2 * ∑' n : ℕ, exAB_moment ν (n + 1) * x ^ (n + 1)

/-- **The kernel and its resolvent form (`ons:kernel-resolvent`, tex 676-679).** For
`0 ≤ x < 1`: `A(x) = (1/2) ∑_{n ≥ 1} M_n x^n` as a convergent series, and
`A(x) = (1/2) ∫ t x/(1 - t x) dν`. -/
theorem exAB_kernel_resolvent (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ 1 / 2 * (exAB_moment ν (n + 1) * x ^ (n + 1))) (exAB_kernel ν x) ∧
      exAB_kernel ν x = 1 / 2 * ∫ t, t * x / (1 - t * x) ∂ν := by
  have h := (exAB_resolvent ν hν x hx0 hx1).2
  refine ⟨?_, by rw [exAB_kernel, h.tsum_eq]⟩
  rw [exAB_kernel, h.tsum_eq]
  exact h.mul_left _

/-- The kernel is nonnegative on `[0,1)`. -/
theorem exAB_kernel_nonneg (ν : Measure ℝ) (hν : ν (Set.Icc 0 1)ᶜ = 0) (x : ℝ) (hx0 : 0 ≤ x) :
    0 ≤ exAB_kernel ν x :=
  mul_nonneg (by norm_num)
    (tsum_nonneg fun _ ↦ mul_nonneg (exAB_moment_nonneg ν hν _) (pow_nonneg hx0 _))

/-- **Termwise integration against `dx/x` (tex 680).** Let `0 ≤ X` and assume that
`∑_{n ≥ 1} M_n X^n/n` converges (automatic for `X < 1`; for `X = 1` this is the finiteness in
`ons:log-expansion`; the paper has `X ≤ 1`). Then `x ↦ A(x)/x` is integrable on `(0, X)` and
`∫_0^X A(x) dx/x = (1/2) ∑_{n ≥ 1} M_n X^n / n`. -/
theorem exAB_kernel_integral (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (X : ℝ) (hX0 : 0 ≤ X)
    (hS : Summable fun n : ℕ ↦ exAB_moment ν (n + 1) * X ^ (n + 1) / (n + 1)) :
    IntegrableOn (fun x : ℝ ↦ exAB_kernel ν x / x) (Set.Ioo 0 X) ∧
      HasSum (fun n : ℕ ↦ 1 / 2 * (exAB_moment ν (n + 1) * X ^ (n + 1) / (n + 1)))
        (∫ x in Set.Ioo (0 : ℝ) X, exAB_kernel ν x / x) := by
  have hF_int : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦ 1 / 2 * (exAB_moment ν (n + 1) * x ^ n))
      (Set.Ioo 0 X) := fun n ↦
    ((by fun_prop : Continuous fun x : ℝ ↦ 1 / 2 * (exAB_moment ν (n + 1) * x ^ n)).integrableOn_Icc
      (a := 0) (b := X)).mono_set Set.Ioo_subset_Icc_self
  have hF_nn : ∀ n : ℕ, 0 ≤ᵐ[volume.restrict (Set.Ioo 0 X)]
      fun x : ℝ ↦ 1 / 2 * (exAB_moment ν (n + 1) * x ^ n) := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (by norm_num) (mul_nonneg (exAB_moment_nonneg ν hν _) (pow_nonneg hx.1.le _))
  have hF_val : ∀ n : ℕ, ∫ x in Set.Ioo (0 : ℝ) X, 1 / 2 * (exAB_moment ν (n + 1) * x ^ n) =
      1 / 2 * (exAB_moment ν (n + 1) * X ^ (n + 1) / (n + 1)) := by
    intro n
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hX0,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow]
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
      sub_zero]
    ring
  obtain ⟨hI, hH⟩ := exAB_integral_tsum_nonneg (volume.restrict (Set.Ioo 0 X)) _ hF_int hF_nn
    (by simpa only [hF_val] using hS.mul_left (1 / 2))
  have hpt : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 X)),
      ∑' n : ℕ, 1 / 2 * (exAB_moment ν (n + 1) * x ^ n) = exAB_kernel ν x / x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    rw [exAB_kernel, mul_div_assoc, ← tsum_div_const, tsum_mul_left]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ]
    field_simp
  refine ⟨hI.congr hpt, ?_⟩
  rw [← integral_congr_ae hpt]
  simpa only [hF_val] using hH

/-- **The improper integral at `x = 1` (tex 680).** If `∑_{n ≥ 1} M_n/n` converges, then
`x ↦ A(x)/x` is integrable on `(0,1)`, its integral is `(1/2) ∑_{n ≥ 1} M_n/n`, and this is also
the limit of `∫_0^b A(x) dx/x` as `b ↑ 1` ("the integral at `x = 1` is understood as an improper
integral"). -/
theorem exAB_kernel_integral_improper (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (hsum : Summable fun n : ℕ ↦ exAB_moment ν (n + 1) / (n + 1)) :
    IntegrableOn (fun x : ℝ ↦ exAB_kernel ν x / x) (Set.Ioo 0 1) ∧
      ∫ x in Set.Ioo (0 : ℝ) 1, exAB_kernel ν x / x =
        1 / 2 * ∑' n : ℕ, exAB_moment ν (n + 1) / (n + 1) ∧
      Tendsto (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, exAB_kernel ν x / x) (𝓝[<] 1)
        (𝓝 (1 / 2 * ∑' n : ℕ, exAB_moment ν (n + 1) / (n + 1))) := by
  obtain ⟨hI, hH⟩ := exAB_kernel_integral ν hν 1 zero_le_one (by simpa using hsum)
  simp only [one_pow, mul_one] at hH
  have hval : ∫ x in Set.Ioo (0 : ℝ) 1, exAB_kernel ν x / x =
      1 / 2 * ∑' n : ℕ, exAB_moment ν (n + 1) / (n + 1) := by
    rw [← hH.tsum_eq, tsum_mul_left]
  refine ⟨hI, hval, ?_⟩
  have hIcc : IntegrableOn (fun x : ℝ ↦ exAB_kernel ν x / x) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioo]
    exact hI
  have hcont := intervalIntegral.continuousOn_primitive_interval hIcc
  rw [Set.uIcc_of_le zero_le_one] at hcont
  have h1 : ContinuousWithinAt (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, exAB_kernel ν x / x)
      (Set.Icc 0 1) 1 := hcont 1 (Set.right_mem_Icc.2 zero_le_one)
  have h2 : Tendsto (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, exAB_kernel ν x / x) (𝓝[Set.Ioo 0 1] 1)
      (𝓝 (∫ x in (0 : ℝ)..1, exAB_kernel ν x / x)) :=
    h1.tendsto.mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)
  rw [nhdsWithin_Ioo_eq_nhdsLT zero_lt_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, hval] at h2
  exact h2

/-- **The limit `x ↑ 1` of the logarithmic integral (tex 671-672, generic form of the
zero-field limit).** If `∑_{n ≥ 1} M_n/n` converges, then
`∫ log(1 - t x) dν → ∫ log(1 - t) dν` as `x ↑ 1` (monotone convergence for the negative
logarithm; here by dominated convergence of the series `∑ M_n x^n/n`). -/
theorem exAB_log_integral_tendsto (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (hsum : Summable fun n : ℕ ↦ exAB_moment ν (n + 1) / (n + 1)) :
    Tendsto (fun x : ℝ ↦ ∫ t, Real.log (1 - t * x) ∂ν) (𝓝[<] 1)
      (𝓝 (∫ t, Real.log (1 - t) ∂ν)) := by
  have h1 := (exAB_log_expansion_one ν hν hsum).2.2
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  have hdom : Tendsto
      (fun x : ℝ ↦ ∑' n : ℕ, exAB_moment ν (n + 1) * x ^ (n + 1) / ((n : ℝ) + 1)) (𝓝[<] 1)
      (𝓝 (∑' n : ℕ, exAB_moment ν (n + 1) / ((n : ℝ) + 1))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n : ℕ ↦ exAB_moment ν (n + 1) / ((n : ℝ) + 1)) hsum (fun n ↦ ?_) ?_
    · have hc : Continuous fun x : ℝ ↦ exAB_moment ν (n + 1) * x ^ (n + 1) / ((n : ℝ) + 1) := by
        fun_prop
      have h := (hc.continuousAt (x := 1)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa using h
    · filter_upwards [hmem] with x hx n
      have hnn : 0 ≤ exAB_moment ν (n + 1) * x ^ (n + 1) :=
        mul_nonneg (exAB_moment_nonneg ν hν _) (pow_nonneg hx.1.le _)
      rw [Real.norm_of_nonneg (div_nonneg hnn (by positivity))]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (exAB_moment_nonneg ν hν _)
        (pow_le_one₀ hx.1.le hx.2.le)) (by positivity)
  have heq : ∀ᶠ x in 𝓝[<] (1 : ℝ),
      ∑' n : ℕ, exAB_moment ν (n + 1) * x ^ (n + 1) / ((n : ℝ) + 1) =
        -∫ t, Real.log (1 - t * x) ∂ν := by
    filter_upwards [hmem] with x hx
    exact (exAB_log_expansion ν hν x hx.1.le hx.2).2.tsum_eq
  have h2 := (hdom.congr' heq).neg
  rw [h1.tsum_eq] at h2
  simpa using h2

end Ising3D
