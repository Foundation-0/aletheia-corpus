import Ising.PaperII.Moments.Measures.Log

/-!
# Stage ExAB: the regularised kernel `(2u/(1-u²)) A(1-u²)` and its integral

Generic form of the change of variable `x = 1 - u²` of tex 680-684 of
`cubic_ising_onsager.tex` (`ons:regularized`, `ons:regularized-kernel`,
`field:global-integral`), for a probability measure `ν` carried by `[0,1]` with moment kernel
`A(x) = (1/2) ∑ M_n x^n` (`exAB_kernel`).

* `exAB_regKernel`: `𝒦(u) = (2u/(1-u²)) A(1-u²)`;
* `exAB_regKernel_series`, `exAB_regKernel_resolvent`: for `0 < u < 1`,
  `𝒦(u) = ∑_{n ≥ 1} M_n u (1-u²)^{n-1} = u ∫ t/(1 - t(1-u²)) dν`;
* `exAB_regKernel_integral`: for `0 ≤ u₀ ≤ 1`,
  `∫_{u₀}^1 𝒦(u) du = (1/2) ∑_{n ≥ 1} M_n (1-u₀²)^n / n`, with integrability on `(u₀, 1)`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Ising3D

/-- The regularised kernel `𝒦(u) = (2u/(1-u²)) A(1-u²)` (`ons:regularized-kernel`, tex 603-605,
generic form). It is used for `0 < u < 1`; at `u = 1` the division by zero gives the value
`0`. -/
noncomputable def exAB_regKernel (ν : Measure ℝ) (u : ℝ) : ℝ :=
  2 * u / (1 - u ^ 2) * exAB_kernel ν (1 - u ^ 2)

/-- For `0 < u < 1`, the point `x = 1 - u²` lies in `(0,1)`. -/
theorem exAB_one_sub_sq_mem (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    0 < 1 - u ^ 2 ∧ 1 - u ^ 2 < 1 := by
  constructor <;> nlinarith

/-- **Series form of the regularised kernel.** For `0 < u < 1`,
`𝒦(u) = ∑_{n ≥ 1} M_n u (1-u²)^{n-1}`. -/
theorem exAB_regKernel_series (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    HasSum (fun n : ℕ ↦ exAB_moment ν (n + 1) * (u * (1 - u ^ 2) ^ n)) (exAB_regKernel ν u) := by
  obtain ⟨hx0, hx1⟩ := exAB_one_sub_sq_mem u hu0 hu1
  have h := ((exAB_kernel_resolvent ν hν (1 - u ^ 2) hx0.le hx1).1).mul_left
    (2 * u / (1 - u ^ 2))
  have hxne : 1 - u ^ 2 ≠ 0 := hx0.ne'
  have hfun : (fun n : ℕ ↦ exAB_moment ν (n + 1) * (u * (1 - u ^ 2) ^ n)) = fun n : ℕ ↦
      2 * u / (1 - u ^ 2) * (1 / 2 * (exAB_moment ν (n + 1) * (1 - u ^ 2) ^ (n + 1))) :=
    funext fun n ↦ by
      field_simp
      ring
  rw [hfun]
  exact h

/-- **Resolvent form of the regularised kernel (first equality of `ons:mag-kernel-identity`,
tex 682-683).** For `0 < u < 1`, `𝒦(u) = u ∫ t/(1 - t(1-u²)) dν`. -/
theorem exAB_regKernel_resolvent (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    exAB_regKernel ν u = u * ∫ t, t / (1 - t * (1 - u ^ 2)) ∂ν := by
  obtain ⟨hx0, hx1⟩ := exAB_one_sub_sq_mem u hu0 hu1
  have hpt : ∀ t : ℝ, t * (1 - u ^ 2) / (1 - t * (1 - u ^ 2)) =
      (1 - u ^ 2) * (t / (1 - t * (1 - u ^ 2))) := fun t ↦ by ring
  rw [exAB_regKernel, (exAB_kernel_resolvent ν hν (1 - u ^ 2) hx0.le hx1).2]
  simp_rw [hpt]
  rw [integral_const_mul]
  field_simp

/-- The regularised kernel is nonnegative on `[0,1]` (tex 684, "the first expression is
nonnegative"). -/
theorem exAB_regKernel_nonneg (ν : Measure ℝ) (hν : ν (Set.Icc 0 1)ᶜ = 0) (u : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ exAB_regKernel ν u := by
  have hx : 0 ≤ 1 - u ^ 2 := by nlinarith
  exact mul_nonneg (div_nonneg (by linarith) hx) (exAB_kernel_nonneg ν hν _ hx)

/-- `∫_{u₀}^1 u (1-u²)^n du = (1-u₀²)^{n+1} / (2(n+1))`. -/
theorem exAB_integral_mul_one_sub_sq_pow (u₀ : ℝ) (n : ℕ) :
    ∫ u in u₀..1, u * (1 - u ^ 2) ^ n = (1 - u₀ ^ 2) ^ (n + 1) / (2 * ((n : ℝ) + 1)) := by
  have hn : (2 * ((n : ℝ) + 1)) ≠ 0 := by positivity
  have hderiv : ∀ u ∈ Set.uIcc u₀ 1, HasDerivAt
      (fun u : ℝ ↦ -((1 - u ^ 2) ^ (n + 1) / (2 * ((n : ℝ) + 1)))) (u * (1 - u ^ 2) ^ n) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-(2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).const_sub 1
    have h3 := ((h1.pow (n + 1)).div_const (2 * ((n : ℝ) + 1))).neg
    convert h3 using 1
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u : ℝ ↦ u * (1 - u ^ 2) ^ n).intervalIntegrable _ _)]
  simp

/-- **The integral of the regularised kernel (`ons:regularized` and `field:global-integral`,
generic form; tex 598-600, 705-707).** Let `0 ≤ u₀ ≤ 1` and assume that
`∑_{n ≥ 1} M_n (1-u₀²)^n / n` converges (automatic for `u₀ > 0`; for `u₀ = 0` this is the
finiteness in `ons:log-expansion`). Then `𝒦` is integrable on `(u₀, 1)` and
`∫_{u₀}^1 𝒦(u) du = (1/2) ∑_{n ≥ 1} M_n (1-u₀²)^n / n`. -/
theorem exAB_regKernel_integral (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (u₀ : ℝ) (h0 : 0 ≤ u₀) (h1 : u₀ ≤ 1)
    (hS : Summable fun n : ℕ ↦ exAB_moment ν (n + 1) * (1 - u₀ ^ 2) ^ (n + 1) / (n + 1)) :
    IntegrableOn (exAB_regKernel ν) (Set.Ioo u₀ 1) ∧
      HasSum (fun n : ℕ ↦ 1 / 2 * (exAB_moment ν (n + 1) * (1 - u₀ ^ 2) ^ (n + 1) / (n + 1)))
        (∫ u in Set.Ioo u₀ 1, exAB_regKernel ν u) := by
  have hF_int : ∀ n : ℕ, IntegrableOn
      (fun u : ℝ ↦ exAB_moment ν (n + 1) * (u * (1 - u ^ 2) ^ n)) (Set.Ioo u₀ 1) := fun n ↦
    ((by fun_prop : Continuous fun u : ℝ ↦
      exAB_moment ν (n + 1) * (u * (1 - u ^ 2) ^ n)).integrableOn_Icc
      (a := u₀) (b := 1)).mono_set Set.Ioo_subset_Icc_self
  have hF_nn : ∀ n : ℕ, 0 ≤ᵐ[volume.restrict (Set.Ioo u₀ 1)]
      fun u : ℝ ↦ exAB_moment ν (n + 1) * (u * (1 - u ^ 2) ^ n) := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := lt_of_le_of_lt h0 hu.1
    exact mul_nonneg (exAB_moment_nonneg ν hν _)
      (mul_nonneg hu0.le (pow_nonneg (exAB_one_sub_sq_mem u hu0 hu.2).1.le _))
  have hF_val : ∀ n : ℕ,
      ∫ u in Set.Ioo u₀ 1, exAB_moment ν (n + 1) * (u * (1 - u ^ 2) ^ n) =
        1 / 2 * (exAB_moment ν (n + 1) * (1 - u₀ ^ 2) ^ (n + 1) / (n + 1)) := by
    intro n
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1,
      intervalIntegral.integral_const_mul, exAB_integral_mul_one_sub_sq_pow]
    field_simp
  obtain ⟨hI, hH⟩ := exAB_integral_tsum_nonneg (volume.restrict (Set.Ioo u₀ 1)) _ hF_int hF_nn
    (by simpa only [hF_val] using hS.mul_left (1 / 2))
  have hpt : ∀ᵐ u ∂(volume.restrict (Set.Ioo u₀ 1)),
      ∑' n : ℕ, exAB_moment ν (n + 1) * (u * (1 - u ^ 2) ^ n) = exAB_regKernel ν u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (exAB_regKernel_series ν hν u (lt_of_le_of_lt h0 hu.1) hu.2).tsum_eq
  refine ⟨hI.congr hpt, ?_⟩
  rw [← integral_congr_ae hpt]
  simpa only [hF_val] using hH

end Ising3D
