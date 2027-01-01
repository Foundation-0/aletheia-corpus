import Ising.PaperII.MagneticField.Correlations.Main

/-!
# Stage ExAQ (capstone): the pressure in a uniform magnetic field, one statement

`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` ("On the exact solution
of the three-dimensional Ising model"), sections 4.1 and 4.2 (tex 688-758).

* `exAQ_field_global`: the global pressure in a magnetic field, field:global (tex 704-732,
  inventory J53), all clauses in one statement, with the truncated pressures of (field:tail)
  written out;
* `exAQ_field_magnetization`: (field:magnetization) (tex 746-748, inventory J57);
* `exAQ_field_spontaneous`: (field:spontaneous) (tex 754-757, inventory J60);
* `exAQ_mag_kernel`: the equation of state read off the kernel,
  `m(K, h) = tanh h + sech² h · 𝒦(K, tanh h)` for `h > 0` (the derivative in `h` of
  (field:global-integral); tex 49 and (ons:mag-kernel-identity), tex 681-684).

Dictionary: `ψ₃(K, h) = pressure (fun _ ↦ K) h` (the pressure of the library: the limit of
`|Λ|⁻¹ log Z_Λ(K, h)` over free-boundary boxes, equal to the limit over the tori,
`exAH_main_J45`); `y = e^{-4K} = exAE_y K`, `d = (1 - y)/4 = exAE_d K`, `x = sech² h` is
`1 / Real.cosh h ^ 2` and `d x = exAE_d K / Real.cosh h ^ 2`; `B_n = exAE_B n`,
`A_n = exAE_A n` (its image in `ℚ[y]` is `exAE_AQ n`, defined by the triangular relation
(field:product-recursion)); `M_n(K) = exAE_M n K`; `ν_K = exAG_nu K`; `𝒦 = exAG_kernel`;
`m(K, h) = exAG_mag K h = ∂_h ψ₃(K, h)`; `m_*(K) = spontaneousMagnetization K`.
Indices `n ≥ 1` of series and products are written `n + 1`.
-/

open Filter Topology MeasureTheory Polynomial

set_option autoImplicit false

namespace Ising3D

/-- **Global pressure in a magnetic field, field:global** (tex 704-732, inventory J53), all
clauses. "For every finite `K ≥ 0` and `h ∈ ℝ`":

* **(a)** (field:global-integral)
  `ψ₃(K, h) = 3K + log(2 cosh h) - ∫_{|tanh h|}^1 𝒦(K, u) du`, the kernel being integrable on
  `(|tanh h|, 1)`;
* **(b)** (field:global-series)
  `ψ₃(K, h) = 3K + log(2 cosh h) - Σ_{n ≥ 1} (B_n(y)/n) (d(K) sech² h)^n`, a convergent series;
* **(c)** "the polynomials `A_n` of (field:product-recursion) belong to `ℤ[y]` and have degree
  at most `2n`": the rational polynomials defined by
  `n A_n = B_n - Σ_{m ∣ n, m < n} m A_m^{n/m}` are the images of the integer polynomials
  `exAE_A n`, of degree at most `2n`;
* **(d)** (field:global-product)
  `exp ψ₃(K, h) = 2 e^{3K} cosh h ∏_{n ≥ 1} [1 - A_n(y) (d x)^n]`, as the limit of the partial
  products;
* **(e)** (field:moments) `M_n(K) = 2 d^n B_n(y)` are the moments `∫ λ^n dν_K(λ)` of the
  thermodynamic measure, and `B_n = Σ_{m ∣ n} m A_m^{n/m}`, for `n ≥ 1`;
* **(f)** "the factors of the product are positive and the logarithmic sums converge
  absolutely": every factor is at least `1/2`, hence positive; `Σ_n |log(1 - A_n(y)(dx)^n)|`
  and `Σ_n |(B_n(y)/n)(dx)^n|` converge;
* **(g)** (field:tail) "if `ψ_{3,R}(K, h)` is obtained by keeping the first `R ≥ 1` terms of
  (field:global-series) or the first `R` factors of (field:global-product), then
  `0 ≤ ψ_{3,R}(K, h) - ψ₃(K, h) ≤ √(π/R)` uniformly over the physical domain": both
  inequalities, for both truncations, for every `K ≥ 0` and every real `h`;
* **(h)** (field:height) `|[y^k] B_n| < 2^{8n-1}` and `|[y^k] A_n| < 2^{8n-1}`, for `n ≥ 1` and
  every `k`.

Proved in stage ExAP (`exAP_field_global`), with (c), (e) from stage ExAE and (h) from stage
ExAF. -/
theorem exAQ_field_global :
    (∀ K : ℝ, 0 ≤ K → ∀ h : ℝ,
      IntegrableOn (exAG_kernel K) (Set.Ioo |Real.tanh h| 1) ∧
      pressure (fun _ ↦ K) h = 3 * K + Real.log (2 * Real.cosh h) -
        ∫ u in Set.Ioo |Real.tanh h| 1, exAG_kernel K u) ∧
    (∀ K : ℝ, 0 ≤ K → ∀ h : ℝ, HasSum (fun n : ℕ ↦
        aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
          (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))
        (3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h)) ∧
    ((∀ n : ℕ, 1 ≤ n → (n : ℚ[X]) * exAE_AQ n = (exAE_B n).map (Int.castRingHom ℚ) -
        ∑ m ∈ n.properDivisors, (m : ℚ[X]) * exAE_AQ m ^ (n / m)) ∧
      ∀ n : ℕ, (exAE_A n).map (Int.castRingHom ℚ) = exAE_AQ n ∧
        (exAE_A n).natDegree ≤ 2 * n) ∧
    (∀ K : ℝ, 0 ≤ K → ∀ h : ℝ, Tendsto (fun R : ℕ ↦ 2 * Real.exp (3 * K) * Real.cosh h *
        ∏ n ∈ Finset.range R,
          (1 - aeval (exAE_y K) (exAE_A (n + 1)) * (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)))
        atTop (𝓝 (Real.exp (pressure (fun _ ↦ K) h)))) ∧
    ((∀ K : ℝ, 0 ≤ K → ∀ n : ℕ, 1 ≤ n →
        ∫ t, t ^ n ∂(exAG_nu K) = exAE_M n K ∧
        exAE_M n K = 2 * exAE_d K ^ n * aeval (exAE_y K) (exAE_B n)) ∧
      ∀ n : ℕ, 1 ≤ n → exAE_B n = ∑ m ∈ n.divisors, (m : ℤ[X]) * exAE_A m ^ (n / m)) ∧
    ((∀ K : ℝ, 0 ≤ K → ∀ h : ℝ, ∀ n : ℕ, 1 ≤ n →
        1 / 2 ≤ 1 - aeval (exAE_y K) (exAE_A n) * (exAE_d K / Real.cosh h ^ 2) ^ n ∧
        0 < 1 - aeval (exAE_y K) (exAE_A n) * (exAE_d K / Real.cosh h ^ 2) ^ n) ∧
      (∀ K : ℝ, 0 ≤ K → ∀ h : ℝ, Summable fun n : ℕ ↦ |Real.log
        (1 - aeval (exAE_y K) (exAE_A (n + 1)) * (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))|) ∧
      ∀ K : ℝ, 0 ≤ K → ∀ h : ℝ, Summable fun n : ℕ ↦
        |aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
          (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)|) ∧
    (∀ R : ℕ, 1 ≤ R → ∀ K : ℝ, 0 ≤ K → ∀ h : ℝ,
      (0 ≤ (3 * K + Real.log (2 * Real.cosh h) - ∑ n ∈ Finset.range R,
            aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
              (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)) - pressure (fun _ ↦ K) h ∧
        (3 * K + Real.log (2 * Real.cosh h) - ∑ n ∈ Finset.range R,
            aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
              (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)) - pressure (fun _ ↦ K) h ≤
          Real.sqrt (Real.pi / R)) ∧
      (0 ≤ Real.log (2 * Real.exp (3 * K) * Real.cosh h * ∏ n ∈ Finset.range R,
            (1 - aeval (exAE_y K) (exAE_A (n + 1)) *
              (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))) - pressure (fun _ ↦ K) h ∧
        Real.log (2 * Real.exp (3 * K) * Real.cosh h * ∏ n ∈ Finset.range R,
            (1 - aeval (exAE_y K) (exAE_A (n + 1)) *
              (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))) - pressure (fun _ ↦ K) h ≤
          Real.sqrt (Real.pi / R))) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
      |(exAE_B n).coeff k| < 2 ^ (8 * n - 1) ∧ |(exAE_A n).coeff k| < 2 ^ (8 * n - 1)) :=
  exAP_field_global

/-- **(field:magnetization)** (tex 746-748, inventory J57). "Differentiating the physical
moment series at `h > 0`, where `x < 1`, gives the magnetization per site
`m(K, h) = ∂_h ψ₃(K, h) = tanh h (1 + Σ_{n ≥ 1} M_n(K) x^n)`", `x = sech² h`: for `K ≥ 0` and
`h > 0` the series converges, the pressure is differentiable in the field at `h` with this
derivative, and `m(K, h) = exAG_mag K h` has this value. Proved in stage ExAP
(`exAP_magnetization`). -/
theorem exAQ_field_magnetization (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    (Summable fun n : ℕ ↦ exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1)) ∧
    HasDerivAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (Real.tanh h *
      (1 + ∑' n : ℕ, exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1))) h ∧
    exAG_mag K h = Real.tanh h *
      (1 + ∑' n : ℕ, exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1)) := by
  obtain ⟨h1, h2, h3⟩ := exAP_magnetization K hK h hh
  exact ⟨h1, h3, h2⟩

/-- **(field:spontaneous)** (tex 754-757, inventory J60). "There is also a direct moment
characterization of spontaneous magnetization:
`m_*(K) = lim_{h ↓ 0} m(K, h) = lim_{n → ∞} √(π n) M_n(K)`", for every `K ≥ 0` (the case
`m_*(K) = 0` included). Here `m_*(K) = spontaneousMagnetization K` is the right derivative of
the pressure in the field at `h = 0` (third clause). Proved in stage ExAP (`exAP_spontaneous`,
by Karamata's Tauberian theorem and monotone density, stage ExAC). -/
theorem exAQ_field_spontaneous (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (exAG_mag K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) ∧
    Tendsto (fun n : ℕ ↦ Real.sqrt (Real.pi * n) * exAE_M n K) atTop
      (𝓝 (spontaneousMagnetization K)) ∧
    HasDerivWithinAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (spontaneousMagnetization K)
      (Set.Ici 0) 0 :=
  ⟨(exAP_spontaneous K hK).1, (exAP_spontaneous K hK).2, (exAP_main_J61_derivatives K hK).1⟩

/-- **The equation of state from the kernel** (tex 49: "the field dependence of the same
integral gives the equation of state"; (ons:mag-kernel-identity), tex 681-684). For `K ≥ 0`
and `h > 0`, the derivative in `h` of (field:global-integral) is
`m(K, h) = tanh h + sech² h · 𝒦(K, tanh h)`, written with `sech² h = 1 - tanh² h`. -/
theorem exAQ_mag_kernel (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    exAG_mag K h = Real.tanh h + (1 - Real.tanh h ^ 2) * exAG_kernel K (Real.tanh h) := by
  have hu0 : 0 < Real.tanh h := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hh) (Real.cosh_pos h)
  have hu1 : Real.tanh h < 1 := Real.tanh_lt_one h
  have hk := ((exAG_kernel_identity K hK).1 (Real.tanh h) hu0 hu1).2.2
  rw [Real.artanh_tanh] at hk
  have hne : (1 - Real.tanh h ^ 2) ≠ 0 := by nlinarith
  rw [hk, mul_div_cancel₀ _ hne]
  ring

end Ising3D
