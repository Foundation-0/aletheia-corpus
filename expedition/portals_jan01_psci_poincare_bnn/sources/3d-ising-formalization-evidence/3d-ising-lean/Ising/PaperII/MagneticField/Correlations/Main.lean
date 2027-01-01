import Ising.PaperII.MagneticField.Correlations.Definitions
import Ising.PaperII.MagneticField.Correlations.Global
import Ising.PaperII.MagneticField.Correlations.Specials
import Ising.PaperII.MagneticField.Correlations.Magnetization
import Ising.PaperII.MagneticField.Correlations.Griffiths
import Ising.PaperII.MagneticField.Correlations.Susceptibility
import Ising.PaperII.MagneticField.Correlations.HighT
import Ising.PaperII.Moments.Tori.Definitions

/-!
# Stage ExAP: entry points (the pressure in a uniform magnetic field, the magnetic response)

Leaf of stage ExAP of the formalisation of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` ("On the exact solution
of the three-dimensional Ising model"), tex 687-758 and 3959-3991. Objects:
`ψ₃(K, h) = pressure (fun _ ↦ K) h`, `ψ₃(K) = isoPressure K`, `y = exAE_y K = e^{-4K}`,
`d = exAE_d K = (1 - y)/4`, `x = sech² h = 1 / Real.cosh h ^ 2`, the moment polynomials
`B_n = exAE_B n`, the product polynomials `A_n = exAE_A n` (over `ℚ`: `exAE_AQ n`), the moments
`M_n(K) = exAE_M n K`, the thermodynamic measure `ν_K = exAG_nu K`, the regularized kernel
`𝒦 = exAG_kernel`, the magnetization `m(K, h) = exAG_mag K h`, the spontaneous magnetization
`m_*(K) = m_+(K) = spontaneousMagnetization K`, the susceptibility
`χ(K) = 1 + Σ_{n ≥ 1} M_n(K)` (`exAP_chi K` in `ℝ`, `exAP_chiE K` in `[0, ∞]`), the truncated
pressures `exAP_psiSeries R K h`, `exAP_psiProduct R K h`, and the critical coupling
`criticalCoupling`.

One entry point per inventory entry:

* J53 (Theorem field:global, tex 704-732, all clauses (a)-(h)): `exAP_main_J53`;
* J54 (tex 734: `h = 0`, `K = 0`, `|h| → ∞`): `exAP_main_J54`;
* J56 (tex 743: majorant, field continuity and spin reversal, omitted terms, kernel integral):
  `exAP_main_J56`;
* J57 ((field:magnetization), tex 746-748): `exAP_main_J57`;
* J58 (tex 750: the zero-field susceptibility and its divergence at the critical coupling):
  `exAP_main_J58`;
* J59 (tex 750-753: the susceptibility near `K = 0`): `exAP_main_J59`;
* J60 ((field:spontaneous), tex 754-757): `exAP_main_J60`;
* J61 (tex 758: the pressure is not analytic across the coexistence line): `exAP_main_J61`;
* J112 (tex 3973-3977, the positivity argument for `c_n = d^n A_n(y)`): `exAP_main_J112`;
* J114 (tex 3987: termwise differentiation, the Tauberian proof): `exAP_main_J114`;
* J115 (tex 3987-3991: the conditional critical-isotherm law): `exAP_main_J115`.

All entry points are fully proved; the stage has no open statement. The file also records the
two bridges `exAG_mu = exAH_mu`, `exAG_nu = exAH_nu` between the definitions of the
thermodynamic measure in stages ExAG and ExAH.
-/

open Filter Topology MeasureTheory Polynomial

open scoped ENNReal

set_option autoImplicit false

namespace Ising3D

/-- **Entry point J53: Theorem field:global (global pressure in a magnetic field),
tex 704-732.** All clauses, see `exAP_field_global`: (a) (field:global-integral) with lower limit
`|tanh h|`; (b) (field:global-series); (c) `A_n ∈ ℤ[y]` of degree at most `2n`, defined by
(field:product-recursion); (d) (field:global-product); (e) (field:moments), the moments and the
divisor relation; (f) positivity of the factors and absolute convergence of the logarithmic
sums; (g) (field:tail), `0 ≤ ψ_{3,R} - ψ₃ ≤ √(π/R)` for the truncated series and the truncated
product, for every `K ≥ 0` and every real `h`; (h) (field:height), `|[y^k] B_n| < 2^{8n-1}` and
`|[y^k] A_n| < 2^{8n-1}`. -/
theorem exAP_main_J53 :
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
      (0 ≤ exAP_psiSeries R K h - pressure (fun _ ↦ K) h ∧
        exAP_psiSeries R K h - pressure (fun _ ↦ K) h ≤ Real.sqrt (Real.pi / R)) ∧
      (0 ≤ exAP_psiProduct R K h - pressure (fun _ ↦ K) h ∧
        exAP_psiProduct R K h - pressure (fun _ ↦ K) h ≤ Real.sqrt (Real.pi / R))) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
      |(exAE_B n).coeff k| < 2 ^ (8 * n - 1) ∧ |(exAE_A n).coeff k| < 2 ^ (8 * n - 1)) :=
  exAP_field_global

/-- **Entry point J54: the special cases of Theorem field:global, tex 734.** At `h = 0`
the integral reduces to (ons:regularized) and the series to (ons:series); at `K = 0` all
positive moments vanish and `ψ₃(0, h) = log(2 cosh h)`; for `|h| → ∞` the correction tends to
zero and `ψ₃(K, h) - (3K + |h|) → 0`. -/
theorem exAP_main_J54 :
    (∀ K : ℝ, 0 ≤ K →
      (IntegrableOn (exAG_kernel K) (Set.Ioo 0 1) ∧
        isoPressure K = 3 * K + Real.log 2 - ∫ u in Set.Ioo (0 : ℝ) 1, exAG_kernel K u) ∧
      HasSum (fun n : ℕ ↦ exAE_d K ^ (n + 1) / (n + 1) *
          ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
            (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ))
        (3 * K + Real.log 2 - isoPressure K)) ∧
    ((∀ n : ℕ, 1 ≤ n → exAE_M n 0 = 0) ∧
      ∀ h : ℝ, pressure (fun _ ↦ 0) h = Real.log (2 * Real.cosh h)) ∧
    (∀ K : ℝ, 0 ≤ K →
      Tendsto (fun h : ℝ ↦ 3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h)
        (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun h : ℝ ↦ pressure (fun _ ↦ K) h - (3 * K + |h|)) (cocompact ℝ) (𝓝 0)) :=
  exAP_specials

/-- **Entry point J56: the proof route of tex 743.** For `K ≥ 0`: the expansion of the
logarithm of (ons:field-pressure) at `h > 0`; the absolutely summable majorant `½ M_n(K)/n`,
valid also at `h = 0`; continuity of the pressure in the field and spin reversal; the formula at
every real field; the omitted terms `½ Σ_{n > R} M_n x^n/n ≤ √(π/R)`; and the integral of the
arithmetic kernel against `dx/x` over `(0, sech² h)`. -/
theorem exAP_main_J56 (K : ℝ) (hK : 0 ≤ K) :
    (∀ h : ℝ, 0 < h →
      pressure (fun _ ↦ K) h = 3 * K + Real.log (2 * Real.cosh h) +
        1 / 2 * ∫ t, Real.log (1 - t * (1 / Real.cosh h ^ 2)) ∂(exAG_nu K) ∧
      HasSum (fun n : ℕ ↦ aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
          (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))
        (3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h)) ∧
    ((∀ (h : ℝ) (n : ℕ), |aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
        (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)| ≤ 1 / 2 * (exAE_M (n + 1) K / (n + 1))) ∧
      Summable fun n : ℕ ↦ 1 / 2 * (exAE_M (n + 1) K / (n + 1))) ∧
    (Continuous (fun h : ℝ ↦ pressure (fun _ ↦ K) h) ∧
      ∀ h : ℝ, pressure (fun _ ↦ K) (-h) = pressure (fun _ ↦ K) h) ∧
    (∀ h : ℝ, HasSum (fun n : ℕ ↦ aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
        (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))
      (3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h)) ∧
    (∀ R : ℕ, 1 ≤ R → ∀ h : ℝ,
      exAP_psiSeries R K h - pressure (fun _ ↦ K) h = 1 / 2 * ∑' n : ℕ,
        exAE_M (n + R + 1) K * (1 / Real.cosh h ^ 2) ^ (n + R + 1) / ((n + R + 1 : ℕ) : ℝ) ∧
      1 / 2 * ∑' n : ℕ, exAE_M (n + R + 1) K * (1 / Real.cosh h ^ 2) ^ (n + R + 1) /
        ((n + R + 1 : ℕ) : ℝ) ≤ Real.sqrt (Real.pi / R)) ∧
    (∀ h : ℝ, IntegrableOn (fun x : ℝ ↦ exAF_Aiso (exAE_y K) (exAE_d K * x) / x)
        (Set.Ioo 0 (1 / Real.cosh h ^ 2)) ∧
      ∫ x in Set.Ioo (0 : ℝ) (1 / Real.cosh h ^ 2),
          exAF_Aiso (exAE_y K) (exAE_d K * x) / x =
        3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h) :=
  exAP_extension K hK

/-- **Entry point J57: (field:magnetization), tex 746-748.** For `K ≥ 0` and `h > 0`:
`m(K, h) = ∂_h ψ₃(K, h) = tanh h (1 + Σ_{n ≥ 1} M_n(K) x^n)`, `x = sech² h`, with the summability
of the series and the differentiability of the pressure. -/
theorem exAP_main_J57 (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    (Summable fun n : ℕ ↦ exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1)) ∧
    exAG_mag K h = Real.tanh h *
      (1 + ∑' n : ℕ, exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1)) ∧
    HasDerivAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (Real.tanh h *
      (1 + ∑' n : ℕ, exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1))) h :=
  exAP_magnetization K hK h hh

/-- **Entry point J58: the zero-field susceptibility, tex 750.** `m(K, h)/h → χ(K) =
1 + Σ_{n ≥ 1} M_n(K)` in `[0, ∞]` as `h ↓ 0` for every `K ≥ 0` (in the disordered phase
`m_+(K) = 0` this is the difference quotient of the magnetization); `χ(K)` dominates every
partial sum of the two-point function; `χ(K) → ∞` as `K` increases to the critical coupling
`criticalCoupling` (the supremum of the couplings with summable two-point function), and
`χ = ∞` there. -/
theorem exAP_main_J58 :
    (∀ K : ℝ, 0 ≤ K →
      Tendsto (fun h : ℝ ↦ ENNReal.ofReal (exAG_mag K h / h)) (𝓝[>] 0) (𝓝 (exAP_chiE K))) ∧
    (∀ K : ℝ, 0 ≤ K → spontaneousMagnetization K = 0 →
      Tendsto (fun h : ℝ ↦ ENNReal.ofReal ((exAG_mag K h - spontaneousMagnetization K) / h))
        (𝓝[>] 0) (𝓝 (exAP_chiE K))) ∧
    (∀ K : ℝ, 0 ≤ K → ∀ F : Finset Site,
      ENNReal.ofReal (∑ x ∈ F, twoPoint K x) ≤ exAP_chiE K) ∧
    Tendsto exAP_chiE (𝓝[<] criticalCoupling) (𝓝 ⊤) ∧
    exAP_chiE criticalCoupling = ⊤ :=
  exAP_susceptibility

/-- **Entry point J59: the susceptibility near `K = 0`, tex 750-753.** For `0 ≤ K` with
`v = tanh K < 1/512`: `Σ_{n ≥ 1} M_n(K) < ∞` and
`χ(K) = 1 + 2 Σ_{m ≥ 1} (h_{m-1,1}/m) v^m` with the joint coefficients `h_{i,k} = exAI_h i k`
of (field:ht-coefficients). -/
theorem exAP_main_J59 (K : ℝ) (hK0 : 0 ≤ K) (hK : Real.tanh K < 1 / 512) :
    (Summable fun n : ℕ ↦ exAE_M (n + 1) K) ∧
    HasSum (fun m : ℕ ↦ 2 * ((exAI_h m 1 : ℤ) : ℝ) / (m + 1) * Real.tanh K ^ (m + 1))
      (exAP_chi K - 1) :=
  exAP_chi_highT K hK0 hK

/-- **Entry point J59, in the variable `v`.** There is `v₀ > 0` such that for
`0 ≤ v < v₀` and `K = artanh v`: `χ(K) - 1 = 2 Σ_{m ≥ 1} (h_{m-1,1}/m) v^m`. -/
theorem exAP_main_J59_exists : ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ v : ℝ, 0 ≤ v → v < v₀ →
    (Summable fun n : ℕ ↦ exAE_M (n + 1) (Real.artanh v)) ∧
    HasSum (fun m : ℕ ↦ 2 * ((exAI_h m 1 : ℤ) : ℝ) / (m + 1) * v ^ (m + 1))
      (exAP_chi (Real.artanh v) - 1) :=
  exAP_chi_highT_exists

/-- **Entry point J60: (field:spontaneous), tex 754-757.** For `K ≥ 0`:
`m_*(K) = lim_{h ↓ 0} m(K, h) = lim_{n → ∞} √(π n) M_n(K)`. -/
theorem exAP_main_J60 (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (exAG_mag K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) ∧
    Tendsto (fun n : ℕ ↦ Real.sqrt (Real.pi * n) * exAE_M n K) atTop
      (𝓝 (spontaneousMagnetization K)) :=
  exAP_spontaneous K hK

/-- **Entry point J61: the pressure is not analytic across the coexistence line,
tex 758.** For `K > K_c`, `h ↦ ψ₃(K, h)` is not differentiable, hence not real-analytic, at
`h = 0`; see `exAP_main_J61_derivatives` for the one-sided derivatives `±m_+(K)`. (That the
ordered phase is compatible with the global convergence is the fact that `exAP_main_J53` holds
for every `K ≥ 0`.) -/
theorem exAP_main_J61 (K : ℝ) (hK : criticalCoupling < K) :
    ¬ DifferentiableAt ℝ (fun h : ℝ ↦ pressure (fun _ ↦ K) h) 0 :=
  exAP_not_differentiable K hK

/-- **Entry point J61, analytic form.** For `K > K_c`, `h ↦ ψ₃(K, h)` is not
real-analytic at `h = 0`. -/
theorem exAP_main_J61_analytic (K : ℝ) (hK : criticalCoupling < K) :
    ¬ AnalyticAt ℝ (fun h : ℝ ↦ pressure (fun _ ↦ K) h) 0 :=
  exAP_not_analytic K hK

/-- **Entry point J61, the cusp.** For `K ≥ 0` the pressure has right derivative
`m_+(K)` and left derivative `-m_+(K)` in the field at `h = 0`. -/
theorem exAP_main_J61_derivatives (K : ℝ) (hK : 0 ≤ K) :
    HasDerivWithinAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (spontaneousMagnetization K)
      (Set.Ici 0) 0 ∧
    HasDerivWithinAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (-spontaneousMagnetization K)
      (Set.Iic 0) 0 :=
  exAP_one_sided_derivatives K hK

/-- **Entry point J112 (instance): the positivity argument of tex 3973-3977 for
`c_n = d^n A_n(y)`.** For `K ≥ 0`: `0 ≤ c_n ≤ M_n/(2n) ≤ 1/(2n)`; the factors `1 - c_n x^n`
are at least `1/2` on `[0, 1]`; `Σ_n |log(1 - c_n x^n)| ≤ 2 Σ_n c_n < ∞`; the negative
logarithms sum to the moment series; truncation is bounded by the moment tail. (At `K = 0`
all `c_n` vanish: `exAP_main_J112_zero`.) -/
theorem exAP_main_J112 (K : ℝ) (hK : 0 ≤ K) :
    (∀ n : ℕ, 1 ≤ n → 0 ≤ exAE_d K ^ n * aeval (exAE_y K) (exAE_A n) ∧
      exAE_d K ^ n * aeval (exAE_y K) (exAE_A n) ≤ exAE_M n K / (2 * n) ∧
      exAE_M n K / (2 * n) ≤ 1 / (2 * n)) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ n : ℕ, 1 ≤ n →
      1 / 2 ≤ 1 - exAE_d K ^ n * aeval (exAE_y K) (exAE_A n) * x ^ n ∧
      |Real.log (1 - exAE_d K ^ n * aeval (exAE_y K) (exAE_A n) * x ^ n)| ≤
        2 * (exAE_d K ^ n * aeval (exAE_y K) (exAE_A n))) ∧
    (Summable fun n : ℕ ↦ exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_A (n + 1))) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (Summable fun n : ℕ ↦ |Real.log
        (1 - exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_A (n + 1)) * x ^ (n + 1))|) ∧
      ∑' n : ℕ, |Real.log
        (1 - exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_A (n + 1)) * x ^ (n + 1))| ≤
        2 * ∑' n : ℕ, exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_A (n + 1))) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (Summable fun N : ℕ ↦ exAE_M (N + 1) K * x ^ (N + 1) / (N + 1)) ∧
      HasSum (fun n : ℕ ↦ -Real.log
          (1 - exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_A (n + 1)) * x ^ (n + 1)))
        (1 / 2 * ∑' N : ℕ, exAE_M (N + 1) K * x ^ (N + 1) / (N + 1))) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ R : ℕ,
      0 ≤ ∑ n ∈ Finset.range R, Real.log
          (1 - exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_A (n + 1)) * x ^ (n + 1)) +
        1 / 2 * ∑' N : ℕ, exAE_M (N + 1) K * x ^ (N + 1) / (N + 1) ∧
      ∑ n ∈ Finset.range R, Real.log
          (1 - exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_A (n + 1)) * x ^ (n + 1)) +
        1 / 2 * ∑' N : ℕ, exAE_M (N + 1) K * x ^ (N + 1) / (N + 1) ≤
        1 / 2 * ∑' N : ℕ, exAE_M (N + R + 1) K * x ^ (N + R + 1) / ((N + R + 1 : ℕ) : ℝ)) :=
  exAP_product_instance K hK

/-- **Entry point J112, `K = 0`.** At `K = 0` all the scaled product coefficients
`c_n = d^n A_n(y)` vanish. -/
theorem exAP_main_J112_zero (n : ℕ) (hn : 1 ≤ n) :
    exAE_d 0 ^ n * aeval (exAE_y 0) (exAE_A n) = 0 :=
  exAP_c_zero n hn

/-- **Entry point J114: termwise differentiation, tex 3987.** For `K ≥ 0` and `h > 0`
the series of the derivatives of the terms of (field:global-series) converges to
`tanh h - m(K, h)` and is the derivative of the sum; see `exAP_term_hasDerivAt` for the terms
and `exAP_term_majorant` for the geometric majorant. -/
theorem exAP_main_J114_termwise (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    HasSum (fun n : ℕ ↦ -(Real.tanh h * (exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1))))
      (Real.tanh h - exAG_mag K h) ∧
    HasDerivAt (fun h : ℝ ↦ ∑' n : ℕ, aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
        (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))
      (∑' n : ℕ, -(Real.tanh h * (exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1)))) h :=
  exAP_termwise K hK h hh

/-- **Entry point J114: the Tauberian proof of (field:spontaneous), tex 3987.** For
`K ≥ 0`, with `S_K(x) = Σ_{n ≥ 0} M_n(K) x^n`: convergence for `0 ≤ x < 1`;
`√(1 - x) S_K(x) → m_*(K)` as `x ↑ 1`; the right derivative of the pressure at zero field;
`M_n` nonnegative and nonincreasing; `M_n ~ m_*/√(π n)` if `m_* > 0`; `√n M_n → 0` if
`m_* = 0`. -/
theorem exAP_main_J114 (K : ℝ) (hK : 0 ≤ K) :
    (∀ x : ℝ, 0 ≤ x → x < 1 → Summable fun n : ℕ ↦ exAE_M n K * x ^ n) ∧
    Tendsto (fun x : ℝ ↦ Real.sqrt (1 - x) * ∑' n : ℕ, exAE_M n K * x ^ n) (𝓝[<] 1)
      (𝓝 (spontaneousMagnetization K)) ∧
    HasDerivWithinAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (spontaneousMagnetization K)
      (Set.Ici 0) 0 ∧
    (∀ n : ℕ, 0 ≤ exAE_M n K) ∧ (Antitone fun n : ℕ ↦ exAE_M n K) ∧
    (0 < spontaneousMagnetization K → Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ exAE_M n K)
      (fun n : ℕ ↦ spontaneousMagnetization K / Real.sqrt (Real.pi * n))) ∧
    (spontaneousMagnetization K = 0 →
      Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * exAE_M n K) atTop (𝓝 0)) :=
  exAP_tauberian K hK

/-- **Entry point J115: the conditional critical-isotherm law, tex 3987-3991.** For
`K ≥ 0` (the paper: `K = K_c`) and `δ > 1`: if `m(K, h)/h^{1/δ} → C` as `h ↓ 0`, then
`n^{(1 + 1/δ)/2} M_n(K) → C/Γ((1 - 1/δ)/2)`. -/
theorem exAP_main_J115 (K : ℝ) (hK : 0 ≤ K) (C δ : ℝ) (hδ : 1 < δ)
    (hlim : Tendsto (fun h : ℝ ↦ exAG_mag K h / h ^ (1 / δ)) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 + 1 / δ) / 2) * exAE_M n K) atTop
      (𝓝 (C / Real.Gamma ((1 - 1 / δ) / 2))) :=
  exAP_critical_isotherm K hK C δ hδ hlim

/-- **Entry point J115 at the critical coupling.** The conditional critical-isotherm law at
`K = K_c = criticalCoupling`: for `δ > 1`, if `m(K_c, h)/h^{1/δ} → C` as `h ↓ 0`, then
`n^{(1 + 1/δ)/2} M_n(K_c) → C/Γ((1 - 1/δ)/2)`. -/
theorem exAP_main_J115_critical (C δ : ℝ) (hδ : 1 < δ)
    (hlim : Tendsto (fun h : ℝ ↦ exAG_mag criticalCoupling h / h ^ (1 / δ)) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 + 1 / δ) / 2) * exAE_M n criticalCoupling) atTop
      (𝓝 (C / Real.Gamma ((1 - 1 / δ) / 2))) :=
  exAP_critical_isotherm criticalCoupling criticalCoupling_pos.le C δ hδ hlim

/-! ### Bridges between the stages ExAG and ExAH -/

/-- The Lee–Yang measure of stage ExAG is the one of stage ExAH (same definition). -/
theorem exAP_mu_eq_exAH : exAG_mu = exAH_mu := rfl

/-- The thermodynamic measure `ν_K` of stage ExAG is the one of stage ExAH (same definition),
so the torus construction of `ν_K` proved in stage ExAH applies to `exAG_nu`. -/
theorem exAP_nu_eq_exAH : exAG_nu = exAH_nu := rfl

end Ising3D
