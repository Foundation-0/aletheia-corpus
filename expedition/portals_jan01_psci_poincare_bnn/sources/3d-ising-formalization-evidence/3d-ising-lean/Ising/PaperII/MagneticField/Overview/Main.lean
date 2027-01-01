import Ising.PaperII.MagneticField.Overview.Intro
import Ising.PaperII.MagneticField.Overview.Objects
import Ising.PaperII.Cubic.Lattices.Main
import Ising.PaperII.Cubic.BoundaryRecursion.Main
import Ising.PaperII.Cubic.ProductFormula.Main
import Ising.PaperII.Cubic.AnalyticPressure.Main
import Ising.PaperII.Cubic.Coefficients.Main
import Ising.PaperII.Cubic.Derivatives.Main
import Ising.PaperII.Automata.Cofactors.Main
import Ising.PaperII.Automata.MarkedSupports.Main
import Ising.PaperII.Automata.GreenFunctions.Main
import Ising.PaperII.Automata.TransitionSystems.Main
import Ising.PaperII.Automata.Carries.Main
import Ising.PaperII.Automata.Energy.Main
import Ising.PaperII.Automata.Frobenius.Main
import Ising.PaperII.Automata.DigitSeries.Main

/-!
# Stage ExAQ (capstone): the major conclusions of `cubic_ising_onsager.tex`

Leaf of the formalisation of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` ("On the exact solution
of the three-dimensional Ising model", corrected text). Each of the seven new theorems of the
paper is one statement here; all statements of this file are proved, without any hypothesis
left open. Not stated anywhere (they fix coefficients of the 3D model): the displayed
`B₁, B₂, A₁, A₂`, the first field coefficients with `B_n(0)`, and the exact value of the
exposed coefficients `c_{6ℓ², ℓ³}` (only its parity).

## The three groups of new theorems (each theorem of the paper is one conjunct)

* `exAQ_zero_field_solution`: the zero-field solution, Theorems ons:height, ons:integral-theorem
  and ons:global-theorem (tex 563-573, 592-614, 619-635);
* `exAQ_field_solution`: the solution in a field, Theorem field:global with (field:magnetization)
  and (field:spontaneous) (tex 704-732, 746-748, 754-757);
* `exAQ_joint_arithmetic`: the joint arithmetic, Theorems field:local-auto, field:transform and
  field:affine-dichotomy (tex 788-794, 843-857, 872-878).

The seven theorems are also available one by one (files `ExAQZeroField.lean`, `ExAQField.lean`,
`ExAQArith.lean`); the statements in the three groups are word for word those statements.
`exAQ_objects` (file `ExAQObjects.lean`) records that the objects in which they are written
(`q_m`, `C_n`, `B_n`, `ν_K`, the pressures, the magnetizations) are those constructed in the
paper.

## Entry points, one per inventory entry

| Entry | tex | Paper | Entry point |
|---|---|---|---|
| J01 | 34 | abstract | `exAQ_main_J01` (`exAQ_abstract`) |
| J02 | 39 | the zero-field transition | `exAQ_main_J02` |
| J04 | 43 | first result | `exAQ_main_J04` |
| J05 | 43 | second result | `exAQ_main_J05` |
| J06 | 43 | same moment polynomials, uniform error | `exAQ_main_J06` |
| J07 | 43 | finite deterministic calculation | `exAQ_main_J07` |
| J10 | 49 | arithmetic of the temperature coefficients | `exAQ_main_J10` and `exAQ_main_J10_*` |
| J11 | 49 | finite transform, equation of state | `exAQ_main_J11` |
| J15 | 183-207 | bulk:thermodynamic | `exAQ_main_J15` |
| J17 | 233-259 | bulk:accelerated | `exAQ_main_J17`, `exAQ_main_J17_fhat` |
| J19 | 267-288 | bulk:analytic | `exAQ_main_J19` |
| J21 | 307-326 | bulk:shell | `exAQ_main_J21` |
| J22 | 330-346 | bulk:finite-coefficient | `exAQ_main_J22`, `exAQ_main_J22_integrality` |
| J23 | 348-356 | bulk:coefficient-bound | `exAQ_main_J23` |
| J24 | 361-393 | mod:automaticity | `exAQ_main_J24` and `exAQ_main_J24_*` |
| J25 | 395-419 | mod:prop-state-uniqueness | `exAQ_main_J25`, `exAQ_main_J25_instance` |
| J26 | 424-474 | bulk:recovery | `exAQ_main_J26`, `exAQ_main_J26_residues` |
| J27 | 477-490 | the physical high-temperature pressure | `exAQ_main_J27` and `exAQ_main_J27_*` |
| J28 | 492-510 | mod:prop-adic-reconstruction | `exAQ_main_J28` |
| J36 | 563-573 | ons:height | `exAQ_main_J36` |
| J39 | 592-614 | ons:integral-theorem | `exAQ_main_J39` |
| J41 | 619-635 | ons:global-theorem | `exAQ_main_J41` |
| J42 | 636 | the integral and the series give the bulk pressure | `exAQ_main_J42` |
| J53 | 704-732 | field:global | `exAQ_main_J53` |
| J57 | 746-748 | (field:magnetization) | `exAQ_main_J57` |
| J60 | 754-757 | (field:spontaneous) | `exAQ_main_J60` |
| J66 | 788-794 | field:local-auto | `exAQ_main_J66` |
| J77 | 843-857 | field:transform | `exAQ_main_J77` |
| J78 | 859 | the same pressure at zero field | `exAQ_main_J78` |
| J81 | 872-878 | field:affine-dichotomy | `exAQ_main_J81` |
| J85 | 1258-1272 | bulk:boundary-recursion | `exAQ_main_J85`, `exAQ_main_J85_functional` |
| J86 | 1443-1473 | bulk:boundary-independence | `exAQ_main_J86` |
| J87 | 1648-1670 | bulk:product | `exAQ_main_J87`, `exAQ_main_J87_definitions` |
| J88 | 1931-3903 | the lemmas of appendix B | `exAQ_main_J88_*` |
| J89 | 2374-2397 | bulk:derivative-enclosure | `exAQ_main_J89`, `exAQ_main_J89_enclosure` |
| J90 | 2415-2458 | mod:galois | `exAQ_main_J90`, `exAQ_main_J90_four` |
| J91 | 2462-2471 | mod:cor-digit-tower | `exAQ_main_J91` |
| J92 | 2666-2675 | mod:prop-marked-identity | `exAQ_main_J92` |
| J93 | 2728-2744 | mod:prop-euler | `exAQ_main_J93` |
| J94 | 3068-3088 | mod:thm-rational | `exAQ_main_J94` and `exAQ_main_J94_*` |
| J95 | 3231-3246 | mod:thm-affine-sums | `exAQ_main_J95` |
| J96 | 3311-3317 | mod:cor-affine-arguments | `exAQ_main_J96` |

The entries J02, J10, J15, J17, J19, J21-J28, J85-J96 are the parts of the paper taken over
from the earlier manuscript `cubic_ising_ams.tex`; they were formalised before (stages
`CubAA`-`CubAQ`), and their entry points here are names for those library statements, whose
docstrings carry the full statements. The entry J03 (the free-fermion method does not carry
over) is interpretive and is not formalised.

Nothing is evaluated at a numeral and no automaton is instantiated at a concrete `p`.
-/

open Filter Topology MeasureTheory Polynomial

set_option autoImplicit false

namespace Ising3D

/-! ### The three groups -/

/-- **The zero-field solution** (section 3.3, tex 515-686): the three theorems of the section,
each as one conjunct, word for word as in `exAQ_ons_height`, `exAQ_ons_integral_theorem`,
`exAQ_ons_global_theorem` (see their docstrings for the clause-by-clause reading).

1. **The polynomial-height statement ons:height** (tex 563-573), for every `n ≥ 1`:
   (a) `(1 - y)^n ∣ C_n` in `ℤ[y]`; (b) `C_n = (1 - y)^n B_n`, `deg B_n ≤ 2n`;
   (c) `|[y^k] B_n| < 2^{8n} ≤ 2^{9n-1}`; (d) exact recovery of `B_n` from the residues
   `b_{n,k}` modulo `2^{9n}` by balanced residues; (e) the residues are the outputs of the
   rooted recursion modulo `2^{9n}` on any finite set of sites containing the ball of radius
   `n - 1`.
2. **The integral representation ons:integral-theorem** (tex 592-614), for every `K ≥ 0`:
   (0) the arithmetic kernel as a convergent series and the regularized kernel
   (ons:regularized-kernel); (a) (ons:integral), with integrability and the improper reading at
   `x = 1`; (b) (ons:regularized); (c) the continuous extension of the kernel to `[0, 1]`;
   (d) (ons:kernel-bound) `0 ≤ 𝒦(K, u) ≤ 1/(1 + u) ≤ 1`; (e) (ons:magnetization)
   `𝒦(K, 0) = m_+(K)`.
3. **The uniform reconstruction ons:global-theorem** (tex 619-635): (a) (ons:series) and its
   equality with the integral; (b) (ons:moment-bound) `0 ≤ M_n(K) ≤ min(1, √(π/n))`;
   (c) (ons:tail) `|ψ_{3,N}(K) - ψ₃(K)| ≤ √(π/N)` for every `K ≥ 0`, `N ≥ 1`. -/
theorem exAQ_zero_field_solution :
    (∀ n : ℕ, 1 ≤ n →
      (1 - X : ℤ[X]) ^ n ∣ exAE_C n ∧
      (exAE_C n = (1 - X) ^ n * exAE_B n ∧ (exAE_B n).natDegree ≤ 2 * n) ∧
      (∀ k : ℕ, |(exAE_B n).coeff k| < 2 ^ (8 * n) ∧ (2 : ℤ) ^ (8 * n) ≤ 2 ^ (9 * n - 1)) ∧
      ((∀ k : ℕ, exAF_b n k = (((exAE_B n).coeff k : ℤ) : ZMod (2 ^ (9 * n)))) ∧
        (∀ (k : ℕ) (r : ℤ), (r : ZMod (2 ^ (9 * n))) = exAF_b n k →
          exAA_bal (2 ^ (9 * n)) r = (exAE_B n).coeff k) ∧
        exAE_B n = ∑ k ∈ Finset.range (2 * n + 1),
          C (exAA_bal (2 ^ (9 * n)) ((exAF_b n k).val : ℤ)) * X ^ k) ∧
      ∀ V : Finset Site, exAH_ball 0 (n - 1) ⊆ V →
        (∀ m : ℕ, 1 ≤ m → m ≤ n →
          exAF_schemeQ n V m = (exAE_q m).map (Int.castRingHom (ZMod (2 ^ (9 * n))))) ∧
        exAF_schemeC n V = (exAE_C n).map (Int.castRingHom (ZMod (2 ^ (9 * n)))) ∧
        (∀ k : ℕ, k ≤ 2 * n → exAF_schemeB n V k = exAF_b n k) ∧
        ∀ k : ℕ, k ≤ 2 * n →
          exAA_bal (2 ^ (9 * n)) ((exAF_schemeB n V k).val : ℤ) = (exAE_B n).coeff k) ∧
    (∀ K : ℝ, 0 ≤ K →
      ((∀ x : ℝ, 0 ≤ x → x < 1 →
          HasSum (fun n : ℕ ↦ (exAE_d K * x) ^ (n + 1) *
            ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
              (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ))
            (exAF_Aiso (exAE_y K) (exAE_d K * x))) ∧
        ∀ u : ℝ, exAG_kernel K u =
          2 * u / (1 - u ^ 2) * exAF_Aiso (exAE_y K) (exAE_d K * (1 - u ^ 2))) ∧
      (IntegrableOn (fun x ↦ exAF_Aiso (exAE_y K) (exAE_d K * x) / x) (Set.Ioo 0 1) ∧
        isoPressure K = 3 * K + Real.log 2 -
          ∫ x in Set.Ioo 0 1, exAF_Aiso (exAE_y K) (exAE_d K * x) / x ∧
        Tendsto (fun b ↦ ∫ x in (0 : ℝ)..b, exAF_Aiso (exAE_y K) (exAE_d K * x) / x)
          (𝓝[<] 1) (𝓝 (3 * K + Real.log 2 - isoPressure K))) ∧
      (IntegrableOn (exAG_kernel K) (Set.Ioo 0 1) ∧
        isoPressure K = 3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernel K u) ∧
      (∃ Kc : ℝ → ℝ, ContinuousOn Kc (Set.Icc 0 1) ∧
        Set.EqOn Kc (exAG_kernel K) (Set.Ioo 0 1) ∧
        Kc 0 = spontaneousMagnetization K ∧ Kc 1 = exAE_M 1 K) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 1,
        0 ≤ exAG_kernel K u ∧ exAG_kernel K u ≤ 1 / (1 + u) ∧ 1 / (1 + u) ≤ 1) ∧
      Tendsto (exAG_kernel K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K))) ∧
    ((∀ K : ℝ, 0 ≤ K → HasSum (fun n : ℕ ↦ exAE_d K ^ (n + 1) / (n + 1) *
         ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
           (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ))
         (3 * K + Real.log 2 - isoPressure K)) ∧
     (∀ K : ℝ, 0 ≤ K → ∫ x in Set.Ioo 0 1, exAF_Aiso (exAE_y K) (exAE_d K * x) / x =
         ∑' n : ℕ, exAE_d K ^ (n + 1) / (n + 1) *
           ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
             (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ)) ∧
     (∀ K : ℝ, 0 ≤ K → ∀ n : ℕ, 1 ≤ n →
       ∫ t, t ^ n ∂(exAG_nu K) = exAE_M n K ∧
       exAE_M n K = 2 * exAE_d K ^ n * aeval (exAE_y K) (exAE_B n) ∧
       0 ≤ exAE_M n K ∧ exAE_M n K ≤ min 1 (Real.sqrt (Real.pi / n))) ∧
     (∀ N : ℕ, 1 ≤ N → ∀ K : ℝ, 0 ≤ K →
       |(3 * K + Real.log 2 - ∑ n ∈ Finset.range N, exAE_d K ^ (n + 1) / (n + 1) *
           ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
             (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ)) -
         isoPressure K| ≤ Real.sqrt (Real.pi / N))) :=
  ⟨exAQ_ons_height, exAQ_ons_integral_theorem, exAQ_ons_global_theorem⟩

/-- **The solution in a field** (sections 4.1-4.2, tex 688-758): Theorem field:global with the
magnetization and the spontaneous magnetization, each as one conjunct, word for word as in
`exAQ_field_global`, `exAQ_field_magnetization`, `exAQ_field_spontaneous`.

1. **Global pressure in a magnetic field, field:global** (tex 704-732), for every `K ≥ 0` and
   every real `h`: (a) (field:global-integral); (b) (field:global-series); (c) the product
   polynomials `A_n` of (field:product-recursion) are integer polynomials of degree at most
   `2n`; (d) (field:global-product); (e) (field:moments), the moments and the divisor relation;
   (f) positivity of the factors, absolute convergence of the logarithmic sums; (g) (field:tail)
   `0 ≤ ψ_{3,R} - ψ₃ ≤ √(π/R)` for the truncated series and the truncated product; (h)
   (field:height) `|[y^k] B_n| < 2^{8n-1}`, `|[y^k] A_n| < 2^{8n-1}`.
2. **(field:magnetization)** (tex 746-748), for `K ≥ 0`, `h > 0`:
   `m(K, h) = ∂_h ψ₃(K, h) = tanh h (1 + Σ_{n ≥ 1} M_n(K) sech^{2n} h)`.
3. **(field:spontaneous)** (tex 754-757), for `K ≥ 0`:
   `m_*(K) = lim_{h ↓ 0} m(K, h) = lim_n √(π n) M_n(K)`, with `m_*(K)` the right derivative of
   the pressure in the field at `h = 0`. -/
theorem exAQ_field_solution :
    ((∀ K : ℝ, 0 ≤ K → ∀ h : ℝ,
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
       |(exAE_B n).coeff k| < 2 ^ (8 * n - 1) ∧ |(exAE_A n).coeff k| < 2 ^ (8 * n - 1))) ∧
    (∀ (K : ℝ), 0 ≤ K → ∀ h : ℝ, 0 < h →
      (Summable fun n : ℕ ↦ exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1)) ∧
      HasDerivAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (Real.tanh h *
        (1 + ∑' n : ℕ, exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1))) h ∧
      exAG_mag K h = Real.tanh h *
        (1 + ∑' n : ℕ, exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1))) ∧
    (∀ K : ℝ, 0 ≤ K →
      Tendsto (exAG_mag K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) ∧
      Tendsto (fun n : ℕ ↦ Real.sqrt (Real.pi * n) * exAE_M n K) atTop
        (𝓝 (spontaneousMagnetization K)) ∧
      HasDerivWithinAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (spontaneousMagnetization K)
        (Set.Ici 0) 0) :=
  ⟨exAQ_field_global, exAQ_field_magnetization, exAQ_field_spontaneous⟩

/-- **The joint arithmetic in temperature and field** (section 4.3, tex 760-880): the three
theorems of the section, each as one conjunct, word for word as in `exAQ_field_local_auto`,
`exAQ_field_transform`, `exAQ_field_affine_dichotomy`.

1. **Joint arithmetic structure, field:local-auto** (tex 788-794): (a) the arrays `h_{i,k}`,
   `a_{m,k}` of (field:ht-coefficients) are integers; (b) for every `p` both arrays modulo `2^p`
   are produced by explicit finite padding-invariant systems reading the paired binary digits,
   with state sets depending on `p` only and explicit state bounds, hence have finite joint
   binary kernels; (c) the limit (field:local-phi) is locally uniform on `|v| < 1/512`,
   `|q| < 2`; (d) `|h_{m-1,k}| < 2^{10m}`.
2. **Finite reconstruction, field:transform** (tex 843-857): for `n ≥ 1`, the notation
   `β_{n,j}`, `b*_{n,j}`; (a) (field:thermal-transform); (b), (c) (field:magnetic-transform),
   division-free, `b*_{n,j} = 4^j β_{n,j}`; (e) exact recovery of `B_n` from `b*` modulo
   `2^{12n}`; (f) the product polynomials from the exact integer recursion; then the kernel
   `C_{M,m}`; and (d) for every `p` the array `b*`, extended by zero, modulo `2^p` is produced
   by an explicit finite padding-invariant system, hence has a finite joint binary kernel.
3. **Affine-coordinate criterion, field:affine-dichotomy** (tex 872-878), for every `p ≥ 1`:
   (a) for all integers `a, c`, the array `(n, j) ↦ [X^j] B_n(a + cX) mod 2^p` is jointly
   2-automatic if and only if `c` is even (on `n ≥ 1`, and extended by the zero row at `n = 0`);
   (b) for every integer `t`, and for every 2-adic integer `t`, the sequence
   `n ↦ B_n(t) mod 2^p` is automatic, and it depends on `t` modulo `2^p` only. -/
theorem exAQ_joint_arithmetic :
    (((∀ i k : ℕ, MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 k)
         (MvPowerSeries.pderiv 0 exAI_Phi) = ((exAI_h i k : ℤ) : ℚ)) ∧
       ∀ m k : ℕ, MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k)
         (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 exAI_Phi) = ((exAI_a m k : ℤ) : ℚ)) ∧
     (∀ p : ℕ,
       ((∀ n : Fin 2 → ℕ, exAN_hArr p n = ((exAI_h (n 0) (n 1) : ℤ) : ZMod (2 ^ p))) ∧
         cubAL_Gen (exAN_hSys p) (exAN_hInit p) (exAN_hArr p) ∧ cubAL_PadInv (exAN_hSys p) ∧
         Nat.card (exAN_hState p) ≤ exAN_hBound p ∧ cubAL_IsAuto (exAN_hArr p) ∧
         (cubAL_kernel (exAN_hArr p)).ncard ≤ exAN_hBound p) ∧
       ((∀ n : Fin 2 → ℕ, exAN_aArr p n = ((exAI_a (n 0) (n 1) : ℤ) : ZMod (2 ^ p))) ∧
         cubAL_Gen (exAN_aSys p) (exAN_aInit p) (exAN_aArr p) ∧ cubAL_PadInv (exAN_aSys p) ∧
         Nat.card (exAN_aState p) ≤ exAN_aBound p ∧ cubAL_IsAuto (exAN_aArr p) ∧
         (cubAL_kernel (exAN_aArr p)).ncard ≤ exAN_aBound p)) ∧
     ((∀ z : ℂ × ℂ, z ∈ exAK_D ↔ ‖z.1‖ < 1 / 512 ∧ ‖z.2‖ < 2) ∧
       (∀ (L : ℕ) [NeZero L], 3 ≤ L →
         (∀ q : ℂ, exAK_logPa L (0, q) = 0) ∧ AnalyticOnNhd ℂ (exAK_logPa L) exAK_D ∧
         ∀ z ∈ exAK_D,
           Complex.exp (exAK_logPa L z) = MvPolynomial.aeval ![z.1, z.2] (exAI_P L)) ∧
       (∀ z ∈ exAK_D, HasSum (fun e : ℕ × ℕ ↦
         ((MvPowerSeries.coeff (Finsupp.single 0 e.1 + Finsupp.single 1 e.2)
           exAI_Phi : ℚ) : ℂ) * z.1 ^ e.1 * z.2 ^ e.2) (exAK_Phia z)) ∧
       TendstoLocallyUniformlyOn
         (fun (n : ℕ) (z : ℂ × ℂ) ↦ exAK_logPa (n + 3) z / ((n + 3 : ℕ) : ℂ) ^ 3)
         exAK_Phia atTop exAK_D) ∧
     ∀ m k : ℕ, 1 ≤ m → |exAI_h (m - 1) k| < 2 ^ (10 * m)) ∧
    ((∀ n : ℕ, 1 ≤ n →
       (exAE_B n = ∑ j ∈ Finset.range (2 * n + 1), C (exAJ_beta n j) * (1 - X) ^ j ∧
         ∀ j : ℕ, exAJ_bstar n j = ((exAE_B n).comp (1 - 4 * X)).coeff j) ∧
       (∀ j : ℕ, (exAJ_beta n j : ℚ) = (-1) ^ (n + 1) * n / (4 ^ j * (n + j)) *
         ∑ m ∈ Finset.Icc n (n + j), (Nat.choose (2 * (n + j)) (n + j - m) : ℚ) *
           ∑ k ∈ Finset.Icc n m, (Nat.choose k n : ℚ) * exAI_h (m - 1) k) ∧
       (∀ j : ℕ, exAJ_bstar n j = (-1) ^ (n + 1) *
           ∑ m ∈ Finset.Icc n (n + j), exAA_CMm (n + j) m *
             ∑ k ∈ Finset.Icc n m, (Nat.choose (k - 1) (n - 1) : ℤ) * exAI_a m k ∧
         exAJ_bstar n j = 4 ^ j * exAJ_beta n j) ∧
       (∀ r : ℕ → ℤ, (∀ j : ℕ, j ≤ 2 * n → r j ≡ exAJ_bstar n j [ZMOD 2 ^ (12 * n)]) →
         (∀ j : ℕ, j ≤ 2 * n → (4 : ℤ) ^ j ∣ r j) ∧
         ∀ k : ℕ, (exAE_B n).coeff k = exAA_bal (2 ^ (8 * n))
           (∑ j ∈ Finset.range (2 * n + 1),
             r j / 4 ^ j * ((-1) ^ k * (Nat.choose j k : ℤ)))) ∧
       ((n : ℤ[X]) * exAE_A n =
           exAE_B n - ∑ m ∈ n.properDivisors, (m : ℤ[X]) * exAE_A m ^ (n / m) ∧
         ∀ A : ℕ → ℤ[X],
           (∀ m ∈ n.divisors, (m : ℤ[X]) * A m =
             exAE_B m - ∑ d ∈ m.properDivisors, (d : ℤ[X]) * A d ^ (m / d)) →
           A n = exAE_A n)) ∧
     (∀ M m : ℕ, m ≤ M → exAA_CMm M m = (Nat.choose (2 * M - 1) (M - m) : ℤ) -
       if m < M then (Nat.choose (2 * M - 1) (M - m - 1) : ℤ) else 0) ∧
     ∀ p : ℕ,
       (∀ nj : Fin 2 → ℕ, exAN_bstarArr p nj =
         if nj 0 = 0 ∨ 2 * nj 0 < nj 1 then 0
         else ((exAJ_bstar (nj 0) (nj 1) : ℤ) : ZMod (2 ^ p))) ∧
       cubAL_Gen (exAN_bstarSys p) (exAN_bstarInit p) (exAN_bstarArr p) ∧
       cubAL_PadInv (exAN_bstarSys p) ∧ Nat.card (exAN_bstarState p) ≤ exAN_bstarBound p ∧
       cubAL_IsAuto (exAN_bstarArr p) ∧
       (cubAL_kernel (exAN_bstarArr p)).ncard ≤ exAN_bstarBound p) ∧
    (∀ p : ℕ, 1 ≤ p →
      ((∀ a c : ℤ, cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
          ((((exAE_B (nj 0 + 1)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) ↔
          Even c) ∧
        ∀ a c : ℤ, cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
          ((((exAE_B (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) ↔
          Even c) ∧
      (∀ t : ℤ,
        cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦
          ((aeval t (exAE_B (n + 1)) : ℤ) : ZMod (2 ^ p))) ∧
        cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ ((aeval t (exAE_B n) : ℤ) : ZMod (2 ^ p)))) ∧
      (∀ (t : ℤ_[2]) (t₀ : ℤ), PadicInt.toZModPow p t = (t₀ : ZMod (2 ^ p)) → ∀ n : ℕ,
        PadicInt.toZModPow p (aeval t (exAE_B n)) =
          ((aeval t₀ (exAE_B n) : ℤ) : ZMod (2 ^ p))) ∧
      ∀ t : ℤ_[2], cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦
        PadicInt.toZModPow p (aeval t (exAE_B (n + 1))))) :=
  ⟨exAQ_field_local_auto, exAQ_field_transform, exAQ_field_affine_dichotomy⟩

/-! ### Entry points: the seven new theorems and the magnetic response -/

/-- **Entry point J36: the polynomial-height statement ons:height** (tex 563-573), clauses
(a)-(e) for every `n ≥ 1`. See `exAQ_ons_height`. -/
alias exAQ_main_J36 := exAQ_ons_height

/-- **Entry point J39: the integral representation ons:integral-theorem** (tex 592-614), for
every `K ≥ 0`. See `exAQ_ons_integral_theorem`. -/
alias exAQ_main_J39 := exAQ_ons_integral_theorem

/-- **Entry point J41: the uniform arithmetic reconstruction ons:global-theorem** (tex
619-635). See `exAQ_ons_global_theorem`. -/
alias exAQ_main_J41 := exAQ_ons_global_theorem

/-- **Entry point J53: global pressure in a magnetic field, field:global** (tex 704-732),
clauses (a)-(h). See `exAQ_field_global`. -/
alias exAQ_main_J53 := exAQ_field_global

/-- **Entry point J57: (field:magnetization)** (tex 746-748), for `K ≥ 0` and `h > 0`. See
`exAQ_field_magnetization`. -/
alias exAQ_main_J57 := exAQ_field_magnetization

/-- **Entry point J60: (field:spontaneous)** (tex 754-757), for `K ≥ 0`. See
`exAQ_field_spontaneous`. -/
alias exAQ_main_J60 := exAQ_field_spontaneous

/-- **Entry point J66: joint arithmetic structure, field:local-auto** (tex 788-794), clauses
(a)-(d). See `exAQ_field_local_auto`. -/
alias exAQ_main_J66 := exAQ_field_local_auto

/-- **Entry point J77: finite reconstruction of the global polynomials, field:transform**
(tex 843-857), clauses (a)-(f). See `exAQ_field_transform`. -/
alias exAQ_main_J77 := exAQ_field_transform

/-- **Entry point J81: affine-coordinate criterion, field:affine-dichotomy** (tex 872-878),
for every `p ≥ 1`. See `exAQ_field_affine_dichotomy`. -/
alias exAQ_main_J81 := exAQ_field_affine_dichotomy

/-! ### Entry points: the abstract, the introduction, the consistency remarks -/

/-- **Entry point J01: the abstract** (tex 34). For every `K ≥ 0` and every real `h`: the
pressure is the thermodynamic limit over cubes; (field:global-integral) with the bounded kernel;
the convergent arithmetic product (field:global-product) with its truncation bound. See
`exAQ_abstract`. -/
alias exAQ_main_J01 := exAQ_abstract

/-- **Entry point J02: the zero-field transition** (tex 39): `0 < K_c ≤ 5`, no spontaneous
magnetization for `0 < K < K_c` and at `K_c`, positive spontaneous magnetization for `K > K_c`,
continuity at `K_c`. See `exAQ_intro_transition`. -/
alias exAQ_main_J02 := exAQ_intro_transition

/-- **Entry point J04: the first result** (tex 43): the zero-field pressure across the
transition by (ons:regularized), with a bounded kernel determined by finite arithmetic. See
`exAQ_intro_zero_field`. -/
alias exAQ_main_J04 := exAQ_intro_zero_field

/-- **Entry point J05: the second result** (tex 43): the pressure in an arbitrary real field
by (field:global-integral), (field:global-series), (field:global-product). See
`exAQ_intro_field`. -/
alias exAQ_main_J05 := exAQ_intro_field

/-- **Entry point J06** (tex 43): the same moment polynomials determine both solutions; the
error of the truncated pressure is bounded uniformly in temperature and field. See
`exAQ_intro_moments`. -/
alias exAQ_main_J06 := exAQ_intro_moments

/-- **Entry point J07** (tex 43): each coefficient is recovered by a finite deterministic
calculation. See `exAQ_intro_finite`. -/
alias exAQ_main_J07 := exAQ_intro_finite

/-- **Entry point J11** (tex 49): the finite transform from the joint thermal-magnetic data to
the moment polynomials, the equation of state from the field dependence of the integral, the
spontaneous magnetization from the asymptotics of the moments. See `exAQ_intro_transform`. -/
alias exAQ_main_J11 := exAQ_intro_transform

/-- **Entry point J42** (tex 636): the integral and the series give the isotropic bulk pressure
of (bulk:physical-pressure), at every `K ≥ 0`. First group of clauses of `exAQ_consistency`. -/
alias exAQ_main_J42 := exAQ_consistency

/-- **Entry point J78** (tex 859): at zero field the field series and the field product give
the same pressure as (ons:series) and, on its domain, as the arithmetic series
(bulk:reconstructed-integral). Second and third groups of clauses of `exAQ_consistency`. (The
first sentence of tex 859, on the thermal orders, is `exAJ_main_J78` and the first clause of
`exAQ_intro_transform`.) -/
alias exAQ_main_J78 := exAQ_consistency

/-! ### Entry points: the results taken over from the earlier manuscript

Line numbers are those of `cubic_ising_onsager.tex`; the library docstrings quote the line
numbers of `cubic_ising_ams.tex`. -/

/-- **Entry point J10** (tex 49): the temperature-series coefficients have finite binary
recursions at every fixed power of two. For every `p`, the sequences `n ↦ E_n mod 2^p` and
`n ↦ h_n mod 2^p` are produced by explicit finite padding-invariant state systems whose state
sets depend on `p` only, with explicit state bounds (`cubAO_main_I76`, Theorem
mod:automaticity). -/
alias exAQ_main_J10 := cubAO_main_I76

/-- **Entry point J10, second sentence** (tex 49): "their digits are algebraic functions in
characteristic two". Every solution in `F₂((z))^d` of a Frobenius system `f = M f^{[2]}` over
`F₂(z)` has algebraic coordinates, which generate a finite separable extension
(`cubAP_main_I81`, Lemma mod:lem-frobenius-algebraic). -/
alias exAQ_main_J10_frobenius := cubAP_main_I81

/-- **Entry point J10, the digit series** (tex 49): for every `p`, the binary digit series
`B_j`, `j < p`, of the energy coefficients satisfy the Frobenius system of the state system,
lie in the algebraic closure of `F₂(z)` in `F₂((z))`, and are mapped into the finite Galois
solution field by every embedding (`cubAQ_main_I82_four`, Theorem mod:galois, clause (4)). -/
alias exAQ_main_J10_galois := cubAQ_main_I82_four

/-- **Entry point J10, third sentence** (tex 49): "coefficient bounds allow the exact
characteristic-zero coefficients to be recovered"; the bound
`|h_n| ≤ (n + 1)(log 2) 24^{n+1} < 2^{6n+5}` (`cubAF_I47_coefficient_bound`). -/
alias exAQ_main_J10_bound := cubAF_I47_coefficient_bound

/-- **Entry point J10, third sentence** (tex 49): the exact recovery
`h_n = bal_{2^{π(n)}}(r_{π(n)}(n + 1))`, `π(n) = 6n + 6` (`cubAQ_main_I86`, Theorem
bulk:recovery). -/
alias exAQ_main_J10_recovery := cubAQ_main_I86

/-- **Entry point J15: existence and uniform finite-volume error, bulk:thermodynamic** (tex
183-207). The limit `φ₃(t) = lim_N N⁻³ log P^□_N(t)` exists on `[0, 1]³`, uniformly;
`0 ≤ φ₃ - f_L ≤ A(t)/L ≤ 3 log 2/L` for `L ≥ 1`; the dyadic series (bulk:dyadic-series), with
uniform convergence; the periodic polynomials have the same limit (`cubAD_I24_thermodynamic`). -/
alias exAQ_main_J15 := cubAD_I24_thermodynamic

/-- **Entry point J17: formal exactness and uniform real error, bulk:accelerated** (tex
245-259). For every `L ≥ 1`, `f̂_L - Φ₃ = O_tot(t^{2L+2})`, and
`|φ₃(t) - f̂_L(t)| ≤ 47 A(t)/(168 L)` on `[0, 1]³` (`cubAE_I30_accelerated`). -/
alias exAQ_main_J17 := cubAE_I30_accelerated

/-- **Entry point J17, the definition (bulk:fhat-definition)** (tex 233-243) of the four-size
combination `f̂_L`, formal and real (`cubAE_I29_fhat`). -/
alias exAQ_main_J17_fhat := cubAE_I29_fhat

/-- **Entry point J19: identification of the formal and real pressures, bulk:analytic** (tex
267-288). On `max_i |t_i| < 1/24` the series `Φ₃` converges absolutely and locally uniformly,
its sum is holomorphic, the normalised holomorphic logarithms converge to it locally uniformly,
it equals `φ₃` on `[0, 1/24)³`, and `|[z^k] F₃| ≤ (log 2) 24^k` (`cubAF_I36_analytic`). -/
alias exAQ_main_J19 := cubAF_I36_analytic

/-- **Entry point J21: finite shell formula, bulk:shell** (tex 307-326):
`F₃(z) ≡ Σ_{m ∈ 𝒮_n} β_n(m) log P_m(z) (mod z^{2n+2})` (`cubAG_I41_shell`). -/
alias exAQ_main_J21 := cubAG_I41_shell

/-- **Entry point J22: finite determinant formula for the energy, bulk:finite-coefficient**
(tex 330-344): `h_{2n-1} = 2(-1)^{n-1} Σ_{m ∈ 𝒮_n} β_n(m) det 𝒩_n(A_1(m), …, A_n(m))` for
`n ≥ 1`, an even integer (`cubAG_I44_finite_coefficient`). -/
alias exAQ_main_J22 := cubAG_I44_finite_coefficient

/-- **Entry point J22, the integrality remark** (tex 346): every `E_n` and every `h_n` is an
integer (`cubAB_I46_integrality`, Lemma bulk:integrality). -/
alias exAQ_main_J22_integrality := cubAB_I46_integrality

/-- **Entry point J23: explicit energy coefficient bound, bulk:coefficient-bound** (tex
348-356): `|h_n| ≤ (n + 1)(log 2) 24^{n+1} < 2^{6n+5}` for every `n ≥ 0`
(`cubAF_I47_coefficient_bound`). -/
alias exAQ_main_J23 := cubAF_I47_coefficient_bound

/-- **Entry point J24: automaticity of the isotropic energy coefficients, mod:automaticity**
(tex 363-374). For every `p`, `n ↦ E_n mod 2^p` and `n ↦ h_n mod 2^p` have effectively
constructible finite binary kernels: explicit finite padding-invariant state systems, state
sets depending on `p` only, explicit state bounds (`cubAO_main_I76`). -/
alias exAQ_main_J24 := cubAO_main_I76

/-- **Entry point J24, the state data** (tex 376-393): the transitions, the output map and the
distinguished state of the system of `E_n mod 2^p`, with (mod:eq-output-zero)
`c_p(δ_{p,0}(s)) = c_p(s)` (`cubAO_main_stateData`). -/
alias exAQ_main_J24_state_data := cubAO_main_stateData

/-- **Entry point J24, (mod:eq-output-zero) in general** (tex 386-389): in every transition
system whose states represent binary sections of a sequence, `c(δ_0(s)) = c(s)`
(`cubAP_main_I77`). -/
alias exAQ_main_J24_output_zero := cubAP_main_I77

/-- **Entry point J25: finite state recursion, mod:prop-state-uniqueness** (tex 395-419): the
unique family `e_s` with (mod:eq-state-recursion), its distinguished sequence, and the Mahler
equations (mod:eq-mahler) with uniqueness (`cubAP_main_I78`). -/
alias exAQ_main_J25 := cubAP_main_I78

/-- **Entry point J25, the instance** for the state system of `E_n mod 2^p`: its distinguished
sequence is `n ↦ E_n mod 2^p` (`cubAQ_main_stateInstance`). -/
alias exAQ_main_J25_instance := cubAQ_main_stateInstance

/-- **Entry point J26: exact arithmetic representation of the isotropic pressure,
bulk:recovery** (tex 443-474): with `π(n) = 6n + 6`, `h_n = bal_{2^{π(n)}}(r_{π(n)}(n + 1))`
for every `n ≥ 0`; (bulk:reconstructed-pressure), (bulk:reconstructed-integral); the finite
calculation on the binary digits of `n + 1` (`cubAQ_main_I86`). -/
alias exAQ_main_J26 := cubAQ_main_I86

/-- **Entry point J26, the definitions** (tex 424-441) of the residues `r_p(n)` and of the
balanced residue `bal_{2^p}` (`cubAQ_main_I85`). -/
alias exAQ_main_J26_residues := cubAQ_main_I85

/-- **Entry point J27** (tex 477): the physical high-temperature pressure is
`log 2 + 3 log cosh K + F₃(tanh K)` on the domain of bulk:analytic, with the coefficients of
`F₃` recovered from their residues. See `exAQ_ht_pressure`. -/
alias exAQ_main_J27 := exAQ_ht_pressure

/-- **Entry point J27, the pressure identity** (bulk:physical-pressure): for couplings
`K_i ≥ 0`, `p₃(K) = log 2 + Σ_i log cosh K_i + φ₃(tanh K)`, the cube limit, equal to the
pressure of the library (`cubAD_I25_physical_pressure`). -/
alias exAQ_main_J27_pressure := cubAD_I25_physical_pressure

/-- **Entry point J27, the digit functions** (tex 479-490): "the individual binary digits are
algebraic power series over `F₂(z)`"; algebraicity of the solutions of Frobenius systems
(`cubAP_main_I81`; the digit series `B_j` of (mod:eq-physical-digit) are treated in
`exAQ_main_J10_galois`, `exAQ_main_J28`). -/
alias exAQ_main_J27_frobenius := cubAP_main_I81

/-- **Entry point J28: 2-adic sum of algebraic digit functions, mod:prop-adic-reconstruction**
(tex 492-510): `H₃(z) = Σ_j 2^j B̃_j(z)` in `ℤ₂⟦z⟧`; the first `p` summands equal `H₃` modulo
`2^p`; the residue recursions and the exact reconstruction determine every `h_n`
(`cubAQ_main_I87`). -/
alias exAQ_main_J28 := cubAQ_main_I87

/-- **Entry point J85: boundary-source recursion, bulk:boundary-recursion** (tex 1258-1272)
(`cubAD_I20_boundary_recursion`). -/
alias exAQ_main_J85 := cubAD_I20_boundary_recursion

/-- **Entry point J85, the functional form** (bulk:boundary-functional) of the boundary-source
recursion in the algebra `A_B` (`cubAD_I21_boundary_functional`). -/
alias exAQ_main_J85_functional := cubAD_I21_boundary_functional

/-- **Entry point J86: independence of fixed exterior spins, bulk:boundary-independence** (tex
1443-1473): `|N⁻³ log Z^τ_{C_N}(K) - N⁻³ log Z_{C_N}(K)| ≤ (2/N) Σ_i |K_i|`, and the same
thermodynamic pressure (`cubAD_I26_boundary_independence`). -/
alias exAQ_main_J86 := cubAD_I26_boundary_independence

/-- **Entry point J87: coefficientwise and real product identities, bulk:product** (tex
1648-1670): `T_m - 1 = O_tot(t^{2^{m+1}+2})`, the formal product, the real product with
uniform convergence and the error `47 A(t)/(168 · 2^M)` (`cubAE_I32_product`). -/
alias exAQ_main_J87 := cubAE_I32_product

/-- **Entry point J87, the definitions** of the formal powers, of `B₀`, `T_m` and of `𝒢₃`
(`cubAE_I31_definitions`). -/
alias exAQ_main_J87_definitions := cubAE_I31_definitions

/-- **Entry point J88: Lemma bulk:box-coefficients** (`cubAG_I38_box_coefficients`). -/
alias exAQ_main_J88_box_coefficients := cubAG_I38_box_coefficients

/-- **Entry point J88: Lemma bulk:minimal-box** (`cubAG_I40_minimal_box`). -/
alias exAQ_main_J88_minimal_box := cubAG_I40_minimal_box

/-- **Entry point J88: Lemma bulk:newton** (`cubAG_I43_newton`). -/
alias exAQ_main_J88_newton := cubAG_I43_newton

/-- **Entry point J88: Lemma bulk:integrality** (`cubAB_I46_integrality`). -/
alias exAQ_main_J88_integrality := cubAB_I46_integrality

/-- **Entry point J88: Definition mod:def-matchings**, with the properties of the signed
matrix, the hafnian and the Pfaffian (`cubAI_main_I51`). -/
alias exAQ_main_J88_matchings := cubAI_main_I51

/-- **Entry point J88**: the crossing sign is the usual Pfaffian sign (`cubAI_main_I52`). -/
alias exAQ_main_J88_pfaffian_sign := cubAI_main_I52

/-- **Entry point J88: Lemma mod:lem-pf-det**, `det A = (Pf A)²` and invertibility
(`cubAI_main_I53`). -/
alias exAQ_main_J88_pf_det := cubAI_main_I53

/-- **Entry point J88: Lemma mod:lem-cofactor**, the constrained Pfaffian identity
(`cubAI_main_I54`). -/
alias exAQ_main_J88_cofactor := cubAI_main_I54

/-- **Entry point J88: Definition mod:def-marks** (`cubAJ_main_I55`). -/
alias exAQ_main_J88_marks := cubAJ_main_I55

/-- **Entry point J88: Lemma mod:lem-canonical**, the unique enumeration of the marked supports
whose required edges form a matching (corrected text) (`cubAJ_main_I57`). -/
alias exAQ_main_J88_canonical := cubAJ_main_I57

/-- **Entry point J88: Definition mod:def-decoration**, the cell gadget (`cubAK_main_I59`). -/
alias exAQ_main_J88_decoration := cubAK_main_I59

/-- **Entry point J88: Lemma mod:lem-bijection**, perfect matchings of the decorated torus and
even edge subsets (`cubAK_main_I60`). -/
alias exAQ_main_J88_bijection := cubAK_main_I60

/-- **Entry point J88: Lemma mod:lem-propagation**, finite propagation of the Green matrix
(`cubAK_main_I63`). -/
alias exAQ_main_J88_propagation := cubAK_main_I63

/-- **Entry point J88: Definition mod:def-kernel**, binary sections, binary kernel,
2-automatic arrays (`cubAL_main_I65`). -/
alias exAQ_main_J88_kernel := cubAL_main_I65

/-- **Entry point J88**: finite binary kernels and finite transition systems, the paragraph
after Definition mod:def-kernel (`cubAL_main_I66`). -/
alias exAQ_main_J88_kernel_systems := cubAL_main_I66

/-- **Entry point J88: Lemma mod:lem-kernel-operations** (`cubAL_main_I67`). -/
alias exAQ_main_J88_kernel_operations := cubAL_main_I67

/-- **Entry point J88: Lemma mod:lem-denominator**,
`Q(X)^{2μ_p} ≡ Q(X²)^{μ_p} (mod 2^p)` (`cubAL_main_I68`). -/
alias exAQ_main_J88_denominator := cubAL_main_I68

/-- **Entry point J88: Definition mod:def-affine-relation** (`cubAM_main_I71`). -/
alias exAQ_main_J88_affine_relation := cubAM_main_I71

/-- **Entry point J88: Lemma mod:lem-affine-automata**, finite carry recognition
(`cubAM_main_I72`). -/
alias exAQ_main_J88_affine_automata := cubAM_main_I72

/-- **Entry point J88: Lemma mod:lem-frobenius-algebraic** (`cubAP_main_I81`). -/
alias exAQ_main_J88_frobenius_algebraic := cubAP_main_I81

/-- **Entry point J89: one-sided derivative enclosures, bulk:derivative-enclosure** (tex
2374-2397; corrected text: `L ≥ 1`, and `h_L > 0`, `h_L → 0`, `L h_L → ∞` in the last
clause): convexity, the Lipschitz bound, existence of the one-sided derivatives, the
enclosures by computed secants and their convergence (`cubAH_I50_derivative_enclosure`). -/
alias exAQ_main_J89 := cubAH_I50_derivative_enclosure

/-- **Entry point J89, the pressure enclosure** (bulk:physical-enclosure):
`p_L^-(K) ≤ p₃(K) ≤ p_L^+(K)` and `0 ≤ ε_L(K) ≤ C_*/L` (`cubAH_I49_enclosure`). -/
alias exAQ_main_J89_enclosure := cubAH_I49_enclosure

/-- **Entry point J90: the Galois statement mod:galois, clauses (1)-(3)** (tex 2415-2458): the
solution space `S_M` of a Frobenius system over `F₂(z)` is a finite `F₂`-vector space, the
solution field `N_M` is finite Galois, and its Galois group acts faithfully on `S_M`
(`cubAP_main_I82`). -/
alias exAQ_main_J90 := cubAP_main_I82

/-- **Entry point J90, clause (4)** (corrected text: every `K`-embedding of the algebraic
closure of `K` in `F₂((z))`): the digit series of the state system and their images in the
solution field (`cubAQ_main_I82_four`). -/
alias exAQ_main_J90_four := cubAQ_main_I82_four

/-- **Entry point J91: the digit tower, mod:cor-digit-tower** (tex 2462-2471)
(`cubAQ_main_I83`). -/
alias exAQ_main_J91 := cubAQ_main_I83

/-- **Entry point J92: the marked identity, mod:prop-marked-identity** (tex 2666-2675):
`Haf W / Pf A = Σ_{D ⊆ 𝓜} (-2)^{|D|} J_A(D)`, restricted to `|D| < p` modulo `2^p`
(`cubAJ_main_I56`). -/
alias exAQ_main_J92 := cubAJ_main_I56

/-- **Entry point J93: logarithmic differentiation modulo `2^p`, mod:prop-euler** (tex
2728-2744; corrected text: `A = A_0 + z A_1` with integer matrices independent of `z`)
(`cubAJ_main_I58`). -/
alias exAQ_main_J93 := cubAJ_main_I58

/-- **Entry point J94: rational coefficient arrays modulo `2^p`, mod:thm-rational** (tex
3068-3088): the Cartier numerator system of `P/Q`, its degree bounds and state bound, and the
resulting finite binary kernel (`cubAL_main_I69`). -/
alias exAQ_main_J94 := cubAL_main_I69

/-- **Entry point J94, the uniform bounds** after mod:thm-rational, in generic form
(`cubAL_main_I70`). -/
alias exAQ_main_J94_uniform := cubAL_main_I70

/-- **Entry point J94, the instance** for the ordinary Green matrix: one Cartier system for all
its entries (`cubAO_main_I70`). -/
alias exAQ_main_J94_green := cubAO_main_I70

/-- **Entry point J95: bounded affine summation, mod:thm-affine-sums** (tex 3231-3246)
(`cubAM_main_I73`). -/
alias exAQ_main_J95 := cubAM_main_I73

/-- **Entry point J96: affine arguments, mod:cor-affine-arguments** (tex 3311-3317)
(`cubAM_main_I74`). -/
alias exAQ_main_J96 := cubAM_main_I74

end Ising3D
