import Ising.PaperII.MagneticField.Overview.ZeroField
import Ising.PaperII.MagneticField.Overview.Field
import Ising.PaperII.MagneticField.Overview.Arith
import Ising.PaperII.Automata.DigitSeries.Main
import Ising.PaperII.Cubic.Lattices.Bridge
import Ising.Shared.Pressure.Convergence.IsoPressureSeries
import Ising.Shared.Isotropic.Coupling.KSeriesValues
import Ising.Shared.Lattice.SiteInsertion.Tiling
import Ising.Shared.Criticality.Peierls.Critical
import Ising.Shared.Criticality.PlusStates.Below
import Ising.Shared.Criticality.MeanField.Main
import Ising.Shared.Criticality.Magnetization.MagContinuity

/-!
# Stage ExAQ (capstone): the abstract, the introduction and the consistency of the
# zero-field representations

`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` ("On the exact solution
of the three-dimensional Ising model"). The statements of the abstract (tex 34) and of the
introduction (tex 37-53) that are assertions, each as one statement built from the theorems of
the paper, and the consistency remarks of tex 636 and tex 859:

* `exAQ_abstract` (inventory J01, tex 34): the pressure at every temperature and every real
  field through a bounded integral and a convergent arithmetic product;
* `exAQ_intro_transition` (J02, tex 39): the zero-field transition;
* `exAQ_intro_zero_field` (J04, tex 43): the first result;
* `exAQ_intro_field` (J05, tex 43): the second result;
* `exAQ_intro_moments` (J06, tex 43): the same moment polynomials, the uniform error;
* `exAQ_intro_finite` (J07, tex 43): each coefficient by a finite deterministic calculation;
* `exAQ_intro_transform` (J11, tex 49): the finite transform, the equation of state, the
  spontaneous magnetization;
* `exAQ_ht_pressure` (J27, tex 477): the arithmetic series of the temperature expansion gives
  the physical pressure on its domain;
* `exAQ_consistency` (J42, tex 636, and J78, tex 859): the integral, the series, the field
  series and product at zero field, the cube limit (bulk:physical-pressure) and, on its domain,
  the arithmetic series (bulk:reconstructed-integral) are the same pressure.

None of these statements claims more than the theorems give: "all temperatures" is every
finite coupling `K ≥ 0`; "determined by finite arithmetic" and "finite deterministic
calculation" are the explicit schemes of stages ExAF, ExAJ and of the zero-field stages AO, AQ
together with the proofs that they output the right integers. The interpretive sentences
(tex 41, the free-fermion method; the disclaimers of tex 43-47) are not formalised.

Dictionary: `ψ₃(K, h) = pressure (fun _ ↦ K) h`, `ψ₃(K) = isoPressure K = ψ₃(K, 0)`, with
`Z_Λ(K, h) = partitionFn Λ (fun _ ↦ K) h` the partition function of the finite region `Λ` with
free boundary; the remaining objects are as in `ExAQZeroField.lean`, `ExAQField.lean`,
`ExAQArith.lean`.
-/

open Filter Topology MeasureTheory Polynomial

set_option autoImplicit false

namespace Ising3D

/-! ### The abstract -/

/-- **The abstract** (tex 34, inventory J01): "We construct the exact ferromagnetic
simple-cubic Ising pressure at all temperatures and real fields via a bounded generalized
Onsager-type integral and convergent arithmetic product." For every finite coupling `K ≥ 0`
and every real field `h`:

* the pressure `ψ₃(K, h)` is the thermodynamic limit of `L⁻³ log Z_{[0,L)³}(K, h)` over the
  cubes with free boundary;
* (field:global-integral) `ψ₃(K, h) = 3K + log(2 cosh h) - ∫_{|tanh h|}^1 𝒦(K, u) du`, with
  the bounded kernel `0 ≤ 𝒦(K, u) ≤ 1/(1 + u) ≤ 1` on `0 < u < 1` (ons:kernel-bound);
* (field:global-product) the factors `1 - A_n(y)(d sech² h)^n`, with the integer polynomials
  `A_n`, are positive, `2 e^{3K} cosh h ∏_{n ≤ R} [1 - A_n(y)(d sech² h)^n] → exp ψ₃(K, h)` as
  `R → ∞`, and the logarithm of the product of the first `R ≥ 1` factors exceeds `ψ₃(K, h)` by
  at most `√(π/R)` (field:tail).

It is Theorem field:global (a), (d), (f), (g) with (ons:kernel-bound); see `exAQ_field_global`,
`exAQ_ons_integral_theorem`. -/
theorem exAQ_abstract (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    Tendsto (fun L : ℕ ↦ Real.log (partitionFn (box fun _ ↦ L) (fun _ ↦ K) h) / (L : ℝ) ^ 3)
      atTop (𝓝 (pressure (fun _ ↦ K) h)) ∧
    (IntegrableOn (exAG_kernel K) (Set.Ioo |Real.tanh h| 1) ∧
      pressure (fun _ ↦ K) h = 3 * K + Real.log (2 * Real.cosh h) -
        ∫ u in Set.Ioo |Real.tanh h| 1, exAG_kernel K u ∧
      ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        0 ≤ exAG_kernel K u ∧ exAG_kernel K u ≤ 1 / (1 + u) ∧ 1 / (1 + u) ≤ 1) ∧
    ((∀ n : ℕ, 1 ≤ n →
        0 < 1 - aeval (exAE_y K) (exAE_A n) * (exAE_d K / Real.cosh h ^ 2) ^ n) ∧
      Tendsto (fun R : ℕ ↦ 2 * Real.exp (3 * K) * Real.cosh h * ∏ n ∈ Finset.range R,
          (1 - aeval (exAE_y K) (exAE_A (n + 1)) * (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)))
        atTop (𝓝 (Real.exp (pressure (fun _ ↦ K) h))) ∧
      ∀ R : ℕ, 1 ≤ R →
        0 ≤ Real.log (2 * Real.exp (3 * K) * Real.cosh h * ∏ n ∈ Finset.range R,
            (1 - aeval (exAE_y K) (exAE_A (n + 1)) *
              (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))) - pressure (fun _ ↦ K) h ∧
        Real.log (2 * Real.exp (3 * K) * Real.cosh h * ∏ n ∈ Finset.range R,
            (1 - aeval (exAE_y K) (exAE_A (n + 1)) *
              (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))) - pressure (fun _ ↦ K) h ≤
          Real.sqrt (Real.pi / R)) := by
  obtain ⟨ha, -, -, hd, -, hf, hg, -⟩ := exAQ_field_global
  exact ⟨siteIns_tendsto_cube_pressure (fun _ ↦ K) h,
    ⟨(ha K hK h).1, (ha K hK h).2, (exAQ_ons_integral_theorem K hK).2.2.2.2.1⟩,
    fun n hn ↦ (hf.1 K hK h n hn).2, hd K hK h, fun R hR ↦ (hg R hR K hK h).2⟩

/-! ### The introduction -/

/-- **The zero-field transition** (tex 39, inventory J02): "On the simple cubic lattice, this
competition produces a continuous transition at zero magnetic field, separating a
high-temperature paramagnet from a low-temperature ferromagnet with spontaneous
magnetization." With `K_c = criticalCoupling` (the supremum of the couplings at which the
two-point function is summable) and `m_+ = spontaneousMagnetization`: `0 < K_c ≤ 5`;
`m_+(K) = 0` for `0 < K < K_c`; `m_+(K) > 0` for `K > K_c`; `m_+(K_c) = 0`; and
`m_+(K) → 0` as `K → K_c` (the transition is continuous). These are the library theorems
`criticalCoupling_pos`, `criticalCoupling_le`, `spontaneousMagnetization_eq_zero_of_lt`,
`spontaneousMagnetization_pos_of_criticalCoupling_lt`,
`spontaneousMagnetization_criticalCoupling`,
`tendsto_spontaneousMagnetization_criticalCoupling`. -/
theorem exAQ_intro_transition :
    (0 < criticalCoupling ∧ criticalCoupling ≤ 5) ∧
    (∀ K : ℝ, 0 < K → K < criticalCoupling → spontaneousMagnetization K = 0) ∧
    (∀ K : ℝ, criticalCoupling < K → 0 < spontaneousMagnetization K) ∧
    spontaneousMagnetization criticalCoupling = 0 ∧
    Tendsto spontaneousMagnetization (𝓝 criticalCoupling) (𝓝 0) :=
  ⟨⟨criticalCoupling_pos, criticalCoupling_le⟩,
    fun _ h0 h1 ↦ spontaneousMagnetization_eq_zero_of_lt h0 h1,
    fun _ h ↦ spontaneousMagnetization_pos_of_criticalCoupling_lt h,
    spontaneousMagnetization_criticalCoupling, tendsto_spontaneousMagnetization_criticalCoupling⟩

/-- **The first result** (tex 43, inventory J04): "the zero-field pressure across the
transition, given by the generalized Onsager-type integral (ons:regularized), with a bounded
kernel determined by finite arithmetic." For every `K ≥ 0` (both phases and the critical
coupling):

* `ψ₃(K)` is the thermodynamic limit of `L⁻³ log Z_{[0,L)³}(K, 0)`;
* (ons:regularized) `ψ₃(K) = 3K + log 2 - ∫_0^1 𝒦(K, u) du`, with `𝒦(K, ·)` integrable;
* (ons:kernel-bound) `0 ≤ 𝒦(K, u) ≤ 1/(1 + u) ≤ 1` for `0 < u < 1`;
* "determined by finite arithmetic": for `0 < u < 1`,
  `𝒦(K, u) = (2u/(1 - u²)) Σ_{n ≥ 1} (d(K)(1 - u²))^n Σ_{k=0}^{2n} y^k bal_{2^{9n}}(b_{n,k})`
  (a convergent series), and for every `n ≥ 1` the residues `b_{n,k}`, `0 ≤ k ≤ 2n`, are the
  outputs of the finite scheme of Theorem ons:height (e) on any finite set of sites containing
  the ball of radius `n - 1` about the origin.

See `exAQ_ons_integral_theorem`, `exAQ_ons_height`. -/
theorem exAQ_intro_zero_field (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun L : ℕ ↦ Real.log (partitionFn (box fun _ ↦ L) (fun _ ↦ K) 0) / (L : ℝ) ^ 3)
      atTop (𝓝 (isoPressure K)) ∧
    (IntegrableOn (exAG_kernel K) (Set.Ioo 0 1) ∧
      isoPressure K = 3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernel K u) ∧
    (∀ u ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ exAG_kernel K u ∧ exAG_kernel K u ≤ 1 / (1 + u) ∧ 1 / (1 + u) ≤ 1) ∧
    (∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ (exAE_d K * (1 - u ^ 2)) ^ (n + 1) *
          ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
            (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ))
        (exAF_Aiso (exAE_y K) (exAE_d K * (1 - u ^ 2))) ∧
      exAG_kernel K u =
        2 * u / (1 - u ^ 2) * exAF_Aiso (exAE_y K) (exAE_d K * (1 - u ^ 2))) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ V : Finset Site, exAH_ball 0 (n - 1) ⊆ V → ∀ k : ℕ, k ≤ 2 * n →
      exAF_schemeB n V k = exAF_b n k := by
  obtain ⟨⟨h0, -⟩, -, h2, -, h4, -⟩ := exAQ_ons_integral_theorem K hK
  refine ⟨siteIns_tendsto_cube_pressure (fun _ ↦ K) 0, h2, h4, fun u hu ↦ ⟨?_, rfl⟩,
    fun n hn V hV k hk ↦ (exAQ_ons_height n hn).2.2.2.2 V hV |>.2.2.1 k hk⟩
  obtain ⟨hu0, hu1⟩ := hu
  exact h0 (1 - u ^ 2) (by nlinarith) (by nlinarith)

/-- **The second result** (tex 43, inventory J05): "the pressure in an arbitrary real magnetic
field, given by (field:global-integral), (field:global-series) and the convergent product
(field:global-product)." For every `K ≥ 0` and every real `h`: the three formulas, clauses
(a), (b), (d) of Theorem field:global (`exAQ_field_global`). -/
theorem exAQ_intro_field (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    (IntegrableOn (exAG_kernel K) (Set.Ioo |Real.tanh h| 1) ∧
      pressure (fun _ ↦ K) h = 3 * K + Real.log (2 * Real.cosh h) -
        ∫ u in Set.Ioo |Real.tanh h| 1, exAG_kernel K u) ∧
    HasSum (fun n : ℕ ↦ aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
        (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))
      (3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h) ∧
    Tendsto (fun R : ℕ ↦ 2 * Real.exp (3 * K) * Real.cosh h * ∏ n ∈ Finset.range R,
        (1 - aeval (exAE_y K) (exAE_A (n + 1)) * (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)))
      atTop (𝓝 (Real.exp (pressure (fun _ ↦ K) h))) := by
  obtain ⟨ha, hb, -, hd, -⟩ := exAQ_field_global
  exact ⟨ha K hK h, hb K hK h, hd K hK h⟩

/-- **The same moment polynomials; the uniform error** (tex 43, inventory J06): "The same
moment polynomials determine both solutions, and the error of the truncated pressure is bounded
uniformly in temperature and field."

* Zero field, `K ≥ 0`: the arithmetic kernel is `A_iso(y, d x) = Σ_{n ≥ 1} (d x)^n B_n(y)` for
  `0 ≤ x < 1`, and `ψ₃(K) = 3K + log 2 - Σ_{n ≥ 1} (d^n/n) B_n(y)`;
* field, `K ≥ 0`, `h` real: `ψ₃(K, h) = 3K + log(2 cosh h) - Σ_{n ≥ 1} (B_n(y)/n)(d sech² h)^n`
  with the same `B_n`, and the product (field:global-product) with the `A_n`;
* the `A_n` are determined by the `B_n`: `B_n = Σ_{m ∣ n} m A_m^{n/m}` for `n ≥ 1`, and integer
  polynomials satisfying the triangular relation (field:product-recursion) at all divisors of
  `n` have `n`-th term `A_n`;
* (field:tail) for every `R ≥ 1`, every `K ≥ 0` and every real `h`, the truncation after `R`
  terms of the series, and after `R` factors of the product, exceeds `ψ₃(K, h)` by at most
  `√(π/R)`: a bound independent of the temperature and of the field. -/
theorem exAQ_intro_moments :
    (∀ K : ℝ, 0 ≤ K →
      (∀ x : ℝ, 0 ≤ x → x < 1 →
        HasSum (fun n : ℕ ↦ (exAE_d K * x) ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)))
          (exAF_Aiso (exAE_y K) (exAE_d K * x))) ∧
      HasSum (fun n : ℕ ↦ exAE_d K ^ (n + 1) / (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)))
        (3 * K + Real.log 2 - isoPressure K)) ∧
    (∀ K : ℝ, 0 ≤ K → ∀ h : ℝ,
      HasSum (fun n : ℕ ↦ aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
          (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))
        (3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h) ∧
      Tendsto (fun R : ℕ ↦ 2 * Real.exp (3 * K) * Real.cosh h * ∏ n ∈ Finset.range R,
          (1 - aeval (exAE_y K) (exAE_A (n + 1)) * (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)))
        atTop (𝓝 (Real.exp (pressure (fun _ ↦ K) h)))) ∧
    (∀ n : ℕ, 1 ≤ n →
      exAE_B n = ∑ m ∈ n.divisors, (m : ℤ[X]) * exAE_A m ^ (n / m) ∧
      ∀ A : ℕ → ℤ[X],
        (∀ m ∈ n.divisors, (m : ℤ[X]) * A m =
          exAE_B m - ∑ d ∈ m.properDivisors, (d : ℤ[X]) * A d ^ (m / d)) →
        A n = exAE_A n) ∧
    ∀ R : ℕ, 1 ≤ R → ∀ K : ℝ, 0 ≤ K → ∀ h : ℝ,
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
          Real.sqrt (Real.pi / R)) := by
  obtain ⟨-, hb, -, hd, he, -, hg, -⟩ := exAQ_field_global
  exact ⟨fun K hK ↦ ⟨fun x hx0 hx1 ↦ exAF_Aiso_hasSum_phys K hK x hx0 hx1,
      exAG_global_theorem_B.1 K hK⟩,
    fun K hK h ↦ ⟨hb K hK h, hd K hK h⟩,
    fun n hn ↦ ⟨he.2 n hn, (exAJ_main_J77 n hn).2.2.2.2⟩, hg⟩

/-- **Finite deterministic calculation** (tex 43, inventory J07): "The arithmetic construction
recovers each coefficient by a finite deterministic calculation." The calculations are explicit
definitions, and the statements say that they output the right integers:

* the coefficients of the moment polynomials by the rooted magnetic-fugacity recursion, as in
  ons:height (d), (e): for `n ≥ 1`, any finite `V` containing the ball of radius `n - 1` about
  the origin and `k ≤ 2n`, the balanced residue modulo `2^{9n}` of the output
  `exAF_schemeB n V k` of the residue scheme is `[y^k] B_n`;
* the same coefficients from the joint thermal-magnetic data (Theorem field:transform (e)):
  for `n ≥ 1` and ANY integer array `a ≡ a_{m,k}` modulo `2^{12n}` on `k ≤ m ≤ 3n`, the
  evaluator `exAJ_recover` applied to the magnetic transform `exAJ_magT a n` of `a` (division
  by `4^j`, integer binomial change of basis, balanced residue modulo `2^{8n}`) outputs
  `[y^k] B_n`;
* the coefficients of the product polynomials (tex 3957): for `n ≥ 1` and ANY integer
  polynomials `B'_m ≡ B_m` modulo `2^{8n + v₂(m)}`, `m ∣ n`, the balanced residues modulo
  `2^{8n}` of the coefficients of the modular evaluator `exAJ_Aeval (8n) B' n` are the
  coefficients of `A_n`;
* the coefficients of the temperature expansion (Theorem bulk:recovery): `π(n) = 6n + 6`, and
  `h_n` is the balanced residue modulo `2^{π(n)}` of the output of the finite state system of
  `E_m mod 2^{π(n)}` after reading the binary digits of `n + 1`; the system has at most
  `cubAO_EBound (π(n))` states.

The paper's disclaimer (no evaluation of the entire series by elementary functions, no compact
diagonalization) is not an assertion. See `exAF_main_J104`, `exAJ_main_J107`,
`exAJ_main_J110`, `cubAQ_main_I86`. -/
theorem exAQ_intro_finite :
    (∀ n : ℕ, 1 ≤ n → ∀ V : Finset Site, exAH_ball 0 (n - 1) ⊆ V → ∀ k : ℕ, k ≤ 2 * n →
      exAA_bal (2 ^ (9 * n)) ((exAF_schemeB n V k).val : ℤ) = (exAE_B n).coeff k) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ a : ℕ → ℕ → ℤ,
      (∀ m k : ℕ, m ≤ 3 * n → k ≤ m → a m k ≡ exAI_a m k [ZMOD 2 ^ (12 * n)]) →
      ∀ k : ℕ, exAJ_recover n (exAJ_magT a n) k = (exAE_B n).coeff k) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ B : ℕ → ℤ[X],
      (∀ m ∈ n.divisors,
        (B m).map (Int.castRingHom (ZMod (2 ^ (8 * n + padicValNat 2 m)))) =
          (exAE_B m).map (Int.castRingHom (ZMod (2 ^ (8 * n + padicValNat 2 m))))) →
      ∀ k : ℕ, (exAE_A n).coeff k =
        exAA_bal (2 ^ (8 * n)) ((exAJ_Aeval (8 * n) B n).coeff k)) ∧
    (∀ n : ℕ, cubAQ_pi n = 6 * n + 6) ∧
    ∀ n : ℕ, cubAB_h n = (cubAQ_bal (cubAQ_pi n) ((cubAO_ESys (cubAQ_pi n)).out
        (cubAP_run (cubAO_delta (cubAO_ESys (cubAQ_pi n))) (cubAP_bits (n + 1))
          (cubAO_EInit (cubAQ_pi n)))).val : ℚ) ∧
      cubAP_digitVal (cubAP_bits (n + 1)) = n + 1 ∧
      Nat.card (cubAO_EState (cubAQ_pi n)) ≤ cubAO_EBound (cubAQ_pi n) :=
  ⟨fun n hn V hV k hk ↦ (exAQ_ons_height n hn).2.2.2.2 V hV |>.2.2.2 k hk,
    fun n hn a ha k ↦ exAJ_recovery_magnetic n hn a ha k,
    fun n hn B hB k ↦ exAJ_A_recover n hn B hB k, fun _ ↦ rfl, cubAQ_main_I86.2.2.2.2.1⟩

/-- **The finite transform, the equation of state, the spontaneous magnetization** (tex 49,
inventory J11): "We derive a finite transform from the joint thermal-magnetic arithmetic data
to those polynomials, so that no continuation of the temperature Taylor series through
criticality is needed. The field dependence of the same integral gives the equation of state,
and the asymptotics of its moments encode spontaneous magnetization."

* The finite transform (Theorem field:transform; tex 859, "only thermal orders up to `3n`
  enter"): for `n ≥ 1`, the magnetic transform of ANY integer array that agrees with `a_{m,k}`
  on `k ≤ m ≤ 3n` gives `B_n = Σ_{j ≤ 2n} (T_j/4^j)(1 - y)^j` (exact divisions), and the
  thermal transform of ANY integer array that agrees with `h_{m-1,k}` on the thermal orders
  `m ≤ 3n` gives `B_n = Σ_{j ≤ 2n} (T_j/(4^j (n+j)))(1 - y)^j`;
* no continuation: with these polynomials the series (field:global-series) gives the pressure
  at EVERY `K ≥ 0` and every real `h`;
* the equation of state: for `K ≥ 0` and `h > 0` the pressure is differentiable in the field,
  `m(K, h) = ∂_h ψ₃(K, h) = tanh h + sech² h · 𝒦(K, tanh h)` (the `h`-derivative of
  (field:global-integral)) `= tanh h (1 + Σ_{n ≥ 1} M_n(K) sech^{2n} h)` (field:magnetization);
* (field:spontaneous) `lim_{h ↓ 0} m(K, h) = m_*(K) = lim_n √(π n) M_n(K)` for `K ≥ 0`.

See `exAQ_field_transform`, `exAJ_main_J78`, `exAQ_field_magnetization`, `exAQ_mag_kernel`,
`exAQ_field_spontaneous`. -/
theorem exAQ_intro_transform :
    (∀ n : ℕ, 1 ≤ n →
      (∀ a : ℕ → ℕ → ℤ, (∀ m k : ℕ, m ≤ 3 * n → k ≤ m → a m k = exAI_a m k) →
        exAE_B n = ∑ j ∈ Finset.range (2 * n + 1),
          C (exAJ_magT a n j / 4 ^ j) * (1 - X) ^ j) ∧
      ∀ h : ℕ → ℕ → ℤ, (∀ i k : ℕ, i < 3 * n → k ≤ i + 1 → h i k = exAI_h i k) →
        (exAE_B n).map (Int.castRingHom ℚ) = ∑ j ∈ Finset.range (2 * n + 1),
          C ((exAJ_thermT h n j : ℚ) / (4 ^ j * (n + j))) * (1 - X) ^ j) ∧
    (∀ K : ℝ, 0 ≤ K → ∀ h : ℝ, HasSum (fun n : ℕ ↦
        aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
          (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))
        (3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h)) ∧
    (∀ K : ℝ, 0 ≤ K → ∀ h : ℝ, 0 < h →
      HasDerivAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (exAG_mag K h) h ∧
      exAG_mag K h = Real.tanh h + (1 - Real.tanh h ^ 2) * exAG_kernel K (Real.tanh h) ∧
      (Summable fun n : ℕ ↦ exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1)) ∧
      exAG_mag K h = Real.tanh h *
        (1 + ∑' n : ℕ, exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1))) ∧
    ∀ K : ℝ, 0 ≤ K →
      Tendsto (exAG_mag K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) ∧
      Tendsto (fun n : ℕ ↦ Real.sqrt (Real.pi * n) * exAE_M n K) atTop
        (𝓝 (spontaneousMagnetization K)) := by
  refine ⟨fun n hn ↦ ⟨fun a ha ↦ ((exAJ_main_J78 n hn).2 a ha).2,
      fun h hh ↦ ((exAJ_main_J78 n hn).1 h hh).2⟩,
    exAQ_field_global.2.1, fun K hK h hh ↦ ?_,
    fun K hK ↦ ⟨(exAQ_field_spontaneous K hK).1, (exAQ_field_spontaneous K hK).2.1⟩⟩
  obtain ⟨h1, -, h3⟩ := exAQ_field_magnetization K hK h hh
  exact ⟨exAG_mag_hasDerivAt K hK h hh, exAQ_mag_kernel K hK h hh, h1, h3⟩

/-! ### The arithmetic series of the temperature expansion on its domain -/

/-- For `tanh² K < 1/100` the series `Σ_k [z^k] F₃ · tanh^k K` converges to
`ψ₃(K) - log 2 - 3 log cosh K` (`F₃ = cubAB_F3`, the formal zero-field pressure in the
variable `z = tanh K`): the series of the library (`isoPressure_eq_series`, in the variable
`tanh² K`) with the even powers reinserted (`F₃(z) = p(z²)`, `cubAB_coeff_F3`). -/
theorem exAQ_taylor_hasSum (K : ℝ) (ht : Real.tanh K ^ 2 < 1 / 100) :
    HasSum (fun k : ℕ ↦ ((PowerSeries.coeff k cubAB_F3 : ℚ) : ℝ) * Real.tanh K ^ k)
      (isoPressure K - Real.log 2 - 3 * Real.log (Real.cosh K)) := by
  have hs := (summable_coeff_isotropicSeries_mul_pow (sq_nonneg (Real.tanh K)) ht).hasSum
  have hv : ∑' n : ℕ, ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) *
      (Real.tanh K ^ 2) ^ n = isoPressure K - Real.log 2 - 3 * Real.log (Real.cosh K) := by
    rw [isoPressure_eq_series K ht]
    ring
  rw [hv] at hs
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b hab ↦ by
    have : 2 * a = 2 * b := hab
    omega
  refine (Function.Injective.hasSum_iff hinj fun k hk ↦ ?_).1 ?_
  · have h2 : ¬ 2 ∣ k := fun ⟨n, hn⟩ ↦ hk ⟨n, hn.symm⟩
    rw [cubAB_coeff_F3]
    simp only [h2, ↓reduceIte, Rat.cast_zero, zero_mul]
  · have heq : ((fun k : ℕ ↦ ((PowerSeries.coeff k cubAB_F3 : ℚ) : ℝ) * Real.tanh K ^ k) ∘
        fun n : ℕ ↦ 2 * n) = fun n : ℕ ↦ ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) *
        (Real.tanh K ^ 2) ^ n := by
      funext n
      simp only [Function.comp_apply, cubAB_coeff_F3, dvd_mul_right, ↓reduceIte,
        Nat.mul_div_cancel_left n two_pos, pow_mul]
    rw [heq]
    exact hs

/-- **The physical high-temperature pressure** (tex 477, inventory J27; the series
(bulk:reconstructed-integral) of Theorem bulk:recovery). "With `z = tanh K`, the resulting
physical high-temperature pressure is `log 2 + 3 log cosh K + F₃(z)` in the domain of [the
statement] bulk:analytic": for `0 ≤ K` with `tanh K < 1/24`,
`ψ₃(K) = log 2 + 3 log cosh K + Σ_{n ≥ 0} (z^{n+1}/(n+1)) bal_{2^{π(n)}}(r_{π(n)}(n+1))`,
`π(n) = 6n + 6`, as a convergent series; each coefficient is the integer `h_n` recovered from
its residue (`cubAQ_main_I86`). (The proof gives the same for `tanh² K < 1/100`.) -/
theorem exAQ_ht_pressure (K : ℝ) (hK : 0 ≤ K) (ht : Real.tanh K < 1 / 24) :
    HasSum (fun n : ℕ ↦ Real.tanh K ^ (n + 1) / (n + 1) *
        ((cubAQ_bal (cubAQ_pi n) (cubAQ_r (cubAQ_pi n) (n + 1)) : ℤ) : ℝ))
      (isoPressure K - Real.log 2 - 3 * Real.log (Real.cosh K)) := by
  have h0 : 0 ≤ Real.tanh K := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 hK) (Real.cosh_pos K).le
  have hsq : Real.tanh K ^ 2 < 1 / 100 := by nlinarith
  have h1 := (hasSum_nat_add_iff' 1).2 (exAQ_taylor_hasSum K hsq)
  have hc0 : PowerSeries.coeff 0 cubAB_F3 = 0 := cubAQ_main_I86.2.2.2.2.2.1
  simp only [Finset.sum_range_one, hc0, Rat.cast_zero, zero_mul, sub_zero] at h1
  have heq : (fun n : ℕ ↦ Real.tanh K ^ (n + 1) / (n + 1) *
      ((cubAQ_bal (cubAQ_pi n) (cubAQ_r (cubAQ_pi n) (n + 1)) : ℤ) : ℝ)) =
      fun n : ℕ ↦ ((PowerSeries.coeff (n + 1) cubAB_F3 : ℚ) : ℝ) * Real.tanh K ^ (n + 1) := by
    funext n
    rw [cubAQ_main_I86.2.2.2.2.2.2.1 n]
    push_cast
    ring
  rw [heq]
  exact h1

/-! ### Consistency of the representations of the zero-field pressure -/

/-- **Consistency** (tex 636, inventory J42, and tex 859, inventory J78). For every `K ≥ 0`
(both phases and the critical coupling):

* (tex 636) "The integral and series give the same isotropic bulk pressure as
  (bulk:physical-pressure)": the cube pressures `N⁻³ log Z_{C_N}(K, K, K)` converge to
  `ψ₃(K)`, and `ψ₃(K) = 3K + log 2 - ∫_0^1 𝒦(K, u) du
  = 3K + log 2 - Σ_{n ≥ 1} (d^n/n) Σ_k y^k bal_{2^{9n}}(b_{n,k})
  = log 2 + 3 log cosh K + φ₃(tanh K, tanh K, tanh K)`;
* (tex 859) "At zero field [(field:global-series) and (field:global-product)] determine the
  same pressure as (ons:series)": `ψ₃(K, 0) = ψ₃(K)`; the terms of (field:global-series) at
  `h = 0` are the terms of (ons:series), and its constant `3K + log(2 cosh 0)` is `3K + log 2`;
  the product (field:global-product) at `h = 0` converges to `exp ψ₃(K)`;
* (tex 859) "and the arithmetic Taylor series (bulk:reconstructed-integral) in its domain":
  if `tanh K < 1/24`, then
  `ψ₃(K) = log 2 + 3 log cosh K + Σ_{n ≥ 0} (tanh^{n+1} K/(n+1)) bal_{2^{π(n)}}(r_{π(n)}(n+1))`.

The remaining sentences of tex 636 and tex 859 (no analytic continuation is needed, no
free-fermion or closed-form claim, no small complexity bound) are not assertions. -/
theorem exAQ_consistency (K : ℝ) (hK : 0 ≤ K) :
    (Tendsto (fun N : ℕ ↦ Real.log (cubAD_Zcube N (fun _ ↦ K)) / (N : ℝ) ^ 3) atTop
        (𝓝 (isoPressure K)) ∧
      isoPressure K = 3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernel K u ∧
      HasSum (fun n : ℕ ↦ exAE_d K ^ (n + 1) / (n + 1) *
          ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
            (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ))
        (3 * K + Real.log 2 - isoPressure K) ∧
      isoPressure K =
        Real.log 2 + 3 * Real.log (Real.cosh K) + cubAD_phi3 (fun _ ↦ Real.tanh K)) ∧
    (pressure (fun _ ↦ K) 0 = isoPressure K ∧
      (∀ n : ℕ, aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
          (exAE_d K / Real.cosh 0 ^ 2) ^ (n + 1) =
        exAE_d K ^ (n + 1) / (n + 1) * ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
          (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ)) ∧
      3 * K + Real.log (2 * Real.cosh 0) = 3 * K + Real.log 2 ∧
      Tendsto (fun R : ℕ ↦ 2 * Real.exp (3 * K) * ∏ n ∈ Finset.range R,
          (1 - aeval (exAE_y K) (exAE_A (n + 1)) * exAE_d K ^ (n + 1)))
        atTop (𝓝 (Real.exp (isoPressure K)))) ∧
    (Real.tanh K < 1 / 24 →
      HasSum (fun n : ℕ ↦ Real.tanh K ^ (n + 1) / (n + 1) *
          ((cubAQ_bal (cubAQ_pi n) (cubAQ_r (cubAQ_pi n) (n + 1)) : ℤ) : ℝ))
        (isoPressure K - Real.log 2 - 3 * Real.log (Real.cosh K))) := by
  obtain ⟨hb1, -, hb3⟩ := exAG_bulk_pressure K hK
  have hint := (exAQ_ons_integral_theorem K hK).2.2.1.2
  refine ⟨⟨?_, hint, exAQ_ons_global_theorem.1 K hK, ?_⟩, ⟨rfl, fun n ↦ ?_, ?_, ?_⟩,
    fun ht ↦ exAQ_ht_pressure K hK ht⟩
  · rw [hint]
    exact hb1
  · rw [hint]
    exact hb3
  · rw [exAF_inner_sum (n + 1) (by omega) (exAE_y K), Real.cosh_zero]
    ring
  · rw [Real.cosh_zero, mul_one]
  · have hd := exAQ_field_global.2.2.2.1 K hK 0
    simp only [Real.cosh_zero, one_pow, div_one, mul_one] at hd
    exact hd

end Ising3D
