import Ising.PaperII.Moments.Thermodynamics.Definitions
import Ising.PaperII.Moments.Thermodynamics.Measure
import Ising.PaperII.Moments.Thermodynamics.Magnetization
import Ising.PaperII.Moments.Thermodynamics.Field
import Ising.PaperII.Moments.Thermodynamics.Tail
import Ising.PaperII.Moments.Thermodynamics.Kernel
import Ising.PaperII.Moments.Thermodynamics.Integral
import Ising.PaperII.Moments.Thermodynamics.Recovery

/-!
# Stage ExAG: entry points (the thermodynamic measure and the zero-field theorems)

Leaf of stage ExAG of the formalisation of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` (tex 592-685). Objects:
`ψ₃(K) = isoPressure K`, `ψ₃(K, h) = pressure (fun _ ↦ K) h`, `y = exAE_y K = e^{-4K}`,
`d(K) = exAE_d K`, `M_n(K) = exAE_M n K`, the thermodynamic measure `ν_K = exAG_nu K`, the
magnetization `m(K, h) = exAG_mag K h`, `m_+(K) = spontaneousMagnetization K`, the arithmetic
kernel `A_iso = exAF_Aiso` and the regularized kernel `𝒦 = exAG_kernel`.

One entry point per inventory entry:

* J39 (Theorem ons:integral-theorem, tex 592-614): `exAG_main_J39`; `B_n` form
  `exAG_main_J39_B`;
* J41 (Theorem ons:global-theorem, tex 619-635): `exAG_main_J41`; `B_n` form `exAG_main_J41_B`;
* J42 (tex 636, the integral and the series give the bulk pressure): `exAG_main_J42`; `B_n` form
  `exAG_main_J42_B`;
* J43 (tex 639-644, the thermodynamic measure, bulk part): `exAG_main_J43`; residue form of
  (ons:moment): `exAG_main_J43_residue`;
* J44 (tex 646-650, (ons:field-pressure)): `exAG_main_J44`;
* J46 (tex 652-655, (ons:field-mag), convexity, Lipschitz bound, `m ≤ 1`, `m → m_+`):
  `exAG_main_J46`;
* J47 (tex 657-660, (ons:measure-tail)): `exAG_main_J47`;
* J48 (tex 661-668, integration of the tail, (ons:moment-bound)): `exAG_main_J48`;
* J49 (tex 671-675, the zero-field limit, (ons:log-expansion), the remainder): `exAG_main_J49`;
* J50 (tex 675-680, (ons:kernel-resolvent) and termwise integration): `exAG_main_J50`; `B_n`
  form `exAG_main_J50_B`;
* J51 (tex 681-685, (ons:mag-kernel-identity) and the endpoints): `exAG_main_J51`; `B_n` form
  `exAG_main_J51_B`.

The entry points J39, J41, J42, J43 (residue form), J50, J51 involve the balanced residues of
the paper; they use the recovery identity of stage ExAF (`exAG_recovery` in
`ExAGRecovery.lean`, proved there by `exAF_bal_val`). All entry points are fully proved.
-/

open Filter Topology MeasureTheory Polynomial

set_option autoImplicit false

namespace Ising3D

/-- **Entry point J39: Theorem ons:integral-theorem (generalized Onsager-type integral
representation), tex 592-614.** See `exAG_integral_theorem` for the eight clauses:
(ons:integral) with integrability and the improper reading at `x = 1`, (ons:regularized),
(ons:kernel-bound) `0 ≤ 𝒦(K, u) ≤ 1/(1 + u) ≤ 1`, the continuous extension to `[0,1]` with
`𝒦(K, 0) = m_+(K)` (ons:magnetization) and `𝒦(K, 1) = M_1(K)`, and the limit at `u ↓ 0`. -/
theorem exAG_main_J39 (K : ℝ) (hK : 0 ≤ K) :
    IntegrableOn (fun x ↦ exAF_Aiso (exAE_y K) (exAE_d K * x) / x) (Set.Ioo 0 1) ∧
    isoPressure K = 3 * K + Real.log 2 -
      ∫ x in Set.Ioo 0 1, exAF_Aiso (exAE_y K) (exAE_d K * x) / x ∧
    Tendsto (fun b ↦ ∫ x in (0 : ℝ)..b, exAF_Aiso (exAE_y K) (exAE_d K * x) / x)
      (𝓝[<] 1) (𝓝 (3 * K + Real.log 2 - isoPressure K)) ∧
    IntegrableOn (exAG_kernel K) (Set.Ioo 0 1) ∧
    isoPressure K = 3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernel K u ∧
    (∀ u ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ exAG_kernel K u ∧ exAG_kernel K u ≤ 1 / (1 + u) ∧ 1 / (1 + u) ≤ 1) ∧
    (∃ Kc : ℝ → ℝ, ContinuousOn Kc (Set.Icc 0 1) ∧
      Set.EqOn Kc (exAG_kernel K) (Set.Ioo 0 1) ∧
      Kc 0 = spontaneousMagnetization K ∧ Kc 1 = exAE_M 1 K) ∧
    Tendsto (exAG_kernel K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) :=
  exAG_integral_theorem K hK

/-- **Entry point J39 in `B_n` form (fully proved).** Theorem ons:integral-theorem with the
series `Σ_n ξ^n B_n(y)` in place of the arithmetic kernel; see `exAG_integral_theorem_B`. -/
theorem exAG_main_J39_B (K : ℝ) (hK : 0 ≤ K) :
    IntegrableOn (fun x ↦ exAG_AisoB (exAE_y K) (exAE_d K * x) / x) (Set.Ioo 0 1) ∧
    isoPressure K = 3 * K + Real.log 2 -
      ∫ x in Set.Ioo 0 1, exAG_AisoB (exAE_y K) (exAE_d K * x) / x ∧
    Tendsto (fun b ↦ ∫ x in (0 : ℝ)..b, exAG_AisoB (exAE_y K) (exAE_d K * x) / x)
      (𝓝[<] 1) (𝓝 (3 * K + Real.log 2 - isoPressure K)) ∧
    IntegrableOn (exAG_kernelB K) (Set.Ioo 0 1) ∧
    isoPressure K = 3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernelB K u ∧
    (∀ u ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ exAG_kernelB K u ∧ exAG_kernelB K u ≤ 1 / (1 + u) ∧ 1 / (1 + u) ≤ 1) ∧
    (∃ Kc : ℝ → ℝ, ContinuousOn Kc (Set.Icc 0 1) ∧
      Set.EqOn Kc (exAG_kernelB K) (Set.Ioo 0 1) ∧
      Kc 0 = spontaneousMagnetization K ∧ Kc 1 = exAE_M 1 K) ∧
    Tendsto (exAG_kernelB K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) :=
  exAG_integral_theorem_B K hK

/-- **Entry point J41: Theorem ons:global-theorem (uniform arithmetic reconstruction on the
physical temperature domain), tex 619-635.** (ons:series) as a convergent series with the
balanced residues, the integral equals the series, (ons:moment-bound), and the uniform tail
(ons:tail) `|ψ_{3,N}(K) - ψ₃(K)| ≤ √(π/N)` for all `N ≥ 1`, `K ≥ 0`. See `exAG_global_theorem`. -/
theorem exAG_main_J41 :
    (∀ K : ℝ, 0 ≤ K → HasSum (fun n : ℕ ↦ exAE_d K ^ (n + 1) / (n + 1) *
        ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
          (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ))
        (3 * K + Real.log 2 - isoPressure K)) ∧
    (∀ K : ℝ, 0 ≤ K → ∫ x in Set.Ioo 0 1, exAF_Aiso (exAE_y K) (exAE_d K * x) / x =
        ∑' n : ℕ, exAE_d K ^ (n + 1) / (n + 1) *
          ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
            (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ)) ∧
    (∀ K : ℝ, 0 ≤ K → ∀ n : ℕ, 1 ≤ n →
      0 ≤ exAE_M n K ∧ exAE_M n K ≤ min 1 (Real.sqrt (Real.pi / n))) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ K : ℝ, 0 ≤ K →
      |(3 * K + Real.log 2 - ∑ n ∈ Finset.range N, exAE_d K ^ (n + 1) / (n + 1) *
          ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
            (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ)) -
        isoPressure K| ≤ Real.sqrt (Real.pi / N)) :=
  exAG_global_theorem

/-- **Entry point J41 in `B_n` form (fully proved).** Theorem ons:global-theorem with `B_n(y)`
in place of `Σ_k y^k bal_{2^{9n}}(b_{n,k})`; see `exAG_global_theorem_B`. -/
theorem exAG_main_J41_B :
    (∀ K : ℝ, 0 ≤ K → HasSum (fun n : ℕ ↦ exAE_d K ^ (n + 1) / (n + 1) *
        aeval (exAE_y K) (exAE_B (n + 1))) (3 * K + Real.log 2 - isoPressure K)) ∧
    (∀ K : ℝ, 0 ≤ K → ∫ x in Set.Ioo 0 1, exAG_AisoB (exAE_y K) (exAE_d K * x) / x =
        ∑' n : ℕ, exAE_d K ^ (n + 1) / (n + 1) * aeval (exAE_y K) (exAE_B (n + 1))) ∧
    (∀ K : ℝ, 0 ≤ K → ∀ n : ℕ, 1 ≤ n →
      0 ≤ exAE_M n K ∧ exAE_M n K ≤ min 1 (Real.sqrt (Real.pi / n))) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ K : ℝ, 0 ≤ K →
      |(3 * K + Real.log 2 - ∑ n ∈ Finset.range N, exAE_d K ^ (n + 1) / (n + 1) *
          aeval (exAE_y K) (exAE_B (n + 1))) - isoPressure K| ≤ Real.sqrt (Real.pi / N)) :=
  exAG_global_theorem_B

/-- **Entry point J42 (tex 636): the integral and the series give the bulk pressure of
(bulk:physical-pressure), for every `K ≥ 0` (both phases and the critical point).** See
`exAG_bulk_pressure`. The
paper's remarks that no analytic continuation is needed and that no free-fermion or closed-form
claim is made are not assertions. -/
theorem exAG_main_J42 (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun N : ℕ ↦ Real.log (cubAD_Zcube N (fun _ ↦ K)) / (N : ℝ) ^ 3) atTop
      (𝓝 (3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernel K u)) ∧
    3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernel K u =
      3 * K + Real.log 2 - ∑' n : ℕ, exAE_d K ^ (n + 1) / (n + 1) *
        ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
          (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ) ∧
    3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernel K u =
      Real.log 2 + 3 * Real.log (Real.cosh K) + cubAD_phi3 (fun _ ↦ Real.tanh K) :=
  exAG_bulk_pressure K hK

/-- **Entry point J42 in `B_n` form (fully proved).** See `exAG_bulk_pressure_B`. -/
theorem exAG_main_J42_B (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun N : ℕ ↦ Real.log (cubAD_Zcube N (fun _ ↦ K)) / (N : ℝ) ^ 3) atTop
      (𝓝 (3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernelB K u)) ∧
    3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernelB K u =
      3 * K + Real.log 2 - ∑' n : ℕ, exAE_d K ^ (n + 1) / (n + 1) *
        aeval (exAE_y K) (exAE_B (n + 1)) ∧
    3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernelB K u =
      Real.log 2 + 3 * Real.log (Real.cosh K) + cubAD_phi3 (fun _ ↦ Real.tanh K) :=
  exAG_bulk_pressure_B K hK

/-- **Entry point J43 (tex 639-644), bulk part: the thermodynamic measure `ν_K` (fully
proved).** For `K ≥ 0`: `ν_K` is a probability measure carried by `[0,1]`; (ons:moment)
`∫ λ^n dν_K = M_n(K)` for every `n`, with `M_0 = 1` and `M_n(K) = 2 d(K)^n B_n(y)` for
`n ≥ 1`; `ν_K` is the only probability measure on `[0,1]` with these moments ("the moments
determine the measure uniquely"); and `ν_0 = δ_0`. The paper's construction of `ν_K` as the weak
limit of the folded empirical measures on tori is stage ExAH; the residue form of (ons:moment)
is `exAG_main_J43_residue`. -/
theorem exAG_main_J43 (K : ℝ) (hK : 0 ≤ K) :
    IsProbabilityMeasure (exAG_nu K) ∧ exAG_nu K (Set.Icc 0 1)ᶜ = 0 ∧
    (∀ n : ℕ, ∫ t, t ^ n ∂(exAG_nu K) = exAE_M n K) ∧
    exAE_M 0 K = 1 ∧
    (∀ n : ℕ, 1 ≤ n → exAE_M n K = 2 * exAE_d K ^ n * aeval (exAE_y K) (exAE_B n)) ∧
    (∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν (Set.Icc 0 1)ᶜ = 0 →
      (∀ n : ℕ, 1 ≤ n → ∫ t, t ^ n ∂ν = exAE_M n K) → ν = exAG_nu K) ∧
    exAG_nu 0 = Measure.dirac 0 :=
  ⟨inferInstance, exAG_nu_support K, fun n ↦ exAG_nu_moment K hK n,
    by simp only [exAE_M, ↓reduceIte],
    fun n hn ↦ exAG_M_eq K n hn, fun ν _ hν h ↦ exAG_nu_unique K hK ν hν h, exAG_nu_zero⟩

/-- **Entry point J43, residue form of (ons:moment), tex 641-643.** For `K ≥ 0`, `n ≥ 1`:
`M_n(K) = ∫ λ^n dν_K = 2 d(K)^n Σ_{k=0}^{2n} y^k bal_{2^{9n}}(b_{n,k})`. See `exAG_moment`. -/
theorem exAG_main_J43_residue (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    ∫ t, t ^ n ∂(exAG_nu K) = exAE_M n K ∧
    exAE_M n K = 2 * exAE_d K ^ n * ∑ k ∈ Finset.range (2 * n + 1),
      exAE_y K ^ k * (exAA_bal (2 ^ (9 * n)) ((exAF_b n k).val : ℤ) : ℝ) :=
  exAG_moment K hK n hn

/-- **Entry point J44: (ons:field-pressure), tex 646-650 (fully proved).** For `K ≥ 0` and
`h > 0`: `λ ↦ log(1 - λ sech² h)` is `ν_K`-integrable and
`ψ₃(K, h) = 3K + log(2 cosh h) + ½ ∫ log(1 - λ sech² h) dν_K(λ)`. (The formula holds for every
real `h`: `exAG_field_pressure_all`.) -/
theorem exAG_main_J44 (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    Integrable (fun t : ℝ ↦ Real.log (1 - t / Real.cosh h ^ 2)) (exAG_nu K) ∧
    pressure (fun _ ↦ K) h = 3 * K + Real.log (2 * Real.cosh h) +
      (1 / 2) * ∫ t, Real.log (1 - t / Real.cosh h ^ 2) ∂(exAG_nu K) :=
  ⟨(exAG_field_pressure K hK h hh).1, (exAG_field_pressure K hK h hh).2.1⟩

/-- **Entry point J46: (ons:field-mag) and the properties of the magnetization, tex 652-655
(fully proved).** For `K ≥ 0`:
(1) for `h > 0`, with `u = tanh h`: `m(K, h) = ∂_h ψ₃(K, h) = u ∫ dν_K(λ)/(1 - λ(1 - u²))`,
the integrand being `ν_K`-integrable and the derivative genuine;
(2) the pressure is convex and one-Lipschitz in `h`;
(3) `0 ≤ m(K, h) ≤ 1` for `h > 0`;
(4) `lim_{h ↓ 0} m(K, h) = m_+(K)`;
(5) `m_+(K)` is the right derivative of the pressure at zero field;
(6) `m_+(K)` is the magnetization of the plus state (the infimum over `M` of the plus-boundary
magnetizations at the origin of the cubes of radius `M`). -/
theorem exAG_main_J46 (K : ℝ) (hK : 0 ≤ K) :
    (∀ h : ℝ, 0 < h →
      Integrable (fun t : ℝ ↦ 1 / (1 - t * (1 - Real.tanh h ^ 2))) (exAG_nu K) ∧
      HasDerivAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (exAG_mag K h) h ∧
      exAG_mag K h =
        Real.tanh h * ∫ t, 1 / (1 - t * (1 - Real.tanh h ^ 2)) ∂(exAG_nu K)) ∧
    ConvexOn ℝ Set.univ (fun h : ℝ ↦ pressure (fun _ ↦ K) h) ∧
    LipschitzWith 1 (fun h : ℝ ↦ pressure (fun _ ↦ K) h) ∧
    (∀ h : ℝ, 0 < h → 0 ≤ exAG_mag K h ∧ exAG_mag K h ≤ 1) ∧
    Tendsto (exAG_mag K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) ∧
    HasDerivWithinAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (spontaneousMagnetization K)
      (Set.Ici 0) 0 ∧
    spontaneousMagnetization K = ⨅ M, adcsPlusMag K M := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := exAG_mag_props K hK
  exact ⟨fun h hh ↦ ⟨(exAG_mag_formula K hK h hh).1, exAG_mag_hasDerivAt K hK h hh,
    (exAG_mag_formula K hK h hh).2⟩, h1, h2, fun h hh ↦ (h3 h hh).2, h4, h5, h6⟩

/-- **Entry point J47: (ons:measure-tail), tex 657-660 (fully proved).** For `K ≥ 0`:
`ν_K([1 - s₀, 1]) ≤ min(1, 2√s₀)` for `0 < s₀ ≤ 1` (uniformly in `K`), and `ν_K` has no atom at
`1`. -/
theorem exAG_main_J47 (K : ℝ) (hK : 0 ≤ K) :
    (∀ s₀ : ℝ, 0 < s₀ → s₀ ≤ 1 →
      (exAG_nu K (Set.Icc (1 - s₀) 1)).toReal ≤ min 1 (2 * Real.sqrt s₀)) ∧
    exAG_nu K {1} = 0 :=
  ⟨fun s₀ h0 h1 ↦ exAG_tail_min K hK s₀ h0 h1, exAG_nu_no_atom K hK⟩

/-- **Entry point J48: integration of the distribution tail and (ons:moment-bound), tex 661-668
(fully proved).** For `K ≥ 0` and `n ≥ 1`:
`M_n(K) = n ∫_0^1 a^{n-1} ν_K([a,1]) da ≤ 2n ∫_0^1 a^{n-1} √(1-a) da
  = √π Γ(n+1)/Γ(n+3/2) ≤ √(π/n)`, `Γ(n+1)² ≤ Γ(n+1/2) Γ(n+3/2)`, and
`0 ≤ M_n(K) ≤ min(1, √(π/n))`. -/
theorem exAG_main_J48 (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    exAE_M n K = n * ∫ a in (0 : ℝ)..1, a ^ (n - 1) * (exAG_nu K).real (Set.Icc a 1) ∧
    exAE_M n K ≤ 2 * (n : ℝ) * ∫ a in (0 : ℝ)..1, a ^ (n - 1) * Real.sqrt (1 - a) ∧
    2 * (n : ℝ) * ∫ a in (0 : ℝ)..1, a ^ (n - 1) * Real.sqrt (1 - a) =
      Real.sqrt Real.pi * Real.Gamma (n + 1) / Real.Gamma (n + 3 / 2) ∧
    Real.sqrt Real.pi * Real.Gamma (n + 1) / Real.Gamma (n + 3 / 2) ≤ Real.sqrt (Real.pi / n) ∧
    Real.Gamma (n + 1) ^ 2 ≤ Real.Gamma (n + 1 / 2) * Real.Gamma (n + 3 / 2) ∧
    0 ≤ exAE_M n K ∧ exAE_M n K ≤ min 1 (Real.sqrt (Real.pi / n)) :=
  exAG_moment_chain K hK n hn

/-- **Entry point J49: the zero-field limit, (ons:log-expansion) and the remainder, tex 671-675
(fully proved).** For `K ≥ 0`:
(1) `ψ₃(K, h) → ψ₃(K)` as `h ↓ 0`;
(2) `λ ↦ log(1 - λ)` is `ν_K`-integrable and `-∫ log(1 - λ) dν_K = Σ_{n ≥ 1} M_n(K)/n < ∞`;
(3) `ψ₃(K) = 3K + log 2 + ½ ∫ log(1 - λ) dν_K(λ)`;
(4) for `N ≥ 1` the remainder of (ons:series) in `B_n` form after `N` terms is the convergent
tail `½ Σ_{n > N} M_n(K)/n`, and
`½ Σ_{n > N} M_n(K)/n ≤ ½ √π Σ_{n > N} n^{-3/2} ≤ √(π/N)`. -/
theorem exAG_main_J49 (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (𝓝[>] 0) (𝓝 (isoPressure K)) ∧
    Integrable (fun t : ℝ ↦ Real.log (1 - t)) (exAG_nu K) ∧
    HasSum (fun n : ℕ ↦ exAE_M (n + 1) K / (n + 1)) (-∫ t, Real.log (1 - t) ∂(exAG_nu K)) ∧
    isoPressure K = 3 * K + Real.log 2 + 1 / 2 * ∫ t, Real.log (1 - t) ∂(exAG_nu K) ∧
    (∀ N : ℕ, 1 ≤ N →
      Summable (fun n : ℕ ↦ exAE_M (n + N + 1) K / ((n + N + 1 : ℕ) : ℝ)) ∧
      (3 * K + Real.log 2 - ∑ n ∈ Finset.range N,
          exAE_d K ^ (n + 1) / (n + 1) * aeval (exAE_y K) (exAE_B (n + 1))) - isoPressure K =
        1 / 2 * ∑' n : ℕ, exAE_M (n + N + 1) K / ((n + N + 1 : ℕ) : ℝ) ∧
      1 / 2 * ∑' n : ℕ, exAE_M (n + N + 1) K / ((n + N + 1 : ℕ) : ℝ) ≤
        1 / 2 * Real.sqrt Real.pi * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ∧
      1 / 2 * Real.sqrt Real.pi * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        Real.sqrt (Real.pi / N)) :=
  ⟨exAG_pressure_tendsto_zero K, (exAG_log_expansion K hK).1, (exAG_log_expansion K hK).2,
    exAG_zero_field K hK, fun N hN ↦ exAG_series_tail K hK N hN⟩

/-- **Entry point J50: (ons:kernel-resolvent), tex 675-680.** For `K ≥ 0` and `0 ≤ x < 1`:
the series (ons:arithmetic-kernel) converges at `ξ = d(K) x`,
`A_iso(y, d x) = ½ Σ_{n ≥ 1} M_n(K) x^n = ½ ∫ λx/(1 - λx) dν_K(λ)`. The termwise integration
against `dx/x` (ons:integral, improper at `x = 1`) and the substitution `x = 1 - u²`
(ons:regularized) are clauses (1)-(5) of `exAG_main_J39`. See `exAG_resolvent`. -/
theorem exAG_main_J50 (K : ℝ) (hK : 0 ≤ K) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ (exAE_d K * x) ^ (n + 1) *
        ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
          (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ))
      (exAF_Aiso (exAE_y K) (exAE_d K * x)) ∧
    HasSum (fun n : ℕ ↦ 1 / 2 * (exAE_M (n + 1) K * x ^ (n + 1)))
      (exAF_Aiso (exAE_y K) (exAE_d K * x)) ∧
    Integrable (fun t : ℝ ↦ t * x / (1 - t * x)) (exAG_nu K) ∧
    exAF_Aiso (exAE_y K) (exAE_d K * x) =
      1 / 2 * ∫ t, t * x / (1 - t * x) ∂(exAG_nu K) :=
  exAG_resolvent K hK x hx0 hx1

/-- **Entry point J50 in `B_n` form (fully proved).** See `exAG_resolventB`. -/
theorem exAG_main_J50_B (K : ℝ) (hK : 0 ≤ K) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ (exAE_d K * x) ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)))
      (exAG_AisoB (exAE_y K) (exAE_d K * x)) ∧
    HasSum (fun n : ℕ ↦ 1 / 2 * (exAE_M (n + 1) K * x ^ (n + 1)))
      (exAG_AisoB (exAE_y K) (exAE_d K * x)) ∧
    Integrable (fun t : ℝ ↦ t * x / (1 - t * x)) (exAG_nu K) ∧
    exAG_AisoB (exAE_y K) (exAE_d K * x) =
      1 / 2 * ∫ t, t * x / (1 - t * x) ∂(exAG_nu K) :=
  exAG_resolventB K hK x hx0 hx1

/-- **Entry point J51: (ons:mag-kernel-identity) and the endpoints of the kernel, tex
681-685.** For `K ≥ 0` (every fixed temperature, including criticality):
(1) for `0 < u < 1`, `𝒦(K, u) = u ∫ λ/(1 - λ(1 - u²)) dν_K(λ) = (m(K, artanh u) - u)/(1 - u²)`
(with integrability);
(2) `𝒦(K, ·)` is continuous on `(0,1)`;
(3) `𝒦(K, u) → M_1(K)` as `u ↑ 1` ("`𝒦(K, 1) = M_1(K)`");
(4) `𝒦(K, u) → m_+(K)` as `u ↓ 0` ("`𝒦(K, 0) = m_+(K)`").
The continuous extension to `[0,1]` is clause (7) of `exAG_main_J39`. See
`exAG_kernel_identity`. -/
theorem exAG_main_J51 (K : ℝ) (hK : 0 ≤ K) :
    (∀ u : ℝ, 0 < u → u < 1 →
      Integrable (fun t : ℝ ↦ t / (1 - t * (1 - u ^ 2))) (exAG_nu K) ∧
      exAG_kernel K u = u * ∫ t, t / (1 - t * (1 - u ^ 2)) ∂(exAG_nu K) ∧
      exAG_kernel K u = (exAG_mag K (Real.artanh u) - u) / (1 - u ^ 2)) ∧
    ContinuousOn (exAG_kernel K) (Set.Ioo 0 1) ∧
    Tendsto (exAG_kernel K) (𝓝[<] 1) (𝓝 (exAE_M 1 K)) ∧
    Tendsto (exAG_kernel K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) :=
  exAG_kernel_identity K hK

/-- **Entry point J51 in `B_n` form (fully proved).** See `exAG_kernelB_resolvent`,
`exAG_kernelB_mag`, `exAG_kernelB_continuousOn`, `exAG_kernelB_tendsto_one`,
`exAG_kernelB_tendsto_zero`. -/
theorem exAG_main_J51_B (K : ℝ) (hK : 0 ≤ K) :
    (∀ u : ℝ, 0 < u → u < 1 →
      Integrable (fun t : ℝ ↦ t / (1 - t * (1 - u ^ 2))) (exAG_nu K) ∧
      exAG_kernelB K u = u * ∫ t, t / (1 - t * (1 - u ^ 2)) ∂(exAG_nu K) ∧
      exAG_kernelB K u = (exAG_mag K (Real.artanh u) - u) / (1 - u ^ 2)) ∧
    ContinuousOn (exAG_kernelB K) (Set.Ioo 0 1) ∧
    Tendsto (exAG_kernelB K) (𝓝[<] 1) (𝓝 (exAE_M 1 K)) ∧
    Tendsto (exAG_kernelB K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) :=
  ⟨fun u hu0 hu1 ↦ ⟨(exAG_kernelB_resolvent K hK u hu0 hu1).1,
    (exAG_kernelB_resolvent K hK u hu0 hu1).2, exAG_kernelB_mag K hK u hu0 hu1⟩,
    exAG_kernelB_continuousOn K hK, exAG_kernelB_tendsto_one K hK,
    exAG_kernelB_tendsto_zero K hK⟩

end Ising3D
