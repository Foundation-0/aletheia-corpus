import Ising.PaperII.Moments.Measures.Moments
import Ising.PaperII.Moments.Measures.Compact
import Ising.PaperII.Moments.Measures.LayerCake
import Ising.PaperII.Moments.Measures.Gamma
import Ising.PaperII.Moments.Measures.Log
import Ising.PaperII.Moments.Measures.RegKernel
import Ising.PaperII.Moments.Measures.Bound
import Ising.PaperII.Moments.Measures.Unit
import Ising.PaperII.Moments.Measures.Factor
import Ising.PaperII.Moments.Measures.Product
import Ising.PaperII.Moments.Measures.Positivity

/-!
# Stage ExAB: entry points (generic real analysis of moment sequences on `[0,1]`)

Leaf of stage ExAB of the formalisation of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` (tex 639-685 and
3959-3977, generic content). The setting is a Borel probability measure `ν` on `ℝ` carried by
`[0,1]` (`IsProbabilityMeasure ν`, `ν (Set.Icc 0 1)ᶜ = 0`) with moments `M_n = ∫ t^n dν`
(`exAB_moment`), `b_n = M_n/2` (`exAB_b`), the formal unit `g = exp(-∑ b_n x^n/n)`
(`exAB_unit`, coefficients `-u_n`, `exAB_u`) and its product coefficients `c_n` (`exAB_c`).
The tail estimate `ons:measure-tail` enters as the hypothesis
`∀ s, 0 < s → s ≤ 1 → ν.real (Set.Icc (1 - s) 1) ≤ 2 * √s`. One entry point per inventory
entry:

* J43 (tex 639-644), determinacy of the moment problem, weak convergence from moments and
  existence of the limit measure by compactness: `exAB_main_J43`;
* J48 (tex 661-668), layer cake, Beta integral, Gamma ratio, the moment bound: `exAB_main_J48`;
* J49 (tex 671-675), logarithm expansions, the limit `x ↑ 1`, the remainder `√(π/N)`:
  `exAB_main_J49`;
* J50 (tex 675-680), the kernel, its resolvent form and its termwise integration:
  `exAB_main_J50`;
* J111 (tex 3959-3971), nonnegativity of the `u_n`: `exAB_main_J111`;
* J112 (tex 3973-3977), the product factors: `exAB_main_J112` (and `exAB_main_J112_removal` for
  the removal lemma).

Nothing here refers to the Ising model; the Ising-specific parts of these entries (the
identification of `ν` with the thermodynamic measure `ν_K`, of `M_n` with `2 d^n B_n(y)` and of
`c_n` with `d^n A_n(y)`) belong to stages ExAG, ExAH and ExAP.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Ising3D

/-- **Entry point J43 (tex 639-644): the determinate Hausdorff moment problem.**
(1) Two probability measures carried by `[0,1]` with the same moments `M_n`, `n ≥ 1`, are equal
("the moments determine the measure uniquely"). (2) If the moments of probability measures
`ν_i` carried by `[0,1]` converge along a filter to those of such a measure `ν`, then `ν_i → ν`
weakly ("all subsequential limits agree"). (3) If `M_1 = 0` then `ν = δ_0` (the case `K = 0`).
(4) Existence by compactness: if the filter is nontrivial and the moments `M_n(ν_i)` converge to
numbers `m_n`, there is a probability measure `ν` carried by `[0,1]` with these moments, and
`ν_i → ν` weakly ("thus the thermodynamic measure exists").
See `exAB_determinacy`, `exAB_weak_convergence`, `exAB_eq_dirac_zero`, `exAB_exists_limit`. -/
theorem exAB_main_J43 {ι : Type*} (l : Filter ι) :
    (∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      μ (Set.Icc 0 1)ᶜ = 0 → ν (Set.Icc 0 1)ᶜ = 0 →
      (∀ n : ℕ, 1 ≤ n → exAB_moment μ n = exAB_moment ν n) → μ = ν) ∧
    (∀ (νs : ι → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ),
      (∀ᶠ i in l, (νs i : Measure ℝ) (Set.Icc 0 1)ᶜ = 0) →
      (ν : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 →
      (∀ n : ℕ, 1 ≤ n → Tendsto (fun i ↦ exAB_moment (νs i : Measure ℝ) n) l
        (𝓝 (exAB_moment (ν : Measure ℝ) n))) →
      Tendsto νs l (𝓝 ν)) ∧
    (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν (Set.Icc 0 1)ᶜ = 0 →
      exAB_moment ν 1 = 0 → ν = Measure.dirac 0) ∧
    (l.NeBot → ∀ νs : ι → ProbabilityMeasure ℝ,
      (∀ i, (νs i : Measure ℝ) (Set.Icc 0 1)ᶜ = 0) → ∀ m : ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n → Tendsto (fun i ↦ exAB_moment (νs i : Measure ℝ) n) l (𝓝 (m n))) →
      ∃ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 ∧
        (∀ n : ℕ, 1 ≤ n → exAB_moment (ν : Measure ℝ) n = m n) ∧ Tendsto νs l (𝓝 ν)) :=
  ⟨fun μ ν _ _ hμ hν h ↦ exAB_determinacy μ ν hμ hν h,
    fun νs ν hs hν h ↦ exAB_weak_convergence l νs ν hs hν h,
    fun ν _ hν h1 ↦ exAB_eq_dirac_zero ν hν h1,
    fun hl νs hs m hm ↦ @exAB_exists_limit _ l hl νs hs m hm⟩

/-- **Entry point J48 (tex 661-668): integration of the distribution tail.** For a probability
measure carried by `[0,1]` and `n ≥ 1`:
(1) `M_n = n ∫_0^1 a^{n-1} ν([a,1]) da`;
(2) if `ν([1-s,1]) ≤ 2√s` for `0 < s ≤ 1`, then `M_n ≤ 2n ∫_0^1 a^{n-1} √(1-a) da` and
`0 ≤ M_n ≤ min(1, √(π/n))` (`ons:moment-bound`);
(3) `2n ∫_0^1 a^{n-1} √(1-a) da = √π Γ(n+1)/Γ(n+3/2)`;
(4) `√π Γ(n+1)/Γ(n+3/2) ≤ √(π/n)`;
(5) `Γ(n+1)² ≤ Γ(n+1/2) Γ(n+3/2)`;
(6) `M_n ≤ 1`.
See `exAB_layer_cake`, `exAB_moment_le_beta`, `exAB_moment_bound`, `exAB_beta_value`,
`exAB_gamma_ratio_le`, `exAB_gamma_logconvex`. -/
theorem exAB_main_J48 (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (n : ℕ) (hn : 1 ≤ n) :
    exAB_moment ν n = n * ∫ a in (0 : ℝ)..1, a ^ (n - 1) * ν.real (Set.Icc a 1) ∧
    ((∀ s : ℝ, 0 < s → s ≤ 1 → ν.real (Set.Icc (1 - s) 1) ≤ 2 * Real.sqrt s) →
      exAB_moment ν n ≤ 2 * (n : ℝ) * ∫ a in (0 : ℝ)..1, a ^ (n - 1) * Real.sqrt (1 - a) ∧
      0 ≤ exAB_moment ν n ∧ exAB_moment ν n ≤ min 1 (Real.sqrt (Real.pi / n))) ∧
    2 * (n : ℝ) * ∫ a in (0 : ℝ)..1, a ^ (n - 1) * Real.sqrt (1 - a) =
      Real.sqrt Real.pi * Real.Gamma (n + 1) / Real.Gamma (n + 3 / 2) ∧
    Real.sqrt Real.pi * Real.Gamma (n + 1) / Real.Gamma (n + 3 / 2) ≤ Real.sqrt (Real.pi / n) ∧
    Real.Gamma (n + 1) ^ 2 ≤ Real.Gamma (n + 1 / 2) * Real.Gamma (n + 3 / 2) ∧
    exAB_moment ν n ≤ 1 :=
  ⟨exAB_layer_cake ν hν n hn,
    fun htail ↦ ⟨exAB_moment_le_beta ν hν htail n hn, exAB_moment_bound ν hν htail n hn⟩,
    exAB_beta_value n hn, exAB_gamma_ratio_le n hn, exAB_gamma_logconvex n,
    exAB_moment_le_one ν hν n⟩

/-- **Entry point J49 (tex 671-675): the logarithm expansion and the uniform remainder.** For a
probability measure carried by `[0,1]`:
(1) for `0 ≤ x < 1`, `log(1 - t x)` is integrable and `-∫ log(1 - t x) dν = ∑ M_n x^n/n`;
(2) if `∑ M_n/n < ∞` then `ν({1}) = 0`, `log(1 - t)` is integrable,
`-∫ log(1 - t) dν = ∑ M_n/n` (`ons:log-expansion`), and `∫ log(1 - t x) dν → ∫ log(1 - t) dν`
as `x ↑ 1` (the zero-field limit);
(3) under the tail estimate, `∑ M_n/n < ∞`, and for `0 ≤ x ≤ 1`, `N ≥ 1` the remainder of
`(1/2) ∑ M_n x^n/n` after `N` terms lies between `0` and `√(π/N)`, with the intermediate bound
`(1/2) √π ∑_{n>N} n^{-3/2}`;
(4) `(1/2) √π ∑_{n>N} n^{-3/2} ≤ √(π/N)` for `N ≥ 1`.
See `exAB_log_expansion`, `exAB_log_expansion_one`, `exAB_log_integral_tendsto`,
`exAB_summable_moment_div`, `exAB_log_series_remainder`, `exAB_moment_tail_le`,
`exAB_tail_sum_le`. -/
theorem exAB_main_J49 (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0) :
    (∀ x : ℝ, 0 ≤ x → x < 1 →
      Integrable (fun t : ℝ ↦ Real.log (1 - t * x)) ν ∧
      HasSum (fun n : ℕ ↦ exAB_moment ν (n + 1) * x ^ (n + 1) / (n + 1))
        (-∫ t, Real.log (1 - t * x) ∂ν)) ∧
    ((Summable fun n : ℕ ↦ exAB_moment ν (n + 1) / (n + 1)) →
      ν {1} = 0 ∧ Integrable (fun t : ℝ ↦ Real.log (1 - t)) ν ∧
      HasSum (fun n : ℕ ↦ exAB_moment ν (n + 1) / (n + 1)) (-∫ t, Real.log (1 - t) ∂ν) ∧
      Tendsto (fun x : ℝ ↦ ∫ t, Real.log (1 - t * x) ∂ν) (𝓝[<] 1)
        (𝓝 (∫ t, Real.log (1 - t) ∂ν))) ∧
    ((∀ s : ℝ, 0 < s → s ≤ 1 → ν.real (Set.Icc (1 - s) 1) ≤ 2 * Real.sqrt s) →
      (Summable fun n : ℕ ↦ exAB_moment ν (n + 1) / (n + 1)) ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ N : ℕ, 1 ≤ N →
        (0 ≤ 1 / 2 * (-∫ t, Real.log (1 - t * x) ∂ν -
            ∑ n ∈ Finset.range N, exAB_moment ν (n + 1) * x ^ (n + 1) / (n + 1)) ∧
          1 / 2 * (-∫ t, Real.log (1 - t * x) ∂ν -
            ∑ n ∈ Finset.range N, exAB_moment ν (n + 1) * x ^ (n + 1) / (n + 1)) ≤
            Real.sqrt (Real.pi / N)) ∧
        Summable (fun n : ℕ ↦
          exAB_moment ν (n + N + 1) * x ^ (n + N + 1) / ((n + N + 1 : ℕ) : ℝ)) ∧
        1 / 2 * ∑' n : ℕ,
            exAB_moment ν (n + N + 1) * x ^ (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) ≤
          1 / 2 * Real.sqrt Real.pi * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ∧
    (∀ N : ℕ, 1 ≤ N →
      Summable (fun n : ℕ ↦ ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      1 / 2 * Real.sqrt Real.pi * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        Real.sqrt (Real.pi / N)) := by
  refine ⟨fun x hx0 hx1 ↦ exAB_log_expansion ν hν x hx0 hx1, fun hsum ↦ ?_, fun htail ↦ ?_,
    fun N hN ↦ ⟨exAB_summable_tail N, exAB_tail_sum_le N hN⟩⟩
  · obtain ⟨h1, h2, h3⟩ := exAB_log_expansion_one ν hν hsum
    exact ⟨h1, h2, h3, exAB_log_integral_tendsto ν hν hsum⟩
  · refine ⟨exAB_summable_moment_div ν hν htail, fun x hx0 hx1 N hN ↦ ?_⟩
    obtain ⟨h1, -, h3, -⟩ := exAB_moment_tail_le ν hν htail N hN x hx0 hx1
    exact ⟨exAB_log_series_remainder ν hν htail x hx0 hx1 N hN, h1, h3⟩

/-- **Entry point J50 (tex 675-680): the kernel series, its resolvent form and its termwise
integration.** For a probability measure carried by `[0,1]`, with
`A(x) = (1/2) ∑_{n ≥ 1} M_n x^n` (`exAB_kernel`, the generic `𝒜_iso(y, d x)`) and
`𝒦(u) = (2u/(1-u²)) A(1-u²)` (`exAB_regKernel`):
(1) for `0 ≤ x < 1` the series converges and `A(x) = (1/2) ∫ t x/(1 - t x) dν`
(`ons:kernel-resolvent`);
(2) if `∑ M_n/n < ∞` then `A(x)/x` is integrable on `(0,1)`,
`∫_0^1 A(x) dx/x = (1/2) ∑ M_n/n`, the integral is also the improper one (limit of `∫_0^b` as
`b ↑ 1`), and with `x = 1 - u²`: `𝒦` is integrable on `(0,1)` with the same integral;
(3) for `0 ≤ u₀ ≤ 1` with `∑ M_n (1-u₀²)^n/n < ∞`,
`∫_{u₀}^1 𝒦(u) du = (1/2) ∑ M_n (1-u₀²)^n / n`.
See `exAB_kernel_resolvent`, `exAB_resolvent`, `exAB_kernel_integral_improper`,
`exAB_regKernel_integral`. -/
theorem exAB_main_J50 (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0) :
    (∀ x : ℝ, 0 ≤ x → x < 1 →
      HasSum (fun n : ℕ ↦ 1 / 2 * (exAB_moment ν (n + 1) * x ^ (n + 1))) (exAB_kernel ν x) ∧
      Integrable (fun t : ℝ ↦ t * x / (1 - t * x)) ν ∧
      exAB_kernel ν x = 1 / 2 * ∫ t, t * x / (1 - t * x) ∂ν) ∧
    ((Summable fun n : ℕ ↦ exAB_moment ν (n + 1) / (n + 1)) →
      IntegrableOn (fun x : ℝ ↦ exAB_kernel ν x / x) (Set.Ioo 0 1) ∧
      ∫ x in Set.Ioo (0 : ℝ) 1, exAB_kernel ν x / x =
        1 / 2 * ∑' n : ℕ, exAB_moment ν (n + 1) / (n + 1) ∧
      Tendsto (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, exAB_kernel ν x / x) (𝓝[<] 1)
        (𝓝 (1 / 2 * ∑' n : ℕ, exAB_moment ν (n + 1) / (n + 1))) ∧
      IntegrableOn (exAB_regKernel ν) (Set.Ioo 0 1) ∧
      ∫ u in Set.Ioo (0 : ℝ) 1, exAB_regKernel ν u =
        1 / 2 * ∑' n : ℕ, exAB_moment ν (n + 1) / (n + 1)) ∧
    (∀ u₀ : ℝ, 0 ≤ u₀ → u₀ ≤ 1 →
      (Summable fun n : ℕ ↦ exAB_moment ν (n + 1) * (1 - u₀ ^ 2) ^ (n + 1) / (n + 1)) →
      IntegrableOn (exAB_regKernel ν) (Set.Ioo u₀ 1) ∧
      HasSum (fun n : ℕ ↦ 1 / 2 * (exAB_moment ν (n + 1) * (1 - u₀ ^ 2) ^ (n + 1) / (n + 1)))
        (∫ u in Set.Ioo u₀ 1, exAB_regKernel ν u)) := by
  refine ⟨fun x hx0 hx1 ↦ ?_, fun hsum ↦ ?_,
    fun u₀ h0 h1 hS ↦ exAB_regKernel_integral ν hν u₀ h0 h1 hS⟩
  · obtain ⟨h1, h2⟩ := exAB_kernel_resolvent ν hν x hx0 hx1
    exact ⟨h1, (exAB_resolvent ν hν x hx0 hx1).1, h2⟩
  · obtain ⟨h1, h2, h3⟩ := exAB_kernel_integral_improper ν hν hsum
    obtain ⟨h4, h5⟩ := exAB_regKernel_integral ν hν 0 le_rfl zero_le_one (by simpa using hsum)
    refine ⟨h1, h2, h3, h4, ?_⟩
    have h6 := h5.tsum_eq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, one_pow,
      mul_one] at h6
    rw [← h6, tsum_mul_left]

/-- **Entry point J111 (tex 3959-3971): the coefficients `u_n` are nonnegative.** For a
probability measure carried by `[0,1]`, `b_n = M_n/2` and the formal unit
`g(x) = exp(-∑_{n ≥ 1} b_n x^n/n) = 1 - ∑_{n ≥ 1} u_n x^n` (`exAB_unit`, `exAB_u`):
(1) `g(0) = 1` and `[x^n] g = -u_n`;
(2) the recursion `n u_n = b_n - ∑_{j=1}^{n-1} b_{n-j} u_j` for `n ≥ 1`;
(3) the moments are log-convex, `M_{n+1}² ≤ M_n M_{n+2}`;
(4) if `M_1 = 0` then all positive moments vanish;
(5) `u_n ≥ 0` for all `n ≥ 1`.
See `exAB_unit_coeff_zero`, `exAB_u_rec`, `exAB_moment_logconvex`, `exAB_moment_eq_zero`,
`exAB_u_nonneg` (and `exAB_u_nonneg_of_logConvex` for abstract log-convex sequences). -/
theorem exAB_main_J111 (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0) :
    (PowerSeries.coeff 0 (exAB_unit (exAB_b ν)) = 1 ∧
      ∀ n : ℕ, PowerSeries.coeff n (exAB_unit (exAB_b ν)) = -exAB_u (exAB_b ν) n) ∧
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) * exAB_u (exAB_b ν) n =
      exAB_b ν n - ∑ j ∈ Finset.Ico 1 n, exAB_b ν (n - j) * exAB_u (exAB_b ν) j) ∧
    (∀ n : ℕ, exAB_moment ν (n + 1) ^ 2 ≤ exAB_moment ν n * exAB_moment ν (n + 2)) ∧
    (exAB_moment ν 1 = 0 → ∀ n : ℕ, 1 ≤ n → exAB_moment ν n = 0) ∧
    (∀ n : ℕ, 1 ≤ n → 0 ≤ exAB_u (exAB_b ν) n) :=
  ⟨⟨exAB_unit_coeff_zero _, fun n ↦ by rw [exAB_u, neg_neg]⟩,
    fun n hn ↦ exAB_u_rec _ n hn, exAB_moment_logconvex ν hν,
    fun h1 n hn ↦ exAB_moment_eq_zero ν hν h1 n hn, exAB_u_nonneg ν hν⟩

/-- **Entry point J112, first sentence (tex 3973): removal of the first factor.** Let `a` be a
real power series with `a_0 = 1`, `a_k ≤ 0` for `k ≥ 1`, and `a_m = -c` with `c ≥ 0`, `m ≥ 1`,
and let `h (1 - c x^m) = a`. Then `h_0 = 1`, `h_k ≤ 0` for all `k ≥ 1`, `h_k = a_k` for `k < m`
and `h_m = 0`: "successive removal of the first nontrivial factor from a unit with nonpositive
positive-degree coefficients preserves that property". See `exAB_remove_factor`. -/
theorem exAB_main_J112_removal (a h : PowerSeries ℝ) (m : ℕ) (hm : 1 ≤ m) (c : ℝ) (hc : 0 ≤ c)
    (ha0 : PowerSeries.coeff 0 a = 1) (ham : PowerSeries.coeff m a = -c)
    (hneg : ∀ k : ℕ, 1 ≤ k → PowerSeries.coeff k a ≤ 0)
    (hh : h * (1 - PowerSeries.C c * PowerSeries.X ^ m) = a) :
    PowerSeries.coeff 0 h = 1 ∧ (∀ k : ℕ, 1 ≤ k → PowerSeries.coeff k h ≤ 0) ∧
      (∀ k : ℕ, k < m → PowerSeries.coeff k h = PowerSeries.coeff k a) ∧
      PowerSeries.coeff m h = 0 :=
  exAB_remove_factor a h m hm c hc ha0 ham hneg hh

/-- **Entry point J112 (tex 3973-3977): the product factors.** For a probability measure
carried by `[0,1]`, `b_n = M_n/2` and the product coefficients `c_n` of `b` (`exAB_c`, the
generic `d^n A_n(y)`):
(1) formal factorisation: `exp(-∑ b_n x^n/n)` and `∏_{n ≤ R} (1 - c_n x^n)` agree through
degree `R`;
(2) `0 ≤ c_n ≤ M_n/(2n) ≤ 1/(2n)` for `n ≥ 1`;
(3) the scaled divisor relation `M_N/2 = ∑_{n ∣ N} n c_n^{N/n}`;
(4) for `0 ≤ x ≤ 1`: every factor satisfies `1 - c_n x^n ≥ 1/2`, and
`|log(1 - c_n x^n)| ≤ 2 c_n`;
(5) if `∑ M_n/n < ∞`: `∑ c_n < ∞`, and for `0 ≤ x ≤ 1` the logarithmic sum converges
absolutely with `∑ |log(1 - c_n x^n)| ≤ 2 ∑ c_n`;
(6) for `0 ≤ x ≤ 1` with `∑ M_N x^N/N < ∞`: `∑ -log(1 - c_n x^n) = (1/2) ∑ M_N x^N/N`, the
partial products converge to `exp((1/2) ∫ log(1 - t x) dν)`, and omitting the factors beyond
`R` costs between `0` and the moment tail `(1/2) ∑_{N > R} M_N x^N/N`;
(7) under the tail estimate that cost is at most `√(π/R)` for `R ≥ 1` (`field:tail`);
(8) if `M_1 = 0` then all `c_n = 0` (the case `K = 0`).
See `exAB_factorisation`, `exAB_c_bounds`, `exAB_divisor_relation`, `exAB_factor_bounds`,
`exAB_summable_abs_log`, `exAB_summable_c`, `exAB_product_hasSum`,
`exAB_product_tendsto_integral`, `exAB_product_truncation`, `exAB_product_tail`,
`exAB_c_eq_zero_of_moment`. -/
theorem exAB_main_J112 (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0) :
    (∀ R k : ℕ, k ≤ R → PowerSeries.coeff k (exAB_unit (exAB_b ν)) = PowerSeries.coeff k
      (∏ n ∈ Finset.Icc 1 R,
        (1 - PowerSeries.C (exAB_c (exAB_b ν) n) * PowerSeries.X ^ n))) ∧
    (∀ n : ℕ, 1 ≤ n → 0 ≤ exAB_c (exAB_b ν) n ∧
      exAB_c (exAB_b ν) n ≤ exAB_moment ν n / (2 * n) ∧
      exAB_moment ν n / (2 * n) ≤ 1 / (2 * n)) ∧
    (∀ N : ℕ, 1 ≤ N →
      exAB_moment ν N / 2 = ∑ n ∈ N.divisors, (n : ℝ) * exAB_c (exAB_b ν) n ^ (N / n)) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ n : ℕ, 1 ≤ n →
      1 / 2 ≤ 1 - exAB_c (exAB_b ν) n * x ^ n ∧
      |Real.log (1 - exAB_c (exAB_b ν) n * x ^ n)| ≤ 2 * exAB_c (exAB_b ν) n) ∧
    ((Summable fun n : ℕ ↦ exAB_moment ν (n + 1) / (n + 1)) →
      (Summable fun n : ℕ ↦ exAB_c (exAB_b ν) (n + 1)) ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        (Summable fun n : ℕ ↦ |Real.log (1 - exAB_c (exAB_b ν) (n + 1) * x ^ (n + 1))|) ∧
        ∑' n : ℕ, |Real.log (1 - exAB_c (exAB_b ν) (n + 1) * x ^ (n + 1))| ≤
          2 * ∑' n : ℕ, exAB_c (exAB_b ν) (n + 1)) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (Summable fun N : ℕ ↦ exAB_moment ν (N + 1) * x ^ (N + 1) / (N + 1)) →
      HasSum (fun n : ℕ ↦ -Real.log (1 - exAB_c (exAB_b ν) (n + 1) * x ^ (n + 1)))
        (1 / 2 * ∑' N : ℕ, exAB_moment ν (N + 1) * x ^ (N + 1) / (N + 1)) ∧
      Tendsto (fun R : ℕ ↦
        ∏ n ∈ Finset.range R, (1 - exAB_c (exAB_b ν) (n + 1) * x ^ (n + 1)))
        atTop (𝓝 (Real.exp (1 / 2 * ∫ t, Real.log (1 - t * x) ∂ν))) ∧
      ∀ R : ℕ,
        0 ≤ ∑ n ∈ Finset.range R, Real.log (1 - exAB_c (exAB_b ν) (n + 1) * x ^ (n + 1)) +
          1 / 2 * ∑' N : ℕ, exAB_moment ν (N + 1) * x ^ (N + 1) / (N + 1) ∧
        ∑ n ∈ Finset.range R, Real.log (1 - exAB_c (exAB_b ν) (n + 1) * x ^ (n + 1)) +
          1 / 2 * ∑' N : ℕ, exAB_moment ν (N + 1) * x ^ (N + 1) / (N + 1) ≤
          1 / 2 * ∑' N : ℕ,
            exAB_moment ν (N + R + 1) * x ^ (N + R + 1) / ((N + R + 1 : ℕ) : ℝ)) ∧
    ((∀ s : ℝ, 0 < s → s ≤ 1 → ν.real (Set.Icc (1 - s) 1) ≤ 2 * Real.sqrt s) →
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ R : ℕ, 1 ≤ R →
        0 ≤ ∑ n ∈ Finset.range R, Real.log (1 - exAB_c (exAB_b ν) (n + 1) * x ^ (n + 1)) -
          1 / 2 * ∫ t, Real.log (1 - t * x) ∂ν ∧
        ∑ n ∈ Finset.range R, Real.log (1 - exAB_c (exAB_b ν) (n + 1) * x ^ (n + 1)) -
          1 / 2 * ∫ t, Real.log (1 - t * x) ∂ν ≤ Real.sqrt (Real.pi / R)) ∧
    (exAB_moment ν 1 = 0 → ∀ n : ℕ, exAB_c (exAB_b ν) n = 0) := by
  refine ⟨fun R k hk ↦ exAB_factorisation _ R k hk, fun n hn ↦ exAB_c_bounds ν hν n hn,
    fun N hN ↦ exAB_divisor_relation ν N hN, fun x hx0 hx1 n hn ↦ ?_, fun hsum ↦ ?_,
    fun x hx0 hx1 hS ↦ ?_, fun htail x hx0 hx1 R hR ↦ exAB_product_tail ν hν htail x hx0 hx1 R hR,
    fun h1 n ↦ exAB_c_eq_zero_of_moment ν hν h1 n⟩
  · exact ⟨(exAB_factor_bounds ν hν x hx0 hx1 n hn).2.2,
      (exAB_summable_abs_log ν hν x hx0 hx1).1 n hn⟩
  · exact ⟨exAB_summable_c ν hν hsum, fun x hx0 hx1 ↦
      (exAB_summable_abs_log ν hν x hx0 hx1).2 hsum⟩
  · exact ⟨exAB_product_hasSum ν hν x hx0 hx1 hS,
      exAB_product_tendsto_integral ν hν x hx0 hx1 hS,
      fun R ↦ exAB_product_truncation ν hν x hx0 hx1 hS R⟩

end Ising3D
