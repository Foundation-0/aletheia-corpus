import Ising.PaperII.Moments.Tori.Moments

/-!
# Stage ExAH: the torus measures converge weakly to the thermodynamic measure

Tex 639-644 of `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`:
"For each fixed `K ≥ 0`, compactness gives subsequential weak limits of the probability measures
`ν_{L,K}`. Equations (ons:moment-power)-(ons:Bn-def) fix every moment for sufficiently large
`L`. By polynomial approximation of continuous functions on `[0,1]`, all subsequential limits
agree. Thus the thermodynamic measure `ν_K` exists."

Here `ν_K = exAH_nu K` is the image of the Lee–Yang measure of the library under the fold map
(the plan's definition of `ν_K`, convention E6), and the paper's construction is the theorem
that the folded torus measures converge weakly to it.

* `exAH_nu_isProbabilityMeasure`, `exAH_nu_support`, `exAH_nu_moment`: `ν_K` is a probability
  measure on `[0, 1]` with `4^n ∫ λ^n dν_K = binom(2n, n) + 2 Σ_{m=1}^n binom(2n, n+m) q_m(y)`,
  that is `∫ λ^n dν_K = 2 C_n(y) / 4^n` for `n ≥ 1` (`exAH_nu_moment_C`).
* `exAH_moment_poly`: `4^n ∫ λ^n dν_{L,K} = 2 C_n(y)` for `n ≥ 1`, `L ≥ 2n`
  ((ons:moment-power) with (ons:moment-poly)).
* `exAH_nu_tendsto_seq`: for `K ≥ 0`, along every sequence of sides tending to infinity,
  `ν_{L,K} → ν_K` weakly (in `ProbabilityMeasure ℝ`); `exAH_nu_tendsto` (all tori),
  `exAH_nu_tendsto_even` (even tori, the paper's sequence), `exAH_nu_tendsto_integral` (in terms
  of bounded continuous test functions).
* `exAH_nu_limit_unique`: every subsequential weak limit of the torus measures is `ν_K`;
  `exAH_nu_eq_of_moments`: `ν_K` is the only probability measure on `[0, 1]` with these moments
  (the determinate Hausdorff moment problem, from stage ExAB).
-/

open Polynomial MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The thermodynamic measure -/

/-- The defining properties of the Lee–Yang measure `μ_K`, `K ≥ 0`: a probability measure on the
unit circle, inversion invariant, with cosine moments `-n b_n(K)`. -/
theorem exAH_mu_spec (K : ℝ) (hK : 0 ≤ K) :
    IsProbabilityMeasure (exAH_mu K) ∧ (exAH_mu K).map (fun z ↦ z⁻¹) = exAH_mu K ∧
      ∀ n : ℕ, 1 ≤ n →
        ∫ z : Circle, ((z : ℂ) ^ n).re ∂(exAH_mu K) = -(n : ℝ) * mayerCoeff n K := by
  unfold exAH_mu
  simp only [hK, ↓reduceDIte]
  exact Classical.choose_spec (exists_leeYang_measure K hK)

/-- The fold map on the unit circle is continuous. -/
theorem exAH_foldCircle_continuous : Continuous fun z : Circle ↦ (1 + (z : ℂ).re) / 2 := by
  fun_prop

/-- For `K ≥ 0`, `ν_K` is a probability measure. -/
theorem exAH_nu_isProbabilityMeasure (K : ℝ) (hK : 0 ≤ K) :
    IsProbabilityMeasure (exAH_nu K) := by
  have := (exAH_mu_spec K hK).1
  exact (Measure.isProbabilityMeasure_map_iff
    exAH_foldCircle_continuous.measurable.aemeasurable).2 inferInstance

/-- `ν_K` is carried by `[0, 1]`. -/
theorem exAH_nu_support (K : ℝ) : exAH_nu K (Set.Icc 0 1)ᶜ = 0 := by
  rw [exAH_nu, Measure.map_apply exAH_foldCircle_continuous.measurable
    measurableSet_Icc.compl]
  have h : (fun z : Circle ↦ (1 + (z : ℂ).re) / 2) ⁻¹' (Set.Icc 0 1)ᶜ = ∅ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
      not_not]
    exact exAH_fold_mem_Icc z (Circle.norm_coe z)
  rw [h, measure_empty]

/-- The cosine functions are integrable for every finite measure on the circle. -/
theorem exAH_integrable_re_pow (μ : Measure Circle) [IsFiniteMeasure μ] (m : ℕ) :
    Integrable (fun z : Circle ↦ ((z : ℂ) ^ m).re) μ := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  simp

/-- **Moments of the thermodynamic measure.** For `K ≥ 0` and every `n`,
`4^n ∫ λ^n dν_K = binom(2n, n) + 2 Σ_{m=1}^n binom(2n, n+m) q_m(y)`, `y = e^{-4K}`. -/
theorem exAH_nu_moment (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    (4 : ℝ) ^ n * ∫ t, t ^ n ∂(exAH_nu K) =
      (Nat.centralBinom n : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 n,
        (Nat.choose (2 * n) (n + m) : ℝ) * aeval (exAE_y K) (exAE_q m) := by
  obtain ⟨hprob, -, hmom⟩ := exAH_mu_spec K hK
  have := hprob
  have hint : ∀ m ∈ Finset.Icc 1 n, Integrable
      (fun z : Circle ↦ (Nat.choose (2 * n) (n + m) : ℝ) * ((z : ℂ) ^ m).re) (exAH_mu K) :=
    fun m _ ↦ (exAH_integrable_re_pow (exAH_mu K) m).const_mul _
  have h4 : (4 : ℝ) ^ n * (4 : ℝ)⁻¹ ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  rw [exAH_nu, integral_map exAH_foldCircle_continuous.measurable.aemeasurable
    (by fun_prop)]
  simp only [exAA_circle_identity]
  rw [integral_const_mul, integral_add (integrable_const _)
    ((integrable_finsetSum _ hint).const_mul 2), integral_const_mul, integral_finsetSum _ hint,
    ← mul_assoc, h4, one_mul]
  simp only [integral_const, probReal_univ, one_smul]
  congr 2
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [integral_const_mul, hmom m (Finset.mem_Icc.1 hm).1, exAH_q_eval]

/-- Twice the value of `C_n` is the right side of (ons:moment-power), `n ≥ 1` (the central
binomial coefficient is even). -/
theorem exAH_two_mul_C (K : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    2 * aeval (exAE_y K) (exAE_C n) =
      (Nat.centralBinom n : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 n,
        (Nat.choose (2 * n) (n + m) : ℝ) * aeval (exAE_y K) (exAE_q m) := by
  obtain ⟨k, hk⟩ := Nat.two_dvd_centralBinom_of_one_le hn
  have h2 : Nat.centralBinom n / 2 = k := by omega
  rw [exAE_C, h2, hk, map_add, map_sum]
  simp only [map_mul, map_natCast]
  push_cast
  ring

/-- For `K ≥ 0` and `n ≥ 1`, `∫ λ^n dν_K = 2 C_n(y) / 4^n`, `y = e^{-4K}`. -/
theorem exAH_nu_moment_C (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    ∫ t, t ^ n ∂(exAH_nu K) = 2 * aeval (exAE_y K) (exAE_C n) / 4 ^ n := by
  rw [exAH_two_mul_C K n hn, ← exAH_nu_moment K hK n]
  field_simp

/-- **(ons:moment-power) with (ons:moment-poly).** For `K ≥ 0`, `n ≥ 1` and every torus of side
`L ≥ 2n`, `4^n ∫ λ^n dν_{L,K} = 2 C_n(y)`, `y = e^{-4K}`. -/
theorem exAH_moment_poly (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 1 ≤ n)
    (hL : 2 * n ≤ L) :
    (4 : ℝ) ^ n * ∫ t, t ^ n ∂(exAH_nuL L K) = 2 * aeval (exAE_y K) (exAE_C n) := by
  rw [exAH_two_mul_C K n hn, exAH_moment_power L K hK n hL]

/-! ### Weak convergence -/

/-- The folded torus measure `ν_{L,K}` as a probability measure. -/
def exAH_nuLP (L : ℕ) [NeZero L] (K : ℝ) : ProbabilityMeasure ℝ :=
  ⟨exAH_nuL L K, exAH_nuL_isProbabilityMeasure L K⟩

/-- The thermodynamic measure `ν_K`, `K ≥ 0`, as a probability measure. -/
def exAH_nuP (K : ℝ) (hK : 0 ≤ K) : ProbabilityMeasure ℝ :=
  ⟨exAH_nu K, exAH_nu_isProbabilityMeasure K hK⟩

/-- **Weak convergence of the torus measures.** For `K ≥ 0`, along every sequence of sides
`ℓ_j → ∞`, the folded empirical measures `ν_{ℓ_j,K}` of the torus zeros converge weakly to the
thermodynamic measure `ν_K`: the moments are eventually those of `ν_K`. -/
theorem exAH_nu_tendsto_seq (K : ℝ) (hK : 0 ≤ K) (ℓ : ℕ → ℕ) [∀ j, NeZero (ℓ j)]
    (hℓ : Tendsto ℓ atTop atTop) :
    Tendsto (fun j ↦ exAH_nuLP (ℓ j) K) atTop (𝓝 (exAH_nuP K hK)) := by
  refine exAB_weak_convergence atTop _ _
    (Filter.Eventually.of_forall fun j ↦ exAH_nuL_support (ℓ j) K hK) (exAH_nu_support K)
    fun n _ ↦ ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hℓ.eventually_ge_atTop (2 * n)] with j hj
  have h1 := exAH_moment_power (ℓ j) K hK n hj
  have h2 := exAH_nu_moment K hK n
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  exact mul_left_cancel₀ h4 (h2.trans h1.symm)

/-- For `K ≥ 0`, `ν_{L,K} → ν_K` weakly as `L → ∞` along all tori (indexed by `L + 1 ≥ 1`). -/
theorem exAH_nu_tendsto (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun L : ℕ ↦ exAH_nuLP (L + 1) K) atTop (𝓝 (exAH_nuP K hK)) :=
  exAH_nu_tendsto_seq K hK (fun L ↦ L + 1) (tendsto_add_atTop_nat 1)

/-- For `K ≥ 0`, `ν_{L,K} → ν_K` weakly along the even tori `L = 2j + 2` (the paper's
sequence). -/
theorem exAH_nu_tendsto_even (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun j : ℕ ↦ exAH_nuLP (2 * j + 2) K) atTop (𝓝 (exAH_nuP K hK)) :=
  exAH_nu_tendsto_seq K hK (fun j ↦ 2 * j + 2)
    (tendsto_atTop_mono (fun j ↦ show j ≤ 2 * j + 2 by omega) tendsto_id)

/-- Weak convergence in terms of test functions: for `K ≥ 0` and every bounded continuous `f`,
`∫ f dν_{L,K} → ∫ f dν_K`. -/
theorem exAH_nu_tendsto_integral (K : ℝ) (hK : 0 ≤ K) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun L : ℕ ↦ ∫ t, f t ∂(exAH_nuL (L + 1) K)) atTop
      (𝓝 (∫ t, f t ∂(exAH_nu K))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (exAH_nu_tendsto K hK) f

/-- **All subsequential limits agree.** For `K ≥ 0`, a weak limit of the torus measures along
any sequence of sides tending to infinity is `ν_K`. -/
theorem exAH_nu_limit_unique (K : ℝ) (hK : 0 ≤ K) (ℓ : ℕ → ℕ) [∀ j, NeZero (ℓ j)]
    (hℓ : Tendsto ℓ atTop atTop) (ν : ProbabilityMeasure ℝ)
    (h : Tendsto (fun j ↦ exAH_nuLP (ℓ j) K) atTop (𝓝 ν)) : ν = exAH_nuP K hK :=
  tendsto_nhds_unique h (exAH_nu_tendsto_seq K hK ℓ hℓ)

/-- **The moments determine the measure.** For `K ≥ 0`, a probability measure on `[0, 1]` whose
moments of order `n ≥ 1` are `(binom(2n, n) + 2 Σ_{m=1}^n binom(2n, n+m) q_m(y)) / 4^n` is
`ν_K`. -/
theorem exAH_nu_eq_of_moments (K : ℝ) (hK : 0 ≤ K) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (hmom : ∀ n : ℕ, 1 ≤ n → (4 : ℝ) ^ n * ∫ t, t ^ n ∂ν =
      (Nat.centralBinom n : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 n,
        (Nat.choose (2 * n) (n + m) : ℝ) * aeval (exAE_y K) (exAE_q m)) :
    ν = exAH_nu K := by
  have := exAH_nu_isProbabilityMeasure K hK
  refine exAB_determinacy ν (exAH_nu K) hν (exAH_nu_support K) fun n hn ↦ ?_
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  exact mul_left_cancel₀ h4 ((hmom n hn).trans (exAH_nu_moment K hK n).symm)

end

end Ising3D
