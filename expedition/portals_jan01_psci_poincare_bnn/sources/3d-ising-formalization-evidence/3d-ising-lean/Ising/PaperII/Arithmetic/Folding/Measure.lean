import Ising.PaperII.MagneticField.Response.Response
import Ising.PaperII.Moments.Tori.Weak

/-!
# Stage P2S, part 1: the weak limit that defines `ν_{V,y}`

Paper II, `sections/05-zero-field.tex`, lines 205-220 (eq:moment-measure), and
`sections/07-yang-lee.tex`, lines 129-138; problem 1 of the audit of the main text.

The paper fixes the torus and `y` and considers the distributions of `λ = cos²(θ/2)` under the
probability measures `p_ρ(θ) dθ/(2π)`, `0 < ρ < 1`. "Along a sequence `ρ ↑ 1` they converge weakly
to a probability measure `ν_{V,y}`"; its moments are the `m_{V,n}(y)`, and "these moments determine
`ν_{V,y}` uniquely". Section 7 then identifies the limit with the folded counting measure of the
Lee-Yang zeros, `ν_{V,y} = V⁻¹ Σ_j δ_{λ_j}`.

The library *defines* its folded empirical measure `exAH_nuL L K` from the zeros. Here the weak
limit is constructed as in section 5, and the sentence of section 7 is a theorem about it.

* `p2S_lambdaMeasure L K ρ`: the distribution of `λ = cos²(θ/2)` under stage H's
  `p2H_rhoMeasure L K ρ` (that is `p_ρ(θ) dθ/(2π)`); `p2S_lambda_probability`: it is a probability
  measure carried by `[0, 1]` with the moments (eq:fourier-moment). `p2S_lambdaP` is the same
  measure as an element of `ProbabilityMeasure ℝ`, for `ρ ∈ [0, 1)`.
* `p2S_weak_limit`: convergence of the integrals of every continuous function as `ρ ↑ 1`;
  `p2S_weak_limit_probability`, `p2S_weak_limit_seq`: the same in the topology of weak convergence,
  for `ρ ↑ 1` and along sequences.
* `p2S_moment_measure`: the whole passage (existence of the weak limit, support, moments,
  uniqueness from the moments).
* `p2S_limit_eq_zeros`: every weak limit along a sequence `ρ ↑ 1` is the folded normalized counting
  measure of the Lee-Yang zeros.

As in the rest of the campaign `y = e^{-4K} = exAE_y K`, `K ≥ 0`, so that `0 < y ≤ 1`, and
`V = L³`; nothing is assumed on `L ≥ 1`.
-/

open Polynomial MeasureTheory Filter Topology
open scoped ENNReal

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The distribution of `λ = cos²(θ/2)` -/

/-- The distribution of `λ = cos²(θ/2)` under `p_ρ(θ) dθ/(2π)` (`05`, lines 164-172 and 205): the
image of stage H's measure `p2H_rhoMeasure L K ρ` under `θ ↦ cos²(θ/2)`. -/
def p2S_lambdaMeasure (L : ℕ) [NeZero L] (K ρ : ℝ) : Measure ℝ :=
  (p2H_rhoMeasure L K ρ).map fun θ ↦ Real.cos (θ / 2) ^ 2

/-- The map `θ ↦ cos²(θ/2)` is continuous. -/
theorem p2S_lambda_continuous : Continuous fun θ : ℝ ↦ Real.cos (θ / 2) ^ 2 := by
  fun_prop

/-- **`05`, lines 163-205.** For `0 < y ≤ 1` and `0 ≤ ρ < 1` the distribution of `λ = cos²(θ/2)` is
a probability measure on the compact interval `[0, 1]`; integrals against it are integrals against
`p_ρ(θ) dθ/(2π)`; and its `n`-th moment is the right side of (eq:fourier-moment), a polynomial
in `ρ`. -/
theorem p2S_lambda_probability (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (ρ : ℝ) (h0 : 0 ≤ ρ)
    (h1 : ρ < 1) :
    IsProbabilityMeasure (p2S_lambdaMeasure L K ρ) ∧
      p2S_lambdaMeasure L K ρ (Set.Icc 0 1)ᶜ = 0 ∧
      (∀ f : ℝ → ℝ, Continuous f → ∫ l, f l ∂(p2S_lambdaMeasure L K ρ) =
        ∫ θ, f (Real.cos (θ / 2) ^ 2) ∂(p2H_rhoMeasure L K ρ)) ∧
      ∀ n : ℕ, ∫ l, l ^ n ∂(p2S_lambdaMeasure L K ρ) =
        1 / 4 ^ n * ((Nat.centralBinom n : ℝ) - 2 / (L : ℝ) ^ 3 * ∑ m ∈ Finset.Icc 1 n,
          ((2 * n).choose (n + m) : ℝ) * ρ ^ m * p2H_HR L K m) := by
  obtain ⟨-, -, hP, hint⟩ := p2H_rho_probability L K hK ρ h0 h1
  have hm : AEMeasurable (fun θ : ℝ ↦ Real.cos (θ / 2) ^ 2) (p2H_rhoMeasure L K ρ) :=
    p2S_lambda_continuous.aemeasurable
  have hI : ∀ f : ℝ → ℝ, Continuous f → ∫ l, f l ∂(p2S_lambdaMeasure L K ρ) =
      ∫ θ, f (Real.cos (θ / 2) ^ 2) ∂(p2H_rhoMeasure L K ρ) := fun f hf ↦
    integral_map hm hf.aestronglyMeasurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm).2 hP, ?_, hI, fun n ↦ ?_⟩
  · rw [p2S_lambdaMeasure, Measure.map_apply p2S_lambda_continuous.measurable
      measurableSet_Icc.compl]
    convert measure_empty (μ := p2H_rhoMeasure L K ρ)
    ext θ
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    exact ⟨sq_nonneg _, Real.cos_sq_le_one _⟩
  · rw [hI _ (continuous_pow n), hint, ← p2H_fourier_moment L K hK ρ h0 h1 n]
    simp only [pow_mul]

/-- The right side of (eq:fourier-moment) is a polynomial in `ρ`, and its limit as `ρ → 1` is
`m_{V,n}(y)` (`05`, lines 187-189). -/
theorem p2S_moment_tendsto (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    Tendsto (fun ρ : ℝ ↦ 1 / 4 ^ n * ((Nat.centralBinom n : ℝ) -
        2 / (L : ℝ) ^ 3 * ∑ m ∈ Finset.Icc 1 n,
          ((2 * n).choose (n + m) : ℝ) * ρ ^ m * p2H_HR L K m)) (𝓝 1) (𝓝 (p2E_mom L K n)) := by
  have hcont : Continuous fun ρ : ℝ ↦ 1 / 4 ^ n * ((Nat.centralBinom n : ℝ) -
      2 / (L : ℝ) ^ 3 * ∑ m ∈ Finset.Icc 1 n,
        ((2 * n).choose (n + m) : ℝ) * ρ ^ m * p2H_HR L K m) := by
    fun_prop
  have h1 := hcont.tendsto 1
  have h2 := p2H_fourier_moment_limit L K hK n
  have h3 := tendsto_nhds_unique (h2.congr' ?_) (h1.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)))
  · rw [h3]
    exact h1
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
    exact p2H_fourier_moment L K hK ρ hρ.1.le hρ.2 n

/-- The distribution of `λ` for `ρ ∈ [0, 1)` as an element of `ProbabilityMeasure ℝ`, the space of
probability measures with the topology of weak convergence. -/
def p2S_lambdaP (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (ρ : Set.Ico (0 : ℝ) 1) :
    ProbabilityMeasure ℝ :=
  ⟨p2S_lambdaMeasure L K ρ, (p2S_lambda_probability L K hK ρ ρ.2.1 ρ.2.2).1⟩

/-! ### The weak limit -/

/-- **`05`, lines 209-210, weak convergence.** As `ρ ↑ 1` the distributions of `λ` converge weakly,
in `ProbabilityMeasure ℝ`, to the library's `exAH_nuL L K`. The filter is "`ρ → 1` in `[0, 1)`". -/
theorem p2S_weak_limit_probability (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (p2S_lambdaP L K hK) (comap Subtype.val (𝓝 (1 : ℝ))) (𝓝 (exAH_nuLP L K)) := by
  have hsupp : ∀ ρ : Set.Ico (0 : ℝ) 1, (p2S_lambdaP L K hK ρ : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 :=
    fun ρ ↦ (p2S_lambda_probability L K hK ρ ρ.2.1 ρ.2.2).2.1
  refine exAB_weak_convergence _ _ _ (Eventually.of_forall hsupp) (exAH_nuL_support L K hK)
    fun n _ ↦ ?_
  change Tendsto (fun ρ : Set.Ico (0 : ℝ) 1 ↦ ∫ l, l ^ n ∂(p2S_lambdaMeasure L K ρ)) _
    (𝓝 (exAB_moment (exAH_nuL L K) n))
  rw [← p2E_mom_eq_moment]
  have h := p2S_moment_tendsto L K hK n
  refine (h.comp (tendsto_comap (f := (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ)))).congr fun ρ ↦ ?_
  exact ((p2S_lambda_probability L K hK ρ ρ.2.1 ρ.2.2).2.2.2 n).symm

/-- The weak limit along an arbitrary sequence `ρ_k ↑ 1`, the form in which the paper states it
(`05`, line 209). -/
theorem p2S_weak_limit_seq (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (ρ : ℕ → Set.Ico (0 : ℝ) 1)
    (hρ : Tendsto (fun k ↦ (ρ k : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun k ↦ p2S_lambdaP L K hK (ρ k)) atTop (𝓝 (exAH_nuLP L K)) := by
  exact (p2S_weak_limit_probability L K hK).comp (tendsto_comap_iff.2 hρ)

/-- **`05`, lines 209-213, in terms of integrals** (statement A of the audit). For every torus,
every `0 < y ≤ 1` and every continuous `f`,
`∫ f(cos²(θ/2)) p_ρ(θ) dθ/(2π) → ∫ f dν_{V,y}` as `ρ ↑ 1`. The function `f` need not be bounded,
since all the measures are carried by `[0, 1]`. -/
theorem p2S_weak_limit (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun ρ : ℝ ↦ ∫ θ, f (Real.cos (θ / 2) ^ 2) ∂(p2H_rhoMeasure L K ρ)) (𝓝[<] 1)
      (𝓝 (∫ l, f l ∂(exAH_nuL L K))) := by
  -- on `[0, 1]` the function `f` agrees with a bounded continuous function
  have hc : Continuous fun l : ℝ ↦ f (max 0 (min l 1)) := by fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Set.Icc (0 : ℝ) 1))
  have hmem : ∀ l : ℝ, max 0 (min l 1) ∈ Set.Icc (0 : ℝ) 1 := fun l ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  let g : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun l : ℝ ↦ f (max 0 (min l 1))) hc C
      fun l ↦ hC _ (hmem l)
  have hg : ∀ l ∈ Set.Icc (0 : ℝ) 1, g l = f l := fun l hl ↦ by
    change f (max 0 (min l 1)) = f l
    rw [min_eq_left hl.2, max_eq_right hl.1]
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (p2S_weak_limit_probability L K hK)) g
  have hR : ∫ l, g l ∂(exAH_nuLP L K : Measure ℝ) = ∫ l, f l ∂(exAH_nuL L K) :=
    integral_congr_ae ((exAB_ae_mem _ (exAH_nuL_support L K hK)).mono hg)
  rw [hR, Metric.tendsto_nhds] at hlim
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s, hs, hsub⟩ := mem_comap.1 (hlim ε hε)
  filter_upwards [nhdsWithin_le_nhds hs, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)]
    with ρ hρs hρ
  have h1 := hsub (show (⟨ρ, hρ.1.le, hρ.2⟩ : Set.Ico (0 : ℝ) 1) ∈ Subtype.val ⁻¹' s from hρs)
  have hL : ∫ l, g l ∂(p2S_lambdaP L K hK ⟨ρ, hρ.1.le, hρ.2⟩ : Measure ℝ) =
      ∫ θ, f (Real.cos (θ / 2) ^ 2) ∂(p2H_rhoMeasure L K ρ) := by
    obtain ⟨-, hsupp, hI, -⟩ := p2S_lambda_probability L K hK ρ hρ.1.le hρ.2
    rw [← hI f hf]
    exact integral_congr_ae ((exAB_ae_mem _ hsupp).mono hg)
  rw [← hL]
  exact h1

/-- **(eq:moment-measure) with its sentence** (`05`, lines 205-216). Fix the torus and
`0 < y ≤ 1`, `y = e^{-4K}`. There is a probability measure `ν_{V,y}` such that
1. the distributions of `λ = cos²(θ/2)` converge weakly to it as `ρ ↑ 1`, and along every sequence
   `ρ_k ↑ 1` it is the only weak limit;
2. it is carried by `[0, 1]`;
3. `m_{V,n}(y) = ∫ λ^n dν_{V,y}(λ)` for every `n ≥ 0`, where `m_{V,n}(y)` is the limit of the
   polynomial on the right of (eq:fourier-moment) as `ρ ↑ 1`;
4. these moments determine it: a probability measure on `[0, 1]` with the moments `m_{V,n}(y)`,
   `n ≥ 1`, equals `ν_{V,y}`. -/
theorem p2S_moment_measure (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    ∃ ν : ProbabilityMeasure ℝ,
      (Tendsto (p2S_lambdaP L K hK) (comap Subtype.val (𝓝 (1 : ℝ))) (𝓝 ν) ∧
        ∀ ρ : ℕ → Set.Ico (0 : ℝ) 1, Tendsto (fun k ↦ (ρ k : ℝ)) atTop (𝓝 1) →
          Tendsto (fun k ↦ p2S_lambdaP L K hK (ρ k)) atTop (𝓝 ν) ∧
          ∀ ν' : ProbabilityMeasure ℝ,
            Tendsto (fun k ↦ p2S_lambdaP L K hK (ρ k)) atTop (𝓝 ν') → ν' = ν) ∧
      (ν : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 ∧
      (∀ n : ℕ,
        Tendsto (fun ρ : ℝ ↦ 1 / 4 ^ n * ((Nat.centralBinom n : ℝ) -
            2 / (L : ℝ) ^ 3 * ∑ m ∈ Finset.Icc 1 n,
              ((2 * n).choose (n + m) : ℝ) * ρ ^ m * p2H_HR L K m)) (𝓝[<] 1)
          (𝓝 (p2E_mom L K n)) ∧
        p2E_mom L K n = ∫ l, l ^ n ∂(ν : Measure ℝ)) ∧
      ∀ μ : Measure ℝ, IsProbabilityMeasure μ → μ (Set.Icc 0 1)ᶜ = 0 →
        (∀ n : ℕ, 1 ≤ n → ∫ l, l ^ n ∂μ = p2E_mom L K n) → μ = ν := by
  refine ⟨exAH_nuLP L K, ⟨p2S_weak_limit_probability L K hK, fun ρ hρ ↦
    ⟨p2S_weak_limit_seq L K hK ρ hρ, fun ν' hν' ↦
      tendsto_nhds_unique hν' (p2S_weak_limit_seq L K hK ρ hρ)⟩⟩,
    exAH_nuL_support L K hK, fun n ↦ ⟨p2S_moment_tendsto L K hK n |>.mono_left nhdsWithin_le_nhds,
      p2E_mom_eq_integral L K n⟩, fun μ hμ hs hm ↦ ?_⟩
  have := exAH_nuL_isProbabilityMeasure L K
  exact exAB_determinacy μ (exAH_nuL L K) hs (exAH_nuL_support L K hK) fun n hn ↦
    (hm n hn).trans (p2E_mom_eq_integral L K n)

/-! ### The identification with the folded zeros (section 7) -/

/-- The normalized counting measure `V⁻¹ Σ_j δ_{r_j}` of the Lee-Yang zeros `r_j` in the complex
fugacity plane, counted with multiplicity (`07`, line 129). -/
def p2S_zeroMeasure (L : ℕ) [NeZero L] (K : ℝ) : Measure ℂ :=
  ((L : ℝ≥0∞) ^ 3)⁻¹ • ((exAH_zeros L K).map fun r ↦ Measure.dirac r).sum

/-- **`07`, lines 129-131**: the image of the normalized counting measure of the Lee-Yang zeros
under the folding map (eq:folded-measure) is `V⁻¹ Σ_j δ_{λ_j}`. -/
theorem p2S_zeroMeasure_map (L : ℕ) [NeZero L] (K : ℝ) :
    (p2S_zeroMeasure L K).map exAH_fold =
      ((L : ℝ≥0∞) ^ 3)⁻¹ • ((exAH_zeros L K).map fun r ↦ Measure.dirac (exAH_fold r)).sum := by
  have hmeas : Measurable exAH_fold := by
    unfold exAH_fold
    fun_prop
  rw [p2S_zeroMeasure, Measure.map_smul (hf := hmeas.aemeasurable)]
  congr 1
  generalize exAH_zeros L K = s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [Measure.map_add _ _ hmeas, ih, Measure.map_dirac' hmeas]

/-- **`07`, lines 129-138.** "By (eq:moment-trace) this measure has the same moments as
`ν_{V,y}` [...]. Uniqueness on `[0, 1]` gives `ν_{V,y} = V⁻¹ Σ_j δ_{λ_j}`." Here `ν` is any weak
limit of the distributions of `λ` along a sequence `ρ_k ↑ 1`, as in section 5, so the identity is
a theorem about the limit and not the definition of `ν_{V,y}`; `λ_j = cos²(θ_j/2)` with
`θ_j = arg r_j`. The second clause is the equality of the moments, the third the remark that at
`y = 1` (`K = 0`) both measures are the point mass at zero. -/
theorem p2S_limit_eq_zeros (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (ρ : ℕ → Set.Ico (0 : ℝ) 1)
    (hρ : Tendsto (fun k ↦ (ρ k : ℝ)) atTop (𝓝 1)) (ν : ProbabilityMeasure ℝ)
    (hν : Tendsto (fun k ↦ p2S_lambdaP L K hK (ρ k)) atTop (𝓝 ν)) :
    (ν : Measure ℝ) = ((L : ℝ≥0∞) ^ 3)⁻¹ •
        ((exAH_zeros L K).map fun r ↦ Measure.dirac (Real.cos (r.arg / 2) ^ 2)).sum ∧
      (ν : Measure ℝ) = (p2S_zeroMeasure L K).map exAH_fold ∧
      (∀ n : ℕ, ∫ l, l ^ n ∂(ν : Measure ℝ) =
        ((exAH_zeros L K).map fun r ↦ (Real.cos (r.arg / 2) ^ 2) ^ n).sum / (L : ℝ) ^ 3) ∧
      (K = 0 → (ν : Measure ℝ) = Measure.dirac 0) := by
  have hν1 : ν = exAH_nuLP L K := tendsto_nhds_unique hν (p2S_weak_limit_seq L K hK ρ hρ)
  have hν2 : (ν : Measure ℝ) = exAH_nuL L K := by
    rw [hν1]
    rfl
  have hfold : ∀ r ∈ exAH_zeros L K, exAH_fold r = Real.cos (r.arg / 2) ^ 2 := fun r hr ↦
    (p2E_folded_zeros L K hK r hr).1
  refine ⟨?_, ?_, fun n ↦ ?_, fun h0 ↦ ?_⟩
  · rw [hν2, exAH_nuL]
    congr 2
    exact Multiset.map_congr rfl fun r hr ↦ by rw [hfold r hr]
  · rw [hν2, p2S_zeroMeasure_map]
    rfl
  · rw [hν2, ← p2E_mom_eq_integral, p2E_mom]
    congr 2
    exact Multiset.map_congr rfl fun r hr ↦ by rw [hfold r hr]
  · subst h0
    rw [hν2]
    have := exAH_nuL_isProbabilityMeasure L 0
    refine exAB_eq_dirac_zero _ (exAH_nuL_support L 0 le_rfl) ?_
    rw [← p2E_mom_eq_moment, p2E_mom_zero_coupling L 1 le_rfl]

end

end Ising3D
