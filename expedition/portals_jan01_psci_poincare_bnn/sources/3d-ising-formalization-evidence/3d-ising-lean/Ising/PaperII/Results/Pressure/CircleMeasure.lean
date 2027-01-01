import Ising.PaperII.Results.Definitions.Model
import Ising.PaperII.Results.Definitions.Anisotropy
import Ising.PaperII.Results.Pressure.FieldSeriesAndRemainder
import Ising.PaperII.Results.Pressure.IntervalUniqueness
import Ising.PaperII.Results.CriticalPhenomena.MomentEdge
import Ising.PaperII.MagneticField.Response.Circle
import Ising.PaperII.Moments.Tori.FieldPressure
import Ising.PaperII.Moments.Thermodynamics.Tail
import Ising.PaperII.MagneticField.Correlations.Main

/-!
# Paper II, revision ca0b15f7, part A

Theorems: lee_yang_circle_measure, circle_measure_pressure.

The statements are word for word the challenge theorems of
`IsingGaloisPressure/Challenge.lean`.

The helper lemmas `chRCaA_aux_*` push the library's Lee–Yang measure `exAH_mu` forward to `ℂ` and
transport C11, C38 and C102 through the fold `z ↦ |1 + z|²/4`.
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory Asymptotics
open scoped PowerSeries

noncomputable section

namespace IsingGalois

/-! ### Helpers: the circle measure `μ_y` and the fold `z ↦ |1 + z|²/4` -/

/-- The circle measure `μ_y`: the library's Lee–Yang measure `exAH_mu K`, `K = -¼ log y`, as a
measure on `ℂ`. -/
def chRCaA_aux_mu (y : ℝ) : Measure ℂ :=
  (Ising3D.exAH_mu (Ising3D.p2F_K y)).map fun z : Circle ↦ (z : ℂ)

/-- The inclusion of the circle in `ℂ` is measurable. -/
theorem chRCaA_aux_coe_measurable : Measurable fun z : Circle ↦ (z : ℂ) :=
  (by fun_prop : Continuous fun z : Circle ↦ (z : ℂ)).measurable

/-- The fold `z ↦ |1 + z|²/4` is continuous. -/
theorem chRCaA_aux_fold_continuous : Continuous fun z : ℂ ↦ ‖1 + z‖ ^ 2 / 4 := by
  fun_prop

/-- On the unit circle `|1 + z|²/4 = (1 + Re z)/2`, the library's fold. -/
theorem chRCaA_aux_fold_eq (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1 + z‖ ^ 2 / 4 = Ising3D.exAH_fold z := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    have h := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at h
    linarith
  rw [Complex.sq_norm, Complex.normSq_apply, Ising3D.exAH_fold]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
  linear_combination h1 / 4

/-- On the unit circle `|z - 1|² = 4 (1 - |1 + z|²/4)`. -/
theorem chRCaA_aux_norm_sub_one (z : ℂ) (hz : ‖z‖ = 1) :
    ‖z - 1‖ ^ 2 = 4 * (1 - ‖1 + z‖ ^ 2 / 4) := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    have h := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at h
    linarith
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, Complex.sub_re,
    Complex.sub_im]
  linear_combination 2 * h1

/-- For `0 < y ≤ 1`, `μ_y` is a probability measure. -/
theorem chRCaA_aux_mu_prob (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    IsProbabilityMeasure (chRCaA_aux_mu y) := by
  have := (Ising3D.exAH_mu_spec _ (Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩)).1
  exact (Measure.isProbabilityMeasure_map_iff chRCaA_aux_coe_measurable.aemeasurable).2 this

/-- `μ_y` is carried by the unit circle. -/
theorem chRCaA_aux_mu_sphere (y : ℝ) : chRCaA_aux_mu y (sphere (0 : ℂ) 1)ᶜ = 0 := by
  rw [chRCaA_aux_mu, Measure.map_apply chRCaA_aux_coe_measurable
    isClosed_sphere.measurableSet.compl]
  have h : (fun z : Circle ↦ (z : ℂ)) ⁻¹' (sphere (0 : ℂ) 1)ᶜ = ∅ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_compl_iff, mem_sphere_zero_iff_norm,
      Set.mem_empty_iff_false, iff_false, not_not]
    exact Circle.norm_coe z
  rw [h, measure_empty]

/-- The image of `μ_y` under `z ↦ |1 + z|²/4` is the folded measure `ν_y` of the library. -/
theorem chRCaA_aux_mu_map (y : ℝ) :
    (chRCaA_aux_mu y).map (fun z : ℂ ↦ ‖1 + z‖ ^ 2 / 4) =
      Ising3D.exAH_nu (Ising3D.p2F_K y) := by
  rw [chRCaA_aux_mu, Measure.map_map chRCaA_aux_fold_continuous.measurable
    chRCaA_aux_coe_measurable, Ising3D.exAH_nu]
  congr 1
  funext z
  rw [Function.comp_apply, chRCaA_aux_fold_eq _ (Circle.norm_coe z), Ising3D.exAH_fold]

/-- A continuous function is integrable for a finite measure carried by the unit circle. -/
theorem chRCaA_aux_integrable (μ' : Measure ℂ) [IsFiniteMeasure μ']
    (hμ' : μ' (sphere (0 : ℂ) 1)ᶜ = 0) (φ : ℂ → ℂ) (hφ : Continuous φ) : Integrable φ μ' := by
  have h : μ'.restrict (sphere (0 : ℂ) 1) = μ' := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hμ')
  rw [← h]
  exact hφ.continuousOn.integrableOn_compact (isCompact_sphere 0 1)

/-- For `0 < y ≤ 1` and continuous `φ`, `∫ φ dμ_y = ∫ (φ(e^{2i arccos √λ}) + φ(e^{-2i arccos √λ}))/2
dν_y(λ)`. -/
theorem chRCaA_aux_mu_integral (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (φ : ℂ → ℂ)
    (hφ : Continuous φ) :
    ∫ z, φ z ∂(chRCaA_aux_mu y) =
      ∫ l, Ising3D.p2H_unfold φ l ∂(Ising3D.exAH_nu (Ising3D.p2F_K y)) := by
  rw [chRCaA_aux_mu, integral_map chRCaA_aux_coe_measurable.aemeasurable
    hφ.aestronglyMeasurable,
    (Ising3D.p2H_circle_weak _ (Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩) φ hφ.continuousOn).1,
    Ising3D.p2H_nu_restrict]

/-- For `0 < y ≤ 1` the normalized counting measures of the zeros of `Q_V(·, y)` converge weakly
to `μ_y`. -/
theorem chRCaA_aux_mu_tendsto (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (φ : ℂ → ℂ)
    (hφ : Continuous φ) :
    Tendsto (fun L : ℕ ↦ (((L + 1 : ℕ) : ℂ) ^ 3)⁻¹ *
      (((QV (L + 1)).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).roots.map φ).sum)
      atTop (𝓝 (∫ z, φ z ∂(chRCaA_aux_mu y))) := by
  have h := (Ising3D.p2H_circle_weak _ (Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩) φ
    hφ.continuousOn).2
  rw [chRCaA_aux_mu, integral_map chRCaA_aux_coe_measurable.aemeasurable
    hφ.aestronglyMeasurable]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with L hL
  rw [chP_aux_roots_eq (L + 1) (by omega) y hy0, div_eq_inv_mul]

/-- For a conjugation-invariant probability measure `μ'` on the circle and continuous `φ`,
`∫ φ dμ' = ∫ (φ(e^{2i arccos √λ}) + φ(e^{-2i arccos √λ}))/2 dν'(λ)`, `ν'` the image of `μ'` under
`z ↦ |1 + z|²/4`. -/
theorem chRCaA_aux_integral_conj (μ' : Measure ℂ) [IsProbabilityMeasure μ']
    (hμ' : μ' (sphere (0 : ℂ) 1)ᶜ = 0) (hconj : μ'.map (starRingEnd ℂ) = μ') (φ : ℂ → ℂ)
    (hφ : Continuous φ) :
    ∫ z, φ z ∂μ' =
      ∫ l, Ising3D.p2H_unfold φ l ∂(μ'.map fun z : ℂ ↦ ‖1 + z‖ ^ 2 / 4) := by
  have hc : ∫ z, φ (starRingEnd ℂ z) ∂μ' = ∫ z, φ z ∂μ' := by
    conv_rhs => rw [← hconj]
    rw [integral_map Complex.continuous_conj.measurable.aemeasurable hφ.aestronglyMeasurable]
  have hu := (Ising3D.p2H_unfold_continuous φ hφ.continuousOn).1
  rw [integral_map chRCaA_aux_fold_continuous.measurable.aemeasurable hu.aestronglyMeasurable]
  have hae : ∀ᵐ z ∂μ', z ∈ sphere (0 : ℂ) 1 := ae_iff.2 hμ'
  have h2 : ∫ z, Ising3D.p2H_unfold φ (‖1 + z‖ ^ 2 / 4) ∂μ' =
      ∫ z, (φ z + φ (starRingEnd ℂ z)) / 2 ∂μ' := by
    refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    change Ising3D.p2H_unfold φ (‖1 + z‖ ^ 2 / 4) = (φ z + φ (starRingEnd ℂ z)) / 2
    rw [chRCaA_aux_fold_eq z hz1, Ising3D.p2H_unfold_fold φ z hz1]
  rw [h2, integral_div, integral_add (chRCaA_aux_integrable μ' hμ' φ hφ)
    (chRCaA_aux_integrable μ' hμ' (fun z ↦ φ (starRingEnd ℂ z))
      (hφ.comp Complex.continuous_conj)), hc]
  ring

/-- A probability measure on the circle whose `λ`-moments are `m_n(y)` has the folded image
`ν_y`. -/
theorem chRCaA_aux_map_eq_nu (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (μ' : Measure ℂ)
    [IsProbabilityMeasure μ'] (hμ' : μ' (sphere (0 : ℂ) 1)ᶜ = 0)
    (hmom : ∀ n : ℕ, 1 ≤ n → ∫ z, (‖1 + z‖ ^ 2 / 4) ^ n ∂μ' = moment n y) :
    μ'.map (fun z : ℂ ↦ ‖1 + z‖ ^ 2 / 4) = Ising3D.exAH_nu (Ising3D.p2F_K y) := by
  have hg := chRCaA_aux_fold_continuous.measurable
  have hK := Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩
  have hP : IsProbabilityMeasure (μ'.map fun z : ℂ ↦ ‖1 + z‖ ^ 2 / 4) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have hS : (μ'.map fun z : ℂ ↦ ‖1 + z‖ ^ 2 / 4) (Set.Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply hg measurableSet_Icc.compl]
    refine measure_mono_null ?_ hμ'
    intro z hz hs
    apply hz
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hs
    change ‖1 + z‖ ^ 2 / 4 ∈ Set.Icc 0 1
    rw [chRCaA_aux_fold_eq z hz1]
    exact Ising3D.exAH_fold_mem_Icc z hz1
  refine (Ising3D.exAH_main_J43 _ hK).2.2.2.2 _ hS fun n hn ↦ ?_
  rw [integral_map hg.aemeasurable (continuous_pow n).aestronglyMeasurable, hmom n hn,
    chP_aux_moment_C n hn y hy0]

/-- Two finite measures on `ℂ` with the same integrals of continuous functions are equal. -/
theorem chRCaA_aux_eq_of_integral (μ₁ μ₂ : Measure ℂ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ φ : ℂ → ℂ, Continuous φ → ∫ z, φ z ∂μ₁ = ∫ z, φ z ∂μ₂) : μ₁ = μ₂ := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have h1 := h (fun z ↦ (f z : ℂ)) (Complex.continuous_ofReal.comp f.continuous)
  rw [integral_complex_ofReal, integral_complex_ofReal] at h1
  exact_mod_cast h1

/-- For `0 < y ≤ 1`, `μ_y` is the only conjugation-invariant probability measure on the circle
whose `λ`-moments are `m_n(y)`. -/
theorem chRCaA_aux_unique (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (μ' : Measure ℂ)
    [IsProbabilityMeasure μ'] (hμ' : μ' (sphere (0 : ℂ) 1)ᶜ = 0)
    (hconj : μ'.map (starRingEnd ℂ) = μ')
    (hmom : ∀ n : ℕ, 1 ≤ n → ∫ z, (‖1 + z‖ ^ 2 / 4) ^ n ∂μ' = moment n y) :
    μ' = chRCaA_aux_mu y := by
  have := chRCaA_aux_mu_prob y hy0 hy1
  refine chRCaA_aux_eq_of_integral _ _ fun φ hφ ↦ ?_
  rw [chRCaA_aux_integral_conj μ' hμ' hconj φ hφ, chRCaA_aux_map_eq_nu y hy0 hy1 μ' hμ' hmom,
    chRCaA_aux_mu_integral y hy0 hy1 φ hφ]

/-- For a measure carried by the unit circle, `t = 1` is in its support exactly when `λ = 1` is in
the support of its image under `z ↦ |1 + z|²/4`. -/
theorem chRCaA_aux_support_iff (μ' : Measure ℂ) (hμ' : μ' (sphere (0 : ℂ) 1)ᶜ = 0) :
    (1 : ℂ) ∈ μ'.support ↔ (1 : ℝ) ∈ (μ'.map fun z : ℂ ↦ ‖1 + z‖ ^ 2 / 4).support := by
  have hgc := chRCaA_aux_fold_continuous
  rw [Measure.mem_support_iff_forall, Measure.mem_support_iff_forall]
  constructor
  · intro h U hU
    have h1 : (fun z : ℂ ↦ ‖1 + z‖ ^ 2 / 4) ⁻¹' U ∈ 𝓝 (1 : ℂ) := by
      refine hgc.continuousAt.preimage_mem_nhds ?_
      norm_num
      exact hU
    exact (h _ h1).trans_le (Measure.le_map_apply hgc.measurable.aemeasurable U)
  · intro h V hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
    have hU : Set.Ioi (1 - ε ^ 2 / 4) ∈ 𝓝 (1 : ℝ) := Ioi_mem_nhds (by nlinarith)
    have h1 := h _ hU
    rw [Measure.map_apply hgc.measurable measurableSet_Ioi] at h1
    refine h1.trans_le (measure_mono_ae ?_)
    filter_upwards [ae_iff.2 hμ'] with z hz hzU
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have h2 := chRCaA_aux_norm_sub_one z hz1
    have h3 : 1 - ε ^ 2 / 4 < ‖1 + z‖ ^ 2 / 4 := hzU
    refine hball ?_
    rw [mem_ball, Complex.dist_eq]
    nlinarith [norm_nonneg (z - 1)]

/-- For `0 ≤ K` and real `h`, `λ ↦ log(1 - λ sech² h)` is `ν_K`-integrable. -/
theorem chRCaA_aux_log_integrable (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    Integrable (fun t : ℝ ↦ Real.log (1 - t / Real.cosh h ^ 2)) (Ising3D.exAH_nu K) := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp only [Real.cosh_zero, one_pow, div_one]
    exact (Ising3D.exAG_log_expansion K hK).1
  · have := Ising3D.exAH_nu_isProbabilityMeasure K hK
    rw [← Ising3D.p2H_nu_restrict]
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    have hc : 1 < Real.cosh h ^ 2 := one_lt_pow₀ (Real.one_lt_cosh.2 hh) two_ne_zero
    refine ContinuousOn.log (by fun_prop) fun t ht ↦ ?_
    exact (sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith [ht.2]))).ne'

/-- **C112 (section 7.2, 07:112-117 and 07:136-166; 08:131-133: the limiting distribution of the
Lee–Yang zeros on the unit circle).** Fix `0 < y ≤ 1` and let `μ_{V,y} = V⁻¹ Σ_j δ_{r_j}` be the
normalized counting measure of the zeros `r_j` of `Q_V(t, y)`, with multiplicity. Then: 1. "the
resulting probability measure on the unit circle has a weak limit": there is a probability measure
`μ_y` on the unit circle with `V⁻¹ Σ_j φ(r_j) → ∫ φ dμ_y` for every continuous `φ`; 2. (07:152-161)
`∫ φ dμ_y = ∫_{[0,1]} (φ(e^{2i arccos √λ}) + φ(e^{-2i arccos √λ}))/2 dν_y(λ)`, where `ν_y` is any
(hence the unique, C11) probability measure on `[0, 1]` with the moments `m_n(y) = 2 ξ₀^n B_n(y)`;
3. "the values `B_n(y)` determine `μ_y`" (07:164-165): `μ_y` is the only probability measure on the
circle that is invariant under conjugation (as `μ_{V,y}` is, 07:152 and 07:162) and whose image
under `t ↦ λ = |1 + t|²/4` (07:137-139) has the moments `m_n(y)`, `n ≥ 1`; 4. (07:141-142) at `y =
1`, `μ_y = δ_{-1}`; 5. (08:131-133) "`t = 1` belongs to the support of the limiting distribution
`μ_y` of Lee–Yang zeros precisely for `T ≤ T_c`". The test functions are continuous on `ℂ`; by
Tietze this is the same as continuous on the circle. C11 states clauses 1 and 3 for the folded
measure `ν_y` on `[0, 1]` and C102 the support clause for `ν_y`; this theorem transports them to the
circle. -/
theorem lee_yang_circle_measure (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ μ (sphere (0 : ℂ) 1)ᶜ = 0 ∧
      (∀ φ : ℂ → ℂ, Continuous φ →
        Tendsto (fun L : ℕ ↦ (((L + 1 : ℕ) : ℂ) ^ 3)⁻¹ *
          (((QV (L + 1)).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).roots.map φ).sum)
          atTop (𝓝 (∫ z, φ z ∂μ))) ∧
      (∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν (Set.Icc 0 1)ᶜ = 0 →
        (∀ n : ℕ, 1 ≤ n → ∫ x, x ^ n ∂ν = moment n y) →
        ∀ φ : ℂ → ℂ, Continuous φ →
          ∫ z, φ z ∂μ =
            ∫ l, (φ (Complex.exp (2 * Complex.I * (Real.arccos (Real.sqrt l) : ℂ))) +
              φ (Complex.exp (-2 * Complex.I * (Real.arccos (Real.sqrt l) : ℂ)))) / 2 ∂ν) ∧
      (∀ μ' : Measure ℂ, IsProbabilityMeasure μ' → μ' (sphere (0 : ℂ) 1)ᶜ = 0 →
        μ'.map (starRingEnd ℂ) = μ' →
        (∀ n : ℕ, 1 ≤ n → ∫ z, (‖1 + z‖ ^ 2 / 4) ^ n ∂μ' = moment n y) → μ' = μ) ∧
      (y = 1 → μ = Measure.dirac (-1)) ∧
      ((1 : ℂ) ∈ μ.support ↔ y ≤ Real.exp (-4 * critCoupling)) := by
  have hK := Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩
  have hP := chRCaA_aux_mu_prob y hy0 hy1
  have hS := chRCaA_aux_mu_sphere y
  have hνP := Ising3D.exAH_nu_isProbabilityMeasure _ hK
  have hνM : ∀ n : ℕ, 1 ≤ n →
      ∫ x, x ^ n ∂(Ising3D.exAH_nu (Ising3D.p2F_K y)) = moment n y := fun n hn ↦ by
    rw [(Ising3D.exAH_main_J43 _ hK).2.2.2.1 n hn, chP_aux_moment_C n hn y hy0]
  refine ⟨chRCaA_aux_mu y, hP, hS, chRCaA_aux_mu_tendsto y hy0 hy1, ?_,
    fun μ' hμ'P hμ'S hconj hmom ↦ ?_, ?_, ?_⟩
  · intro ν hν hνS hνM' φ hφ
    have hνe : ν = Ising3D.exAH_nu (Ising3D.p2F_K y) :=
      (Ising3D.exAH_main_J43 _ hK).2.2.2.2 ν hνS fun n hn ↦ by
        rw [hνM' n hn, chP_aux_moment_C n hn y hy0]
    rw [hνe, chRCaA_aux_mu_integral y hy0 hy1 φ hφ]
    rfl
  · exact chRCaA_aux_unique y hy0 hy1 μ' hμ'S hconj hmom
  · rintro rfl
    refine (chRCaA_aux_unique 1 hy0 hy1 _ ?_ ?_ fun n hn ↦ ?_).symm
    · rw [Measure.dirac_apply]
      simp
    · rw [Measure.map_dirac' Complex.continuous_conj.measurable]
      simp
    · have h0 : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
      rw [integral_dirac, moment]
      simp [h0]
  · rw [chRCaA_aux_support_iff _ hS, chRCaA_aux_mu_map]
    exact critical_moment_edge.2.2.2.2 y hy0 hy1 _ hνP (Ising3D.exAH_nu_support _) hνM

/-- **C113 (07:185-188: `μ_y` and the pressure determine each other).** Let `0 < y ≤ 1` and let `μ`
be the weak limit of the counting measures of the Lee–Yang zeros on the circle (P1). 1. "`μ_y`
determines the pressure for all real `h`, including zero field": with `w = sech² h` and `λ = |1 +
z|²/4`, the function `log(1 - wλ)` is `μ`-integrable and `ψ_3D(y, h) = log(2 cosh h) + 3K + ½ ∫
log(1 - w |1 + z|²/4) dμ(z)` (the image of the display after (eq:zero-log) (07:180-184) under `λ =
|1 + z|²/4`; `3K = -¾ log y`). 2. "Conversely, by theorem `thm:pressure-uniqueness` the pressure on
any open interval of positive fields at that temperature determines `μ_y`": for `0 < y < 1`, if `F`
is holomorphic on the Lee–Yang disk and gives the normalized pressure for `h ∈ (a, b)`, `0 < a`, and
`T` is the local inverse of `ξ = (1 - y)t/(1 + t)²`, then `μ` is the only conjugation-invariant
probability measure on the circle whose `λ`-moments are `2 ξ₀^n n [ξ^n]{log(1 + T) - F(T)}` (C38 for
`μ`). -/
theorem circle_measure_pressure (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (μ : Measure ℂ)
    [IsProbabilityMeasure μ] (hμ : μ (sphere (0 : ℂ) 1)ᶜ = 0)
    (hlim : ∀ φ : ℂ → ℂ, Continuous φ →
      Tendsto (fun L : ℕ ↦ (((L + 1 : ℕ) : ℂ) ^ 3)⁻¹ *
        (((QV (L + 1)).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).roots.map φ).sum)
        atTop (𝓝 (∫ z, φ z ∂μ))) :
    (∀ h : ℝ,
      Integrable (fun z : ℂ ↦ Real.log (1 - ‖1 + z‖ ^ 2 / (4 * Real.cosh h ^ 2))) μ ∧
      pressure3D y h = Real.log (2 * Real.cosh h) - 3 / 4 * Real.log y +
        1 / 2 * ∫ z, Real.log (1 - ‖1 + z‖ ^ 2 / (4 * Real.cosh h ^ 2)) ∂μ) ∧
    (y < 1 → ∀ a b : ℝ, 0 < a → a < b → ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) →
      (∀ h ∈ Set.Ioo a b, F ((Real.exp (-2 * h) : ℝ) : ℂ) =
        ((pressure3D y h - 3 * couplingOf y - h : ℝ) : ℂ)) →
      ∀ T : ℂ⟦X⟧, PowerSeries.constantCoeff T = 0 →
        PowerSeries.C ((1 - y : ℝ) : ℂ) * T = PowerSeries.X * (1 + T) ^ 2 →
      ∀ μ' : Measure ℂ, IsProbabilityMeasure μ' → μ' (sphere (0 : ℂ) 1)ᶜ = 0 →
        μ'.map (starRingEnd ℂ) = μ' →
        (∀ n : ℕ, 1 ≤ n → ((∫ z, (‖1 + z‖ ^ 2 / 4) ^ n ∂μ' : ℝ) : ℂ) =
          2 * (((1 - y) / 4 : ℝ) : ℂ) ^ n *
            ((n : ℂ) * PowerSeries.coeff n
              (PowerSeries.logOf (1 + T) - (taylorAtZero F).subst T))) →
        μ' = μ) := by
  have hK := Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩
  have := chRCaA_aux_mu_prob y hy0 hy1
  have hμe : μ = chRCaA_aux_mu y := chRCaA_aux_eq_of_integral _ _ fun φ hφ ↦
    tendsto_nhds_unique (hlim φ hφ) (chRCaA_aux_mu_tendsto y hy0 hy1 φ hφ)
  subst hμe
  have hg := chRCaA_aux_fold_continuous.measurable
  refine ⟨fun h ↦ ?_, fun hy1' a b ha hab F hF hFψ T hT0 hT μ' hμ'P hμ'S hconj hmom ↦ ?_⟩
  · have hfun : (fun z : ℂ ↦ Real.log (1 - ‖1 + z‖ ^ 2 / (4 * Real.cosh h ^ 2))) =
        (fun t : ℝ ↦ Real.log (1 - t / Real.cosh h ^ 2)) ∘ fun z : ℂ ↦ ‖1 + z‖ ^ 2 / 4 := by
      funext z
      rw [Function.comp_apply, div_div]
    have hGm : Measurable fun t : ℝ ↦ Real.log (1 - t / Real.cosh h ^ 2) := by fun_prop
    have hint := chRCaA_aux_log_integrable _ hK h
    rw [← chRCaA_aux_mu_map y] at hint
    have hI : ∫ z, Real.log (1 - ‖1 + z‖ ^ 2 / (4 * Real.cosh h ^ 2)) ∂(chRCaA_aux_mu y) =
        ∫ t, Real.log (1 - t / Real.cosh h ^ 2) ∂(Ising3D.exAH_nu (Ising3D.p2F_K y)) := by
      rw [← chRCaA_aux_mu_map y, integral_map hg.aemeasurable hGm.aestronglyMeasurable, hfun]
      rfl
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact (integrable_map_measure hGm.aestronglyMeasurable hg.aemeasurable).1 hint
    rw [hI, ch_pressure3D_eq y hy0 hy1 h, Ising3D.p2F_psi3D]
    rcases eq_or_ne h 0 with rfl | hh
    · have hz := Ising3D.exAG_zero_field _ hK
      rw [Ising3D.isoPressure] at hz
      simp only [Real.cosh_zero, one_pow, div_one, mul_one]
      rw [hz, Ising3D.p2F_K]
      simp only [Ising3D.exAG_nu, Ising3D.exAH_nu, Ising3D.exAP_mu_eq_exAH]
      ring
    · rw [Ising3D.exAH_field_pressure _ hK h hh, Ising3D.p2F_K]
      ring
  · obtain ⟨-, ν₀, hν₀P, hν₀S, hW₀, hM₀, -⟩ := lee_yang_moments y hy0 hy1
    have hrow := (interval_determines_measure y hy0 hy1' ha hab F hF hFψ T hT0 hT ν₀ hν₀S
      hW₀).1
    refine chRCaA_aux_unique y hy0 hy1 μ' hμ'S hconj fun n hn ↦ ?_
    have h1 := hmom n hn
    rw [← hrow n hn, hM₀ n hn] at h1
    exact_mod_cast h1

end IsingGalois
