/- Reading edition
Shows that locally uniform limits of admissible discs with bounded energy remain
admissible and that infinitely many perturbed functional values lie below any positive
tolerance above the limit value.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.C.ContinuityOfWeightedDiskIntegrals

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2

variable {N n : ℕ}

namespace DiscLimitEstimates

private lemma continuous_norm_sq : Continuous (normSq2 : ComplexVec N → ℝ) := by
  unfold normSq2; fun_prop

private lemma norm_sq_nonneg11 (v : ComplexVec N) : 0 ≤ normSq2 v := by
  unfold normSq2; positivity

private lemma norm_sq_pos2 {v : ComplexVec N} (hWitness : v ≠ 0) : 0 < normSq2 v := by
  unfold normSq2
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hWitness
  have hi' : 0 < ‖v i‖ ^ 2 := pow_pos (norm_pos_iff.mpr hi) 2
  exact lt_of_lt_of_le hi' (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
    (Finset.mem_univ i))

private lemma continuous_projective_form (y : ComplexVec N) : Continuous (projectiveMetricSq y) := by
  unfold projectiveMetricSq normSq2 dotProduct; fun_prop

private lemma mul_le_abs_mul_of_nonneg {b e c s : ℝ} (he : 0 ≤ e) (hEleC : e ≤ c) (hs : 0 ≤ s) :
    b * e * s ≤ |b| * c * s := by
  apply mul_le_mul_of_nonneg_right _ hs
  exact (mul_le_mul_of_nonneg_right (le_abs_self b) he).trans (mul_le_mul_of_nonneg_left hEleC (abs_nonneg b))

theorem disc_limit_and_frequent_upper_bound (hG : GramExistenceAndDeterminantChange) (hF : FormRepresentationInput) (hD : DiscRescalingEstimates)
    (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (hφ : isScaleInvariantSmooth φ) (x : ComplexVec N) (ε L : ℝ) (hε : 0 < ε)
    (X : ℕ → ℂ → ComplexVec N) (hX : ∀ k, C.IsAdmissibleDisc x (X k)) (hXZeroNe4 : ∀ k, X k 0 = x) (hNormLe43 : ∀ k, diskEnergy (X k) ≤ L)
    (Y : ℂ → ComplexVec N) (hY : DifferentiableOn ℂ Y (ball 0 1)) (hMemPeriod2 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.periodPoints2)
    (hconv : TendstoLocallyUniformlyOn X Y atTop (ball 0 1)) :
    C.IsAdmissibleDisc x Y ∧ ∀ θ > 0, ∃ᶠ k in atTop, C.diskFunctional δ φ ε (X k) ≤ C.diskFunctional δ φ ε Y + θ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hXDiff : ∀ k, DifferentiableOn ℂ (X k) (ball 0 1) := fun k => (hX k).1.1
  have hPointwiseConv : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k => X k z) atTop (𝓝 (Y z)) := fun z hz => hconv.tendsto_at hz
  have hderiv : TendstoLocallyUniformlyOn (deriv ∘ X) (deriv Y) atTop (ball 0 1) :=
    hconv.deriv (Eventually.of_forall hXDiff) isOpen_ball
  have hDerivConv : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k => deriv (X k) z) atTop (𝓝 (deriv Y z)) :=
    fun z hz => hderiv.tendsto_at hz
  have hYZeroEq : Y 0 = x := by
    have h := hPointwiseConv 0 h0
    simp only [hXZeroNe4] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  set f : ℕ → ℂ → ℝ := fun k z => normSq2 (deriv (X k) z) / normSq2 (X k z) with hf
  set g : ℂ → ℝ := fun z => normSq2 (deriv Y z) / normSq2 (Y z) with hg
  have hfg : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k => f k z) atTop (𝓝 (g z)) := by
    intro z hz
    exact ((continuous_norm_sq.tendsto _).comp (hDerivConv z hz)).div ((continuous_norm_sq.tendsto _).comp (hPointwiseConv z hz))
      (norm_sq_pos2 (hMemPeriod2 z hz).1).ne'
  have hfNonneg : ∀ k z, 0 ≤ f k z := fun k z => div_nonneg (norm_sq_nonneg11 _) (norm_sq_nonneg11 _)
  have hgNonneg : ∀ z, 0 ≤ g z := fun z => div_nonneg (norm_sq_nonneg11 _) (norm_sq_nonneg11 _)
  set μ := volume.restrict (ball (0 : ℂ) 1) with hμ
  have hfi : ∀ k, Integrable (f k) μ := fun k => (hX k).2.2
  have hae : ∀ᵐ z ∂μ, z ∈ ball (0 : ℂ) 1 := ae_restrict_mem measurableSet_ball
  have hgm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hfi k).aestronglyMeasurable)
      (hae.mono fun z hz => hfg z hz)
  have hIntegralEq : ∀ k, ∫⁻ z, ENNReal.ofReal (f k z) ∂μ = ENNReal.ofReal (diskEnergy (X k)) := fun k =>
    (ofReal_integral_eq_lintegral_ofReal (hfi k) (Eventually.of_forall (hfNonneg k))).symm
  have hFatou : ∫⁻ z, ENNReal.ofReal (g z) ∂μ ≤ liminf (fun k => ENNReal.ofReal (diskEnergy (X k))) atTop := by
    calc ∫⁻ z, ENNReal.ofReal (g z) ∂μ = ∫⁻ z, liminf (fun k => ENNReal.ofReal (f k z)) atTop ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [hae] with z hz
          exact (((ENNReal.continuous_ofReal.tendsto _).comp (hfg z hz)).liminf_eq).symm
      _ ≤ liminf (fun k => ∫⁻ z, ENNReal.ofReal (f k z) ∂μ) atTop :=
          lintegral_liminf_le' (fun k => (hfi k).aemeasurable.ennreal_ofReal)
      _ = liminf (fun k => ENNReal.ofReal (diskEnergy (X k))) atTop := by simp_rw [hIntegralEq]
  have hLiminfLe : liminf (fun k => ENNReal.ofReal (diskEnergy (X k))) atTop ≤ ENNReal.ofReal L :=
    liminf_le_of_frequently_le' (Frequently.of_forall fun k => ENNReal.ofReal_le_ofReal (hNormLe43 k))
  have hgi : Integrable g μ := by
    refine ⟨hgm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hgNonneg)]
    exact (hFatou.trans hLiminfLe).trans_lt ENNReal.ofReal_lt_top
  have hYMem : C.IsAdmissibleDisc x Y := ⟨⟨hY, hMemPeriod2⟩, ⟨1, by rw [one_smul, hYZeroEq]⟩, hgi⟩
  have hEnergyEqIntegral : ENNReal.ofReal (diskEnergy Y) = ∫⁻ z, ENNReal.ofReal (g z) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hgNonneg)
  have hXEnergyNonneg : ∀ k, 0 ≤ diskEnergy (X k) := fun k => integral_nonneg (hfNonneg k)
  have hYEnergyNonneg : 0 ≤ diskEnergy Y := integral_nonneg hgNonneg
  have hEnergyLowerSemi : ∀ t > 0, ∀ᶠ k in atTop, diskEnergy Y - t ≤ diskEnergy (X k) := by
    intro t ht
    by_cases hpos : diskEnergy Y - t ≤ 0
    · exact Eventually.of_forall fun k => hpos.trans (hXEnergyNonneg k)
    · replace hpos := not_le.mp hpos
      have hlt : ENNReal.ofReal (diskEnergy Y - t) < liminf (fun k => ENNReal.ofReal (diskEnergy (X k))) atTop := by
        calc ENNReal.ofReal (diskEnergy Y - t) < ENNReal.ofReal (diskEnergy Y) :=
              (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
          _ ≤ _ := hEnergyEqIntegral ▸ hFatou
      filter_upwards [eventually_lt_of_lt_liminf hlt] with k hk
      exact ((ENNReal.ofReal_lt_ofReal_iff' ).1 hk).1.le
  have hMassTendsto : Tendsto (fun k => projectiveMetricSq (X k 0) (deriv (X k) 0)) atTop (𝓝 (projectiveMetricSq (Y 0) (deriv Y 0))) := by
    simp only [hXZeroNe4, hYZeroEq]
    exact ((continuous_projective_form x).tendsto _).comp (hDerivConv 0 h0)
  obtain ⟨b, hb⟩ := hD N n C δ φ hφ
  have hGreenEnergyUpper : ∀ t > 0, ∀ᶠ k in atTop, C.weightedGreenEnergy δ φ Y ≤ C.weightedGreenEnergy δ φ (X k) + t := by
    intro t ht
    set K := |b| * (|L| + diskEnergy Y) with hK
    have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg b) (add_nonneg (abs_nonneg L) hYEnergyNonneg)
    set s := t / (4 * (K + 1)) with hs
    have hs0 : 0 < s := by positivity
    have hKs : K * s ≤ t / 4 := by
      rw [hs, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    set r := Real.exp (-s) with hr
    have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, by rw [Real.exp_lt_one_iff]; linarith⟩
    have hNegLogR : -Real.log r = s := by rw [hr, Real.log_exp, neg_neg]
    have hlim := WeightedDiskIntegralContinuity.tendsto_disk_functional_dilation hF C δ φ hφ X Y (fun k => (hX k).1)
      ⟨hY, hMemPeriod2⟩ hconv r hr1
    have hEventuallyGt := hlim.eventually (Ioi_mem_nhds (by linarith : C.weightedGreenEnergy δ φ (fun z => Y (r * z)) - t / 4 <
      C.weightedGreenEnergy δ φ (fun z => Y (r * z))))
    filter_upwards [hEventuallyGt] with k hk
    have hYAbsBound := abs_le.mp (hb x Y hYMem r hr1).2.2
    have hXkAbsBound := abs_le.mp (hb x (X k) (hX k) r hr1).2.2
    rw [hNegLogR] at hYAbsBound hXkAbsBound
    have h1 : b * diskEnergy Y * s ≤ |b| * diskEnergy Y * s := mul_le_abs_mul_of_nonneg hYEnergyNonneg le_rfl hs0.le
    have h2 : b * diskEnergy (X k) * s ≤ |b| * |L| * s := mul_le_abs_mul_of_nonneg (hXEnergyNonneg k) ((hNormLe43 k).trans (le_abs_self L)) hs0.le
    have h3 : K * s = |b| * |L| * s + |b| * diskEnergy Y * s := by rw [hK]; ring
    linarith [hYAbsBound.1, hYAbsBound.2, hXkAbsBound.1, hXkAbsBound.2]
  refine ⟨hYMem, fun θ hθ => ?_⟩
  have h1 := hMassTendsto.eventually (Iio_mem_nhds (by linarith : projectiveMetricSq (Y 0) (deriv Y 0) <
    projectiveMetricSq (Y 0) (deriv Y 0) + θ / 3))
  have h2 := hGreenEnergyUpper (θ / 3) (by positivity)
  have h3 := hEnergyLowerSemi (θ / (3 * ε)) (by positivity)
  refine Eventually.frequently ?_
  filter_upwards [h1, h2, h3] with k hFirst17 hSecond16 hNormLower7
  have h4 : ε * (diskEnergy Y - θ / (3 * ε)) ≤ ε * diskEnergy (X k) := mul_le_mul_of_nonneg_left hNormLower7 hε.le
  have h5 : ε * (θ / (3 * ε)) = θ / 3 := by field_simp
  rw [mul_sub, h5] at h4
  unfold MetricCone3.diskFunctional
  linarith

end DiscLimitEstimates

end ArithmeticCore.Hyperbolic2
