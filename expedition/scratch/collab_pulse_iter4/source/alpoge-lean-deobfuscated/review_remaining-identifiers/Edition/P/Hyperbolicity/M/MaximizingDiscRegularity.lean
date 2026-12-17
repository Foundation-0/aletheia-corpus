/- Reading edition
Derives a linear bound on the energy near the unit circle and a weighted derivative
estimate to establish regularity of maximizing discs.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.R.RadialExtensionFromDerivativeBounds

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace ArithmeticCore.Hyperbolic2

variable {N n : ℕ}

private lemma sup_norm_sq_le_norm_sq3 (v : ComplexVec N) : ‖v‖ ^ 2 ≤ normSq2 v := by
  have h0 : 0 ≤ normSq2 v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hNormLeSqrt : ‖v‖ ≤ Real.sqrt (normSq2 v) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))
  calc ‖v‖ ^ 2 ≤ Real.sqrt (normSq2 v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNormLeSqrt 2
    _ = normSq2 v := Real.sq_sqrt h0

private lemma norm_sq_le_dim_mul_sup_norm_sq3 (v : ComplexVec N) : normSq2 v ≤ N * ‖v‖ ^ 2 := by
  calc normSq2 v ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private lemma norm_sq_nonneg8 (v : ComplexVec N) : 0 ≤ normSq2 v := Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma norm_sq_smul2 (c : ℂ) (v : ComplexVec N) : normSq2 (c • v) = ‖c‖ ^ 2 * normSq2 v := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma projective_metric_smul_right2 (y V : ComplexVec N) (c : ℂ) : projectiveMetricSq y (c • V) = ‖c‖ ^ 2 * projectiveMetricSq y V := by
  simp only [projectiveMetricSq, norm_sq_smul2, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma exists_disk_energy_tail_bound (hD : DiscRescalingEstimates) {C : MetricCone3 N n} {δ : ℝ}
    {φ : ComplexVec N → ℝ} {x : ComplexVec N} {ε : ℝ} {X : ℂ → ComplexVec N} (hφ : isScaleInvariantSmooth φ) (hε : 0 < ε)
    (hX : C.isExtremalDisk δ φ ε x X) :
    ∃ K, 0 ≤ K ∧ ∀ r : ℝ, 1 / 2 ≤ r → r < 1 →
      diskEnergy X - ∫ z in ball (0 : ℂ) r, normSq2 (deriv X z) / normSq2 (X z) ≤ K * (1 - r) := by
  obtain ⟨b, hb⟩ := hD N n C δ φ hφ
  set f := projectiveMetricSq (X 0) (deriv X 0) with hf
  refine ⟨2 * (|f| + |b * diskEnergy X|) / ε, by positivity, fun r hr1 hrBound => ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨hadm, hAdmAux, hch⟩ := hb x X hX.1 r ⟨hr0, hrBound⟩
  have hg := hX.2 _ hadm
  have hXDiff0 : DifferentiableAt ℂ X 0 :=
    hX.1.1.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hDerivEq22 : deriv (fun z => X (r * z)) 0 = (r : ℂ) • deriv X 0 := by
    have hh : HasDerivAt (fun z : ℂ => (r : ℂ) * z) (r : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
    have hXHasDeriv : HasDerivAt X (deriv X 0) ((fun z : ℂ => (r : ℂ) * z) 0) := by
      simpa using hXDiff0.hasDerivAt
    exact (hXHasDeriv.scomp (0 : ℂ) hh).deriv
  simp only [MetricCone3.diskFunctional, mul_zero, hDerivEq22, projective_metric_smul_right2, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    hAdmAux] at hg
  rw [← hf] at hg
  have hNegLogNonneg : 0 ≤ -Real.log r := neg_nonneg.2 (Real.log_nonpos hr0.le hrBound.le)
  have hNegLogLe : -Real.log r ≤ 2 * (1 - r) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hr0
    have h2 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
    have h3 : 0 < r⁻¹ := inv_pos.2 hr0
    nlinarith
  have h1 : (1 - r ^ 2) * f ≤ (1 - r ^ 2) * |f| :=
    mul_le_mul_of_nonneg_left (le_abs_self f) (by nlinarith)
  have h2 : (1 - r ^ 2) * |f| ≤ 2 * (1 - r) * |f| :=
    mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg f)
  have h3 : C.weightedGreenEnergy δ φ (fun z => X (r * z)) - C.weightedGreenEnergy δ φ X ≤ b * diskEnergy X * (-Real.log r) := by
    have := neg_abs_le (C.weightedGreenEnergy δ φ X - C.weightedGreenEnergy δ φ fun z => X (r * z))
    linarith
  have h4 : b * diskEnergy X * (-Real.log r) ≤ |b * diskEnergy X| * (2 * (1 - r)) :=
    mul_le_mul (le_abs_self _) hNegLogLe hNegLogNonneg (abs_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  nlinarith

private lemma exists_weighted_deriv_norm_sq_bound (hE : DiscEnergyMeanValueBound) (hD : DiscRescalingEstimates) {C : MetricCone3 N n} {δ : ℝ}
    {φ : ComplexVec N → ℝ} {x : ComplexVec N} {ε : ℝ} {X : ℂ → ComplexVec N} (hφ : isScaleInvariantSmooth φ) (hε : 0 < ε)
    (hX : C.isExtremalDisk δ φ ε x X) :
    ∃ M, ∀ z ∈ ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2 * (1 - ‖z‖) ≤ M * ‖X z‖ ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := exists_disk_energy_tail_bound hD hφ hε hX
  set e : ℂ → ℝ := fun z => normSq2 (deriv X z) / normSq2 (X z) with he
  have hIntDef : diskEnergy X = ∫ z in ball (0 : ℂ) 1, e z := rfl
  have hd : DifferentiableOn ℂ X (ball 0 1) := hX.1.1.1
  have hXNeZero : ∀ z ∈ ball (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hX.1.1.2 z hz).1
  have hint : IntegrableOn e (ball 0 1) := hX.1.2.2
  have he0 : ∀ z, 0 ≤ e z := fun z => div_nonneg (norm_sq_nonneg8 _) (norm_sq_nonneg8 _)
  obtain ⟨b', hb'⟩ := hE N (diskEnergy X)
  have hEdgeBound : ∀ a : ℂ, 2 / 3 ≤ ‖a‖ → ‖a‖ < 1 → e a * (1 - ‖a‖) ≤ 6 * |b'| * K := by
    intro a hANormGe hANormLt
    set s := (1 - ‖a‖) / 2 with hsDef2
    set r := (3 * ‖a‖ - 1) / 2 with hrDef
    have hs : 0 < s := by linarith
    have hsub : ball a s ⊆ ball 0 1 := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      have h := norm_sub_norm_le z a
      linarith
    have hBallSub : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball (by linarith)
    have hdisj : Disjoint (ball a s) (ball (0 : ℂ) r) := by
      rw [Set.disjoint_left]
      intro z hz hz'
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff] at hz'
      have h := norm_sub_norm_le a z
      rw [norm_sub_rev] at h
      linarith
    have hI : ∫ z in ball a s, e z ≤ diskEnergy X - ∫ z in ball (0 : ℂ) r, e z := by
      have hu := setIntegral_union hdisj measurableSet_ball (hint.mono_set hsub) (hint.mono_set hBallSub)
      have hm : ∫ z in ball a s ∪ ball 0 r, e z ≤ ∫ z in ball (0 : ℂ) 1, e z :=
        setIntegral_mono_set hint (Eventually.of_forall fun z => he0 z)
          (union_subset hsub hBallSub).eventuallyLE
      rw [hIntDef]
      linarith
    have hIE : ∫ z in ball a s, e z ≤ diskEnergy X := by
      rw [hIntDef]
      exact setIntegral_mono_set hint (Eventually.of_forall fun z => he0 z) hsub.eventuallyLE
    have hBallBound := hb' X a s hs (hd.mono hsub) (fun z hz => hXNeZero z (hsub hz)) (hint.mono_set hsub) hIE
    have hT := hK r (by linarith) (by linarith)
    have hI0 : 0 ≤ ∫ z in ball a s, e z := setIntegral_nonneg measurableSet_ball fun z _ => he0 z
    have h5 : b' * ∫ z in ball a s, e z ≤ |b'| * ∫ z in ball a s, e z :=
      mul_le_mul_of_nonneg_right (le_abs_self b') hI0
    have hIntBound : |b'| * ∫ z in ball a s, e z ≤ |b'| * (K * (1 - r)) :=
      mul_le_mul_of_nonneg_left (hI.trans hT) (abs_nonneg _)
    have h7 : s * (s * e a) ≤ s * (3 * |b'| * K) := by
      have hOneSubR : 1 - r = 3 * s := by linarith
      rw [hOneSubR] at hIntBound
      linarith
    have hDivBound := le_of_mul_le_mul_left h7 hs
    have hEaEq : e a * (1 - ‖a‖) = 2 * (s * e a) := by rw [hsDef2]; ring
    linarith
  have hCompact : IsCompact (closedBall (0 : ℂ) (2 / 3)) := isCompact_closedBall _ _
  have hClosedSub : closedBall (0 : ℂ) (2 / 3) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hdc : ContinuousOn (deriv X) (ball 0 1) := (hd.analyticOnNhd isOpen_ball).deriv.continuousOn
  obtain ⟨D, hD⟩ := hCompact.exists_bound_of_continuousOn (hdc.mono hClosedSub)
  obtain ⟨z0, hZ0Mem, hMin⟩ := hCompact.exists_isMinOn (nonempty_closedBall.2 (by norm_num))
    (continuous_norm.comp_continuousOn (hd.continuousOn.mono hClosedSub))
  have hm : 0 < ‖X z0‖ := norm_pos_iff.2 (hXNeZero z0 (hClosedSub hZ0Mem))
  refine ⟨max (6 * |b'| * K * N) (D ^ 2 / ‖X z0‖ ^ 2), fun a ha => ?_⟩
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  by_cases hANormGe : 2 / 3 ≤ ‖a‖
  · have h1 := hEdgeBound a hANormGe ha'
    have hpos : 0 < normSq2 (X a) :=
      lt_of_lt_of_le (by have := norm_pos_iff.2 (hXNeZero a ha); positivity) (sup_norm_sq_le_norm_sq3 _)
    have hq : normSq2 (deriv X a) = e a * normSq2 (X a) := (div_mul_cancel₀ _ hpos.ne').symm
    calc ‖deriv X a‖ ^ 2 * (1 - ‖a‖) ≤ normSq2 (deriv X a) * (1 - ‖a‖) :=
          mul_le_mul_of_nonneg_right (sup_norm_sq_le_norm_sq3 _) (by linarith)
      _ = (e a * (1 - ‖a‖)) * normSq2 (X a) := by rw [hq]; ring
      _ ≤ (6 * |b'| * K) * (N * ‖X a‖ ^ 2) :=
          mul_le_mul h1 (norm_sq_le_dim_mul_sup_norm_sq3 _) hpos.le (by positivity)
      _ = (6 * |b'| * K * N) * ‖X a‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have hAMem : a ∈ closedBall (0 : ℂ) (2 / 3) := mem_closedBall_zero_iff.2 (by linarith)
    have hDa := hD a hAMem
    have hXMinLe : ‖X z0‖ ≤ ‖X a‖ := isMinOn_iff.1 hMin a hAMem
    calc ‖deriv X a‖ ^ 2 * (1 - ‖a‖) ≤ D ^ 2 * 1 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hDa 2) (by linarith [norm_nonneg a]) (by linarith)
            (sq_nonneg _)
      _ = D ^ 2 / ‖X z0‖ ^ 2 * ‖X z0‖ ^ 2 := by rw [mul_one, div_mul_cancel₀ _ (pow_ne_zero 2 hm.ne')]
      _ ≤ D ^ 2 / ‖X z0‖ ^ 2 * ‖X a‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hXMinLe 2) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

theorem regularity : DiscRegularityStep := by
  intro _ hE hD N n C δ φ x ε X hφ hε hX
  obtain ⟨M, hM⟩ := exists_weighted_deriv_norm_sq_bound hE hD hφ hε hX
  have hS : IsClosed {y : ComplexVec N | ∀ j, MvPolynomial.eval y (C.eqn j) = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  have hd : DifferentiableOn ℂ X (ball 0 1) := hX.1.1.1
  obtain ⟨Y, hYProperty, hYX, hYAux, B, hB⟩ := RadialDiskExtension.exists_nonvanishing_disk_extension hS hd
    (fun z hz => (hX.1.1.2 z hz).2) (hX.1.1.2 0 (mem_ball_self one_pos)).1 hM
  have hYDiffOn : DifferentiableOn ℂ Y (ball 0 1) := hd.congr fun z hz => hYX hz
  refine ⟨Y, ⟨hYProperty, hYDiffOn, ?_⟩, hYX, fun z hz => ⟨(hYAux z hz).2, (hYAux z hz).1⟩⟩
  have hDerivEq22 : EqOn (deriv Y) (deriv X) (ball 0 1) := fun z hz =>
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hYX).deriv_eq
  refine (hX.1.2.2.const_mul ((N : ℝ) * B ^ 2)).mono'
    (((hYDiffOn.analyticOnNhd isOpen_ball).deriv.continuousOn.norm.pow 2).aestronglyMeasurable measurableSet_ball)
    ((ae_restrict_mem measurableSet_ball).mono fun z hz => ?_)
  have hXzNe : X z ≠ 0 := (hX.1.1.2 z hz).1
  have hpos : 0 < normSq2 (X z) := lt_of_lt_of_le (by positivity) (sup_norm_sq_le_norm_sq3 (X z))
  have hXB : ‖X z‖ ≤ B := hYX hz ▸ hB z (ball_subset_closedBall hz)
  rw [hDerivEq22 hz, Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖deriv X z‖ ^ 2 ≤ normSq2 (deriv X z) := sup_norm_sq_le_norm_sq3 _
    _ = normSq2 (deriv X z) / normSq2 (X z) * normSq2 (X z) := by field_simp
    _ ≤ normSq2 (deriv X z) / normSq2 (X z) * (N * B ^ 2) :=
        mul_le_mul_of_nonneg_left ((norm_sq_le_dim_mul_sup_norm_sq3 _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hXB 2) (Nat.cast_nonneg _)))
          (div_nonneg (norm_sq_nonneg8 _) hpos.le)
    _ = N * B ^ 2 * (normSq2 (deriv X z) / normSq2 (X z)) := mul_comm _ _

end ArithmeticCore.Hyperbolic2
