/- Reading edition
Combines invariance under agreement on the unit disc, energy monotonicity and a choice of
radius with small logarithmic error to establish the disc restriction step.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace ArithmeticCore.Hyperbolic2

variable {N n : ℕ}

private lemma norm_sq_nonneg8 (v : ComplexVec N) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma deriv_eq_of_eq_on_unit_ball {f g : ℂ → ComplexVec N} (h : EqOn f g (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv f z = deriv g z :=
  Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) h)

private lemma disk_energy_congr {f g : ℂ → ComplexVec N} (h : EqOn f g (ball 0 1)) : diskEnergy f = diskEnergy g :=
  setIntegral_congr_fun measurableSet_ball fun z hz => by
    rw [deriv_eq_of_eq_on_unit_ball h hz, h hz]

private lemma disk_functional_congr (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) {f g : ℂ → ComplexVec N}
    (h : EqOn f g (ball 0 1)) : C.weightedGreenEnergy δ φ f = C.weightedGreenEnergy δ φ g :=
  setIntegral_congr_fun measurableSet_ball fun z hz => by
    rw [deriv_eq_of_eq_on_unit_ball h hz, h hz]

private lemma penalized_functional_congr (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (ε : ℝ) {f g : ℂ → ComplexVec N}
    (h : EqOn f g (ball 0 1)) : C.diskFunctional δ φ ε f = C.diskFunctional δ φ ε g := by
  unfold MetricCone3.diskFunctional
  rw [h (mem_ball_self one_pos), deriv_eq_of_eq_on_unit_ball h (mem_ball_self one_pos),
    disk_functional_congr C δ φ h, disk_energy_congr h]

private lemma is_bounded_of_eq_on_unit_ball (C : MetricCone3 N n) {x : ComplexVec N} {f g : ℂ → ComplexVec N}
    (h : EqOn f g (ball 0 1)) (hf : C.IsAdmissibleDisc x f) : C.IsAdmissibleDisc x g := by
  obtain ⟨⟨hd, hp⟩, ⟨c, hc⟩, hi⟩ := hf
  refine ⟨⟨hd.congr fun z hz => (h hz).symm, fun z hz => ?_⟩, ⟨c, ?_⟩, ?_⟩
  · rw [← h hz]
    exact hp z hz
  · rw [← h (mem_ball_self one_pos)]
    exact hc
  · refine hi.congr_fun (fun z hz => ?_) measurableSet_ball
    dsimp only
    rw [deriv_eq_of_eq_on_unit_ball h hz, h hz]

private lemma projective_form_smul_right (y V : ComplexVec N) (c : ℂ) : projectiveMetricSq y (c • V) = ‖c‖ ^ 2 * projectiveMetricSq y V := by
  have h1 : normSq2 (c • V) = ‖c‖ ^ 2 * normSq2 V := by
    simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  simp only [projectiveMetricSq, h1, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma integral_ball_le_disk_energy {X : ℂ → ComplexVec N}
    (hi : IntegrableOn (fun z => normSq2 (deriv X z) / normSq2 (X z)) (ball 0 1)) {r : ℝ} (hr : r ≤ 1) :
    ∫ z in ball (0 : ℂ) r, normSq2 (deriv X z) / normSq2 (X z) ≤ diskEnergy X :=
  setIntegral_mono_set hi (Eventually.of_forall fun _ => div_nonneg (norm_sq_nonneg8 _) (norm_sq_nonneg8 _))
    (ae_of_all _ (ball_subset_ball hr))

private lemma disk_energy_nonneg3 (X : ℂ → ComplexVec N) : 0 ≤ diskEnergy X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (norm_sq_nonneg8 _) (norm_sq_nonneg8 _)

private lemma exists_radius_error_lt (a c m : ℝ) (hm : 0 < m) :
    ∃ r ∈ Ioo (0 : ℝ) 1, (1 - r ^ 2) * a + c * (-Real.log r) < m := by
  have hc : ContinuousAt (fun r : ℝ => (1 - r ^ 2) * a + c * (-Real.log r)) 1 :=
    ((continuousAt_const.sub (continuousAt_id.pow 2)).mul continuousAt_const).add
      (continuousAt_const.mul (Real.continuousAt_log one_ne_zero).neg)
  have ht : Tendsto (fun r : ℝ => (1 - r ^ 2) * a + c * (-Real.log r)) (𝓝[<] 1) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨r, hr, hr'⟩ := (h1.and (ht.eventually (eventually_lt_nhds hm))).exists
  exact ⟨r, hr, hr'⟩

theorem disc_restriction_step : DiscRestrictionHeightBoundStep := by
  intro _ hExistsBound hAdmissible hFiber hWeight hSections N n C δ φ x D hδ hsup hx hD hL
  have hinv : isScaleInvariantSmooth φ := hsup.1
  obtain ⟨A, hA⟩ := hSections N n C δ φ hδ hsup
  obtain ⟨b, hb⟩ := hExistsBound N n C δ φ hinv
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hη₁ : 0 < η / 3 := by positivity
  obtain ⟨ε, hε, X, hXSpec, hXAux, hchar⟩ :=
    hFiber N n C δ φ x D hinv hx hD hL (η / 3 / (|A| + 1)) (by positivity)
  obtain ⟨Y, hYSpec, hYX, hYAux⟩ := hWeight N n C δ φ x ε X hinv hε hXSpec
  have hXY : EqOn X Y (ball 0 1) := hYX.symm
  have hBoundedY : C.IsAdmissibleDisc x Y := is_bounded_of_eq_on_unit_ball C hXY hXSpec.1
  have hFunctionalEq : C.diskFunctional δ φ ε Y = C.diskFunctional δ φ ε X := (penalized_functional_congr C δ φ ε hXY).symm
  have hNormSqEq : diskEnergy Y = diskEnergy X := (disk_energy_congr hXY).symm
  have hEnergyEq : C.weightedGreenEnergy δ φ Y = C.weightedGreenEnergy δ φ X := (disk_functional_congr C δ φ hXY).symm
  obtain ⟨T, hT⟩ := hAdmissible N n C.toCone Y hYSpec hYAux
  obtain ⟨θ, hθ, hApprox⟩ := hA T ε hε (η / 3) hη₁
  obtain ⟨r, hr, hRSpec⟩ :=
    exists_radius_error_lt |projectiveMetricSq (Y 0) (deriv Y 0)| (|b| * diskEnergy Y) (min θ (η / 3)) (lt_min hθ hη₁)
  obtain ⟨B, L, hScaled⟩ := hT r hr
  obtain ⟨hadm, hRadiusBound, hEnergyBound⟩ := hb x Y hBoundedY r hr
  have hEnergyNonneg : 0 ≤ diskEnergy Y := disk_energy_nonneg3 Y
  have hScaledEnergyLe : diskEnergy (fun z => Y (r * z)) ≤ diskEnergy Y := by
    rw [hRadiusBound]
    exact integral_ball_le_disk_energy hBoundedY.2.2 hr.2.le
  have hScaledEnergyNonneg : 0 ≤ diskEnergy (fun z => Y (r * z)) := disk_energy_nonneg3 _
  have hNegLogNonneg : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hcd : |C.weightedGreenEnergy δ φ Y - C.weightedGreenEnergy δ φ (fun z => Y (r * z))| ≤
      |b| * diskEnergy Y * (-Real.log r) :=
    hEnergyBound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self b) hEnergyNonneg) hNegLogNonneg)
  have hDerivScaled : deriv (fun z => Y (r * z)) 0 = (r : ℂ) • deriv Y 0 := by
    rw [deriv_comp_mul_left, mul_zero]
  have hNormSq : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hgr : C.diskFunctional δ φ ε (fun z => Y (r * z)) = r ^ 2 * projectiveMetricSq (Y 0) (deriv Y 0) -
      C.weightedGreenEnergy δ φ (fun z => Y (r * z)) - ε * diskEnergy (fun z => Y (r * z)) := by
    simp only [MetricCone3.diskFunctional, hDerivScaled, projective_form_smul_right, hNormSq, mul_zero]
  have hAuxDef : C.diskFunctional δ φ ε Y = projectiveMetricSq (Y 0) (deriv Y 0) - C.weightedGreenEnergy δ φ Y - ε * diskEnergy Y := rfl
  have hf1 := mul_le_mul_of_nonneg_left (le_abs_self (projectiveMetricSq (Y 0) (deriv Y 0))) h1r
  have hf2 := mul_nonneg h1r (abs_nonneg (projectiveMetricSq (Y 0) (deriv Y 0)))
  have hc1 := neg_abs_le (C.weightedGreenEnergy δ φ Y - C.weightedGreenEnergy δ φ (fun z => Y (r * z)))
  have hGreenDiffLeAbs := le_abs_self (C.weightedGreenEnergy δ φ Y - C.weightedGreenEnergy δ φ (fun z => Y (r * z)))
  have he1 := mul_le_mul_of_nonneg_left hScaledEnergyLe hε.le
  have hm1 := min_le_left θ (η / 3)
  have hMinLe := min_le_right θ (η / 3)
  have hScaledNearMax : ∀ Z, C.IsAdmissibleDisc x Z → C.diskFunctional δ φ ε Z ≤ C.diskFunctional δ φ ε (fun z => Y (r * z)) + θ := by
    intro Z hZAdmissible
    have := hXSpec.2 Z hZAdmissible
    linarith
  have hResult := hApprox x (fun z => Y (r * z)) B L hScaled hadm hScaledNearMax
  have hw : ε * (1 + diskEnergy (fun z => Y (r * z))) ≤ η / 3 / (|A| + 1) := by
    rw [hNormSqEq] at hScaledEnergyLe
    nlinarith
  have hA1 : A * (ε * (1 + diskEnergy (fun z => Y (r * z)))) ≤ |A| * (ε * (1 + diskEnergy (fun z => Y (r * z)))) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (mul_nonneg hε.le (by linarith))
  have hA2 := mul_le_mul_of_nonneg_left hw (abs_nonneg A)
  have hAbsMulLe : |A| * (η / 3 / (|A| + 1)) ≤ η / 3 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg A]
  linarith

end ArithmeticCore.Hyperbolic2
