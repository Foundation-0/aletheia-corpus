import Mathlib
import ZilberPink.Modular.PointCounting.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.GL.ExponentialCompositionClass

noncomputable section

open Filter Topology ZilberPinkModular.F

theorem expTwoPiI_add_eq_mul₂ (a b : ℂ) : ee (a + b) = ee a * ee b := by
  unfold ee
  rw [mul_add, Complex.exp_add]

theorem expTwoPiI_zero₃ : ee 0 = 1 := by
  simp [ee]

theorem norm_expTwoPiI_eq_exp (w : ℂ) : ‖ee w‖ = Real.exp (-(2 * Real.pi * w.im)) := by
  unfold ee
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem analyticAt_L {r p N : ℕ} (L : (Fin N → ℂ) →ₗ[ℂ] ℂ)
    (w0 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => L w.2.2) w0 := by
  have h := ((LinearMap.toContinuousLinearMap L).comp
    ((ContinuousLinearMap.snd ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt w0
  exact h

theorem analyticAt_expTwoPiI_linearMap {r p N : ℕ} (L : (Fin N → ℂ) →ₗ[ℂ] ℂ)
    (w0 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => ee (L w.2.2)) w0 := by
  show AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * L w.2.2)) w0
  exact (analyticAt_const.mul (analyticAt_L L w0)).cexp'

theorem analyticAt_lam {r p N : ℕ} (i : Fin r)
    (w0 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.1 i) w0 := by
  have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) i).comp
    (ContinuousLinearMap.fst ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ)))).analyticAt w0
  exact h

theorem analyticAt_nu {r p N : ℕ} (i : Fin p)
    (w0 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.2.1 i) w0 := by
  have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) i).comp
    ((ContinuousLinearMap.fst ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt w0
  exact h

theorem key_ineq (y a l b K C : ℝ) (hK : 0 ≤ K) (hl : l ≤ K)
    (hy : 1 + |C| + 2 * Real.pi * K ≤ y) (h : y ^ 2 < a + l + b) :
    -(2 * Real.pi * (a + b)) ≤ y * -C := by
  have hpi := Real.pi_gt_three
  have hy0 : 0 ≤ y := by linarith [abs_nonneg C, mul_nonneg (by linarith : (0:ℝ) ≤ 2 * Real.pi) hK]
  have hy1 : 1 ≤ y := by linarith [abs_nonneg C, mul_nonneg (by linarith : (0:ℝ) ≤ 2 * Real.pi) hK]
  have h1 : y * (1 + |C| + 2 * Real.pi * K) ≤ y * y := mul_le_mul_of_nonneg_left hy hy0
  have h2 : 2 * Real.pi * K ≤ y * (2 * Real.pi * K) :=
    le_mul_of_one_le_left (mul_nonneg (by linarith) hK) hy1
  have h3 : C * y ≤ |C| * y := mul_le_mul_of_nonneg_right (le_abs_self C) hy0
  have h4 : y * y ≤ 2 * Real.pi * (y * y) := le_mul_of_one_le_left (mul_self_nonneg y) (by linarith)
  have h5 : 2 * Real.pi * (y * y - K) ≤ 2 * Real.pi * (a + b) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  nlinarith

def parIm {ℓ : ℕ} (ζ0 : ℕ → ℂ) (κ' : Fin ℓ → ℚ) : Par ℓ where
  r := 0
  p := 1
  lam := fun _ _ => 0
  c := fun m _ => ee (ζ0 m)
  κ := fun _ => κ'
  c_ne := fun _ _ => Complex.exp_ne_zero _
  lam_tendsto := tendsto_const_nhds

def singleLimitParameter {ℓ : ℕ} (q0 : ℕ → ℂ) (qs : ℂ) (h : Tendsto q0 Hy (𝓝 qs)) : Par ℓ where
  r := 1
  p := 0
  lam := fun m _ => q0 m - qs
  c := fun _ _ => 1
  κ := fun _ _ => 0
  c_ne := fun _ _ => one_ne_zero
  lam_tendsto := tendsto_pi_nhds.mpr fun _ => by simpa using h.sub_const qs

theorem case_im {N ℓ : ℕ} (T : ℕ → ℝ) (hT : TT T) (S : Seq N ℓ) (hB : Base T S)
    (ζ0 : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (κ' : Fin ℓ → ℚ) (φ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 1))
    (hI : EventuallyForAllInSeq S (fun m x => LogSquaredSeq T m < (ζ0 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i).im)) :
    InF T S (fun m x => φ (ee (ζ0 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i))) := by
  refine ⟨parIm ζ0 κ', (fun w : (Fin 0 → ℂ) × (Fin 1 → ℂ) × (Fin N → ℂ) =>
    φ (w.2.1 0 * ee (L w.2.2))), ?_, ?_⟩
  · intro C
    obtain ⟨η, hη, hBη⟩ := hB
    have hlog : Tendsto (fun m => Real.log (T m)) Hy atTop :=
      Real.tendsto_log_atTop.comp hT.1
    filter_upwards [hBη, hI,
      hlog.eventually_ge_atTop (1 + |C| + 2 * Real.pi * ‖LinearMap.toContinuousLinearMap L‖)]
      with m hBm hIm hLm
    intro x hx
    have hT1 : 1 ≤ T m := hT.2 m
    have hParameterPos : 0 < T m := by linarith
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hParameterPos.le _)]
    intro j
    simp only [Par.nu, parIm]
    rw [← expTwoPiI_add_eq_mul₂, norm_expTwoPiI_eq_exp, Real.rpow_def_of_pos hParameterPos, Real.exp_le_exp, Complex.add_im]
    have ht : ‖x.1‖ ≤ 1 :=
      (hBm x hx).trans (Real.rpow_le_one_of_one_le_of_nonpos hT1 (by linarith))
    have hLt : (L x.1).im ≤ ‖LinearMap.toContinuousLinearMap L‖ := by
      calc (L x.1).im ≤ |(L x.1).im| := le_abs_self _
        _ ≤ ‖L x.1‖ := Complex.abs_im_le_norm _
        _ = ‖(LinearMap.toContinuousLinearMap L) x.1‖ := rfl
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * ‖x.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
        _ = ‖LinearMap.toContinuousLinearMap L‖ := mul_one _
    have hIx := hIm x hx
    rw [Complex.add_im, Complex.add_im] at hIx
    unfold LogSquaredSeq at hIx
    exact key_ineq _ _ _ _ _ _ (norm_nonneg _) hLt hLm hIx
  · refine ⟨?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    · have h0 : (fun w : (Fin 0 → ℂ) × (Fin 1 → ℂ) × (Fin N → ℂ) =>
          w.2.1 0 * ee (L w.2.2)) 0 = 0 := by simp
      exact AnalyticAt.comp_of_eq (hφ 0 (Metric.mem_ball_self one_pos))
        ((analyticAt_nu 0 0).mul (analyticAt_expTwoPiI_linearMap L 0)) h0
    · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
      simp only [Par.arg, Par.nu, parIm, one_mul]
      rw [expTwoPiI_add_eq_mul₂, expTwoPiI_add_eq_mul₂]
      ring_nf

theorem case_q {N ℓ : ℕ} (T : ℕ → ℝ) (hT : TT T) (S : Seq N ℓ)
    (ζ0 : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (φ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 1))
    (hq : ∀ᶠ m in Hy, ‖ee (ζ0 m)‖ ≤ 1 / 2) :
    InF T S (fun m x => φ (ee (ζ0 m + L x.1 +
      ∑ i, (((0 : Fin ℓ → ℚ) i : ℚ) : ℂ) * x.2 i))) := by
  have hev : ∀ᶠ m in Hy, ee (ζ0 m) ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
    filter_upwards [hq] with m hm
    simpa using hm
  obtain ⟨qs, hqs, hlim⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).ultrafilter_le_nhds
    (Ultrafilter.map (fun m => ee (ζ0 m)) (hyperfilter ℕ))
    (by rw [Ultrafilter.coe_map]; exact Filter.le_principal_iff.mpr (Filter.mem_map.mpr hev))
  have ht : Tendsto (fun m => ee (ζ0 m)) Hy (𝓝 qs) := by
    rw [Ultrafilter.coe_map] at hlim
    exact hlim
  have hqs1 : qs ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall] at hqs
    rw [Metric.mem_ball]
    linarith
  refine ⟨singleLimitParameter (fun m => ee (ζ0 m)) qs ht, (fun w : (Fin 1 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
    φ ((qs + w.1 0) * ee (L w.2.2))), ?_, ?_⟩
  · intro C
    refine Filter.Eventually.of_forall fun m x _ => ?_
    have hParameterPos : 0 < T m := by linarith [hT.2 m]
    show ‖(singleLimitParameter (fun m => ee (ζ0 m)) qs ht).nu m x.2‖ ≤ T m ^ (-C)
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hParameterPos.le _)]
    intro j
    exact j.elim0
  · refine ⟨?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    · have h0 : (fun w : (Fin 1 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
          (qs + w.1 0) * ee (L w.2.2)) 0 = qs := by simp [expTwoPiI_zero₃]
      exact AnalyticAt.comp_of_eq (hφ qs hqs1)
        ((analyticAt_const.add (analyticAt_lam 0 0)).mul (analyticAt_expTwoPiI_linearMap L 0)) h0
    · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
      simp only [Par.arg, singleLimitParameter, one_mul, Pi.zero_apply, Rat.cast_zero, zero_mul,
        Finset.sum_const_zero, add_zero, add_sub_cancel]
      rw [expTwoPiI_add_eq_mul₂]

end

end ZilberPinkModular.GL.ExponentialCompositionClass

namespace ZilberPinkModular.GL

open ZilberPinkModular.F

theorem exponential_composition_mem_class : ZilberPinkModular.GL.G3q := by
  intro N ℓ T hT S hB ζ0 L κ' φ hφ h
  rcases h with ⟨hκ, hq⟩ | hI
  · subst hκ
    exact ExponentialCompositionClass.case_q T hT S ζ0 L φ hφ hq
  · exact ExponentialCompositionClass.case_im T hT S hB ζ0 L κ' φ hφ hI

end ZilberPinkModular.GL
