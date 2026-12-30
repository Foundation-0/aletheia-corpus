import Mathlib
import ZilberPink.ModularCurves.LocalBranches.Statements
import ZilberPink.ModularCurves.LocalBranches.LocalInverse
import ZilberPink.ModularCurves.JInvariant.Surjectivity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.P

open Filter Topology

noncomputable section

namespace JInvariantLift

theorem expTwoPiI_ne_zero_lifting (u : ℂ) : ee u ≠ 0 := Complex.exp_ne_zero _

theorem expTwoPiI_add_lifting (a b : ℂ) : ee (a + b) = ee a * ee b := by
  unfold ee
  rw [mul_add, Complex.exp_add]

theorem qParamOne_natMul_eq_pow_lifting (n : ℕ) (u : ℂ) : ee ((n : ℂ) * u) = ee u ^ n := by
  unfold ee
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem exists_im_bound_of_eventually_nhds_zero {P : ℂ → Prop} (hP : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∃ Y0 : ℝ, ∀ u : ℂ, Y0 ≤ u.im → P (ee u) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hP
  refine ⟨-Real.log ε / (2 * Real.pi) + 1, fun u hu => hball ?_⟩
  rw [dist_zero_right, norm_expTwoPiI₄]
  have hpos : 0 < 2 * Real.pi := by positivity
  have h1 : -Real.log ε / (2 * Real.pi) < u.im := by linarith
  rw [div_lt_iff₀ hpos] at h1
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp (Real.log ε) :=
        Real.exp_lt_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

theorem eventually_ee' {P : ℂ → Prop} (hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P s) :
    ∃ Y0 : ℝ, ∀ u : ℂ, Y0 ≤ u.im → P (ee u) := by
  obtain ⟨Y0, hY⟩ := exists_im_bound_of_eventually_nhds_zero (eventually_nhdsWithin_iff.mp hP)
  exact ⟨Y0, fun u hu => hY u hu (expTwoPiI_ne_zero_lifting u)⟩

theorem tendsto_pow_punct (N : ℕ) (hN : N ≠ 0) :
    Tendsto (fun s : ℂ => s ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (tendsto_pow_nhds_zero_complex N hN).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_ne_zero N hs

theorem ratio_cases (a b : ℂ → ℂ) (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (hbne : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), b z = 0) :
    (∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), a s / b s = y s) ∨
      ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = 0 ∧
        ∀ᶠ s in 𝓝[≠] (0 : ℂ), y s ≠ 0 ∧ a s / b s = (y s)⁻¹ := by
  obtain ⟨q, ub, hub, hub0, hbq⟩ := hb.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hbne
  have hub' : ∀ᶠ s in 𝓝 (0 : ℂ), ub s ≠ 0 := hub.continuousAt.eventually_ne hub0
  by_cases haz : ∀ᶠ z in 𝓝 (0 : ℂ), a z = 0
  · left
    refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [nhdsWithin_le_nhds haz] with s hs
    rw [hs, zero_div]
  obtain ⟨p, ua, hua, hua0, hap⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr haz
  have hua' : ∀ᶠ s in 𝓝 (0 : ℂ), ua s ≠ 0 := hua.continuousAt.eventually_ne hua0
  rcases le_or_gt q p with hqp | hpq
  · left
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqp
    refine ⟨fun s => s ^ d * ua s / ub s, ((analyticAt_id.pow d).mul hua).div hub hub0, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hap, nhdsWithin_le_nhds hbq, nhdsWithin_le_nhds hub',
      self_mem_nhdsWithin] with s h1 h2 h3 h4
    have h4' : s ≠ 0 := h4
    rw [h1, h2]
    simp only [sub_zero, smul_eq_mul, pow_add]
    field_simp
  · right
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hpq
    refine ⟨fun s => s ^ (d + 1) * ub s / ua s, ((analyticAt_id.pow (d + 1)).mul hub).div hua
      hua0, by simp, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hap, nhdsWithin_le_nhds hbq, nhdsWithin_le_nhds hub',
      nhdsWithin_le_nhds hua', self_mem_nhdsWithin] with s h1 h2 h3 h3' h4
    have h4' : s ≠ 0 := h4
    refine ⟨by simp [h4', h3, h3'], ?_⟩
    rw [h1, h2]
    simp only [sub_zero, smul_eq_mul]
    rw [show p + d + 1 = p + (d + 1) by ring, pow_add]
    field_simp

theorem exists_log (w : ℂ → ℂ) (hw : AnalyticAt ℂ w 0) (hw0 : w 0 ≠ 0) :
    ∃ φ0 : ℂ → ℂ, AnalyticAt ℂ φ0 0 ∧ ∀ᶠ s in 𝓝 0, ee (φ0 s) = w s := by
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨fun s => (Complex.log (w 0) + Complex.log (w s / w 0)) / (2 * Real.pi * Complex.I),
    ?_, ?_⟩
  · apply AnalyticAt.div _ analyticAt_const h2
    apply analyticAt_const.add
    apply AnalyticAt.clog (hw.div analyticAt_const hw0)
    show w 0 / w 0 ∈ Complex.slitPlane
    rw [div_self hw0]
    exact Complex.one_mem_slitPlane
  · filter_upwards [hw.continuousAt.eventually_ne hw0] with s hs
    unfold ee
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((Complex.log (w 0) + Complex.log (w s / w 0)) /
        (2 * Real.pi * Complex.I)) = Complex.log (w 0) + Complex.log (w s / w 0) by
      field_simp]
    rw [Complex.exp_add, Complex.exp_log hw0, Complex.exp_log (div_ne_zero hs hw0)]
    field_simp

theorem hc_isOpen : IsOpen UpperHalfPlaneSet₅ := isOpen_lt continuous_const Complex.continuous_im

theorem hc_isPreconnected : IsPreconnected UpperHalfPlaneSet₅ := by
  have h := (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  have e : {w : ℂ | (0 : ℝ) < Complex.imLm w} = UpperHalfPlaneSet₅ := by
    ext w
    simp [UpperHalfPlaneSet₅]
  rwa [e] at h

theorem im_ofReal_mul_I (y : ℝ) : ((y : ℂ) * Complex.I).im = y := by simp

theorem lift_case1 (hJ1 : J1) (hJ2 : J2) (L y : ℂ → ℂ) (hy : AnalyticAt ℂ y 0)
    (hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), L s = y s) :
    ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : O), (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ Y0 : ℝ,
      ∀ u : ℂ, Y0 ≤ u.im → L (ee u ^ ((e * m : ℕ+) : ℕ)) = modularJComplex₂ ((e' : ℂ) * u + fn φ (ee u)) := by
  obtain ⟨τ0, hτ0⟩ := hJ2 (y 0)
  set z0 : ℂ := (τ0 : ℂ) with hz0def
  have hz0 : z0 ∈ UpperHalfPlaneSet₅ := by
    show 0 < (τ0 : ℂ).im
    simpa using τ0.im_pos
  have hAn : AnalyticOnNhd ℂ modularJComplex₂ UpperHalfPlaneSet₅ := hJ1.1.1.analyticOnNhd hc_isOpen
  have hjz0 : modularJComplex₂ z0 = y 0 := by rw [hz0def, jC_coe_eq_jF, hτ0]
  have hH : AnalyticAt ℂ (fun t => modularJComplex₂ (z0 + t) - y 0) 0 := by
    have h1 : AnalyticAt ℂ (fun t : ℂ => z0 + t) 0 := by fun_prop
    exact ((hAn z0 hz0).comp_of_eq h1 (by simp)).sub analyticAt_const
  have hH0 : modularJComplex₂ (z0 + 0) - y 0 = 0 := by rw [add_zero, hjz0, sub_self]
  have hne : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), modularJComplex₂ (z0 + t) - y 0 = 0 := by
    intro hz
    have hT : Tendsto (fun w => w - z0) (𝓝 z0) (𝓝 0) := by
      have h1 := ((continuous_sub_right z0).tendsto z0)
      rwa [sub_self] at h1
    have hev : modularJComplex₂ =ᶠ[𝓝 z0] fun _ => y 0 := by
      filter_upwards [hT.eventually hz] with w hw
      rw [show z0 + (w - z0) = w by ring, sub_eq_zero] at hw
      exact hw
    have hEq := hAn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc_isPreconnected
      hz0 hev
    obtain ⟨Y0, C, hY⟩ := hJ1.2.2.2.2.2
    set yv : ℝ := max (max Y0 1) ((C + Real.log ‖y 0‖ + 1) / (2 * Real.pi)) with hyv
    have hpos : 0 < 2 * Real.pi := by positivity
    have h1 : Y0 ≤ yv := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : 1 ≤ yv := le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : (C + Real.log ‖y 0‖ + 1) / (2 * Real.pi) ≤ yv := le_max_right _ _
    rw [div_le_iff₀ hpos] at h3
    have hmem : ((yv : ℂ) * Complex.I) ∈ UpperHalfPlaneSet₅ := by
      show 0 < ((yv : ℂ) * Complex.I).im
      rw [im_ofReal_mul_I]
      linarith
    have hb := (hY ((yv : ℂ) * Complex.I) (by rw [im_ofReal_mul_I]; exact h1)).2
    rw [hEq hmem, im_ofReal_mul_I] at hb
    linarith
  obtain ⟨m0, ψ, hψ, hψ0, hcomp⟩ := inv_fun (fun t => modularJComplex₂ (z0 + t) - y 0) (fun s => y s - y 0)
    hH (hy.sub analyticAt_const) hH0 (sub_self _) hne
  refine ⟨m0, fun m => ?_⟩
  have hφ : AnalyticAt ℂ (fun s => z0 + ψ (s ^ (m : ℕ))) 0 :=
    analyticAt_const.add (analyticAt_pow_comp ψ hψ m (PNat.ne_zero m))
  refine ⟨0, mkO _ hφ, Or.inr ?_, ?_⟩
  · rw [ev_mkO_eq_apply_zero]
    show 0 < (z0 + ψ ((0 : ℂ) ^ (m : ℕ))).im
    rw [zero_pow (PNat.ne_zero m), hψ0, add_zero]
    exact hz0
  have hN : ((m0 * m : ℕ+) : ℕ) = (m : ℕ) * (m0 : ℕ) := by rw [PNat.mul_coe, mul_comm]
  have hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ), L (s ^ ((m0 * m : ℕ+) : ℕ)) = modularJComplex₂ (fn (mkO _ hφ) s) := by
    filter_upwards [(tendsto_pow_punct _ (PNat.ne_zero (m0 * m))).eventually hL,
      nhdsWithin_le_nhds (fn_mkO_eventuallyEq _ hφ),
      nhdsWithin_le_nhds ((tendsto_pow_nhds_zero_complex (m : ℕ) (PNat.ne_zero m)).eventually hcomp)]
      with s h1 h2 h3
    rw [h1, h2]
    simp only [sub_left_inj] at h3
    rw [h3, ← pow_mul, hN]
  obtain ⟨Y0, hY0⟩ := eventually_ee' hP
  refine ⟨Y0, fun u hu => ?_⟩
  rw [Nat.cast_zero, zero_mul, zero_add]
  exact hY0 u hu

theorem lift_case2 (hJ1 : J1) (L y : ℂ → ℂ) (hy : AnalyticAt ℂ y 0) (hy0 : y 0 = 0)
    (hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), y s ≠ 0 ∧ L s = (y s)⁻¹) :
    ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : O), (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ Y0 : ℝ,
      ∀ u : ℂ, Y0 ≤ u.im → L (ee u ^ ((e * m : ℕ+) : ℕ)) = modularJComplex₂ ((e' : ℂ) * u + fn φ (ee u)) := by
  have hIan : AnalyticAt ℂ hInf 0 := hJ1.2.2.2.1
  have hI0 : hInf 0 = 0 := hJ1.2.2.2.2.1
  obtain ⟨Y0, C, hY⟩ := hJ1.2.2.2.2.2
  have hne : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), hInf z = 0 := by
    intro hz
    obtain ⟨Y1, hY1⟩ := exists_im_bound_of_eventually_nhds_zero hz
    have h1 : Y0 ≤ ((max Y0 Y1 : ℝ) * Complex.I : ℂ).im := by
      rw [im_ofReal_mul_I]; exact le_max_left _ _
    have h2 : Y1 ≤ ((max Y0 Y1 : ℝ) * Complex.I : ℂ).im := by
      rw [im_ofReal_mul_I]; exact le_max_right _ _
    have h3 := (hY _ h1).1
    rw [hY1 _ h2, mul_zero] at h3
    exact zero_ne_one h3
  obtain ⟨m0, ψ, hψ, hψ0, hcomp⟩ := inv_fun hInf y hIan hy hI0 hy0 hne
  have hψne : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), ψ z = 0 := by
    intro hz
    have hE : ∀ᶠ s in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [nhdsWithin_le_nhds hz, nhdsWithin_le_nhds hcomp,
        (tendsto_pow_punct _ (PNat.ne_zero m0)).eventually hL] with s h1 h2 h3
      rw [h1, hI0] at h2
      exact h3.1 h2.symm
    obtain ⟨_, h⟩ := hE.exists
    exact h
  obtain ⟨k, w, hw, hw0, hψw⟩ := hψ.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hψne
  have hk : k ≠ 0 := by
    rintro rfl
    have h1 := hψw.self_of_nhds
    rw [hψ0, sub_zero, pow_zero, one_smul] at h1
    exact hw0 h1.symm
  obtain ⟨φ0, hφ0, hee⟩ := exists_log w hw hw0
  refine ⟨m0, fun m => ?_⟩
  have hm : (m : ℕ) ≠ 0 := PNat.ne_zero m
  have hφ : AnalyticAt ℂ (fun s => φ0 (s ^ (m : ℕ))) 0 := analyticAt_pow_comp φ0 hφ0 m hm
  refine ⟨k * m, mkO _ hφ, Or.inl (Nat.pos_of_ne_zero (mul_ne_zero hk hm)), ?_⟩
  have hN : ((m0 * m : ℕ+) : ℕ) = (m : ℕ) * (m0 : ℕ) := by rw [PNat.mul_coe, mul_comm]
  set B : ℝ := ‖φ0 0‖ + 1 with hB
  have hbd : ∀ᶠ t in 𝓝 (0 : ℂ), ‖φ0 t‖ < B :=
    hφ0.continuousAt.norm.tendsto.eventually_lt_const (by rw [hB]; linarith)
  have hTm := tendsto_pow_nhds_zero_complex (m : ℕ) hm
  have hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      fn (mkO _ hφ) s = φ0 (s ^ (m : ℕ)) ∧
      ψ (s ^ (m : ℕ)) = (s ^ (m : ℕ) - 0) ^ k • w (s ^ (m : ℕ)) ∧
      ee (φ0 (s ^ (m : ℕ))) = w (s ^ (m : ℕ)) ∧
      hInf (ψ (s ^ (m : ℕ))) = y ((s ^ (m : ℕ)) ^ (m0 : ℕ)) ∧
      L (s ^ ((m0 * m : ℕ+) : ℕ)) = (y (s ^ ((m0 * m : ℕ+) : ℕ)))⁻¹ ∧
      ‖φ0 (s ^ (m : ℕ))‖ < B := by
    filter_upwards [nhdsWithin_le_nhds (fn_mkO_eventuallyEq _ hφ), nhdsWithin_le_nhds (hTm.eventually hψw),
      nhdsWithin_le_nhds (hTm.eventually hee), nhdsWithin_le_nhds (hTm.eventually hcomp),
      (tendsto_pow_punct _ (PNat.ne_zero (m0 * m))).eventually hL,
      nhdsWithin_le_nhds (hTm.eventually hbd)] with s h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5.2, h6⟩
  obtain ⟨Y1, hY1⟩ := eventually_ee' hP
  refine ⟨max (max Y1 0) (Y0 + B), fun u hu => ?_⟩
  have hu1 : Y1 ≤ u.im := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hu0 : 0 ≤ u.im := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu2 : Y0 + B ≤ u.im := le_trans (le_max_right _ _) hu
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hY1 u hu1
  set q := ee u with hq
  set z : ℂ := ((k * m : ℕ) : ℂ) * u + fn (mkO _ hφ) q with hz
  have hzee : ee z = ψ (q ^ (m : ℕ)) := by
    rw [hz, expTwoPiI_add_lifting, qParamOne_natMul_eq_pow_lifting, h1, h3, h2, ← hq, sub_zero, smul_eq_mul, ← pow_mul, mul_comm k]
  have hzim : Y0 ≤ z.im := by
    have e1 : z.im = ((k * m : ℕ) : ℝ) * u.im + (φ0 (q ^ (m : ℕ))).im := by
      rw [hz, h1, Complex.add_im, Complex.mul_im]
      simp
    have e2 : 1 ≤ ((k * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hk hm)
    have e3 : u.im ≤ ((k * m : ℕ) : ℝ) * u.im := le_mul_of_one_le_left hu0 e2
    have e4 : -‖φ0 (q ^ (m : ℕ))‖ ≤ (φ0 (q ^ (m : ℕ))).im :=
      neg_le_of_abs_le (Complex.abs_im_le_norm _)
    rw [e1]
    linarith
  have hj := (hY z hzim).1
  rw [hzee, h4, ← pow_mul, ← hN] at hj
  rw [h5]
  exact (eq_inv_of_mul_eq_one_left hj).symm

theorem lift_of_J (hJ1 : J1) (hJ2 : J2) : P3b := by
  intro a b hb
  obtain ⟨a', ha', hfa, -⟩ := exists_rep a
  obtain ⟨b', hb', hfb, -⟩ := exists_rep b
  have hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), fn a s / fn b s = a' s / b' s := by
    filter_upwards [nhdsWithin_le_nhds hfa, nhdsWithin_le_nhds hfb] with s h1 h2
    rw [h1, h2]
  rcases ratio_cases a' b' ha' hb' (not_eventually_zero b hb b' hfb) with
    ⟨y, hy, hr⟩ | ⟨y, hy, hy0, hr⟩
  · refine lift_case1 hJ1 hJ2 (fun s => fn a s / fn b s) y hy ?_
    filter_upwards [hL, hr] with s h1 h2
    exact h1.trans h2
  · refine lift_case2 hJ1 (fun s => fn a s / fn b s) y hy hy0 ?_
    filter_upwards [hL, hr] with s h1 h2
    exact ⟨h2.1, h1.trans h2.2⟩

end JInvariantLift

theorem local_branch_lifting_of (hJ1 : J1) (hJ2 : J2) : P3b := JInvariantLift.lift_of_J hJ1 hJ2

theorem P3_of_J (hJ1 : J1) (hJ2 : J2) : P3 := ⟨germ_local_inverse, local_branch_lifting_of hJ1 hJ2⟩

theorem local_branch_lifting : P3b := local_branch_lifting_of ZilberPinkModularCurves.J.J1_holds ZilberPinkModularCurves.J.J2_holds

theorem P3_holds : P3 := P3_of_J ZilberPinkModularCurves.J.J1_holds ZilberPinkModularCurves.J.J2_holds

end

end ZilberPinkModularCurves.P
