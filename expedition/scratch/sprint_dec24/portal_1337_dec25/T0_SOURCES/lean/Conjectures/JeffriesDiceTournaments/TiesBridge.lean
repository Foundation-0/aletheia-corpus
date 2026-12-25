import Conjectures.JeffriesDiceTournaments.TiesGlobal
import Conjectures.JeffriesDiceTournaments.TiesGen
import Mathlib.Tactic

open Complex Filter Topology Set

namespace JeffriesDiceTournaments.Ties

section RealF
variable (R : Finset ℤ) (q : ℤ → ℝ) (μ : ℝ)

/-- The real centered moment generating function. -/
noncomputable def Fr (t : ℝ) : ℝ := ∑ y ∈ R, q y * Real.exp (((y : ℝ) - μ) * t)
noncomputable def Fr1 (t : ℝ) : ℝ := ∑ y ∈ R, q y * (((y : ℝ) - μ) * Real.exp (((y : ℝ) - μ) * t))
noncomputable def Fr2 (t : ℝ) : ℝ :=
  ∑ y ∈ R, q y * (((y : ℝ) - μ) ^ 2 * Real.exp (((y : ℝ) - μ) * t))

theorem hasDerivAt_exp_lin (b t : ℝ) :
    HasDerivAt (fun t => Real.exp (b * t)) (b * Real.exp (b * t)) t := by
  have := ((hasDerivAt_id t).const_mul b).exp
  simpa [mul_comm] using this

theorem hasDerivAt_Fr (t : ℝ) : HasDerivAt (Fr R q μ) (Fr1 R q μ t) t := by
  unfold Fr Fr1
  have := HasDerivAt.fun_sum (u := R) (A := fun y t => q y * Real.exp (((y : ℝ) - μ) * t))
    (A' := fun y => q y * (((y : ℝ) - μ) * Real.exp (((y : ℝ) - μ) * t)))
    (fun y _ => (hasDerivAt_exp_lin _ t).const_mul (q y))
  simpa using this

theorem hasDerivAt_Fr1 (t : ℝ) : HasDerivAt (Fr1 R q μ) (Fr2 R q μ t) t := by
  unfold Fr1 Fr2
  have := HasDerivAt.fun_sum (u := R) (A := fun y t => q y * (((y : ℝ) - μ) * Real.exp (((y : ℝ) - μ) * t)))
    (A' := fun y => q y * (((y : ℝ) - μ) ^ 2 * Real.exp (((y : ℝ) - μ) * t)))
    (fun y _ => ((hasDerivAt_exp_lin _ t).const_mul (((y : ℝ) - μ))).const_mul (q y) |>.congr_deriv (by ring))
  simpa using this

theorem deriv_Fr (t : ℝ) : deriv (Fr R q μ) t = Fr1 R q μ t := (hasDerivAt_Fr R q μ t).deriv

theorem analyticAt_Fr (t : ℝ) : AnalyticAt ℝ (Fr R q μ) t := by
  unfold Fr
  have : ∀ y ∈ R, AnalyticAt ℝ (fun t : ℝ => q y * Real.exp (((y : ℝ) - μ) * t)) t := fun y _ =>
    analyticAt_const.mul (analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id))
  simpa using Finset.analyticAt_fun_sum R this

theorem Fcx_ofReal' (t : ℝ) : Fcx R q μ (t : ℂ) = (Fr R q μ t : ℂ) := by
  unfold Fcx Fr
  push_cast
  refine Finset.sum_congr rfl fun y _ => ?_
  rfl


theorem Fr_zero (hsum : ∑ y ∈ R, q y = 1) : Fr R q μ 0 = 1 := by
  simp [Fr, hsum]

theorem Fr1_zero (hmean : ∑ y ∈ R, q y * ((y : ℝ) - μ) = 0) : Fr1 R q μ 0 = 0 := by
  simp only [Fr1, mul_zero, Real.exp_zero, mul_one]; exact hmean

theorem Fr2_pos (hn : ∀ z, 0 ≤ q z) (hvar : 0 < ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2) (t : ℝ) :
    0 < Fr2 R q μ t := by
  unfold Fr2
  apply Finset.sum_pos'
  · intro y _; have := Real.exp_pos (((y : ℝ) - μ) * t); have := hn y; positivity
  · by_contra hcon
    push Not at hcon
    have h1 : ∀ y ∈ R, q y * ((y : ℝ) - μ) ^ 2 ≤ 0 := by
      intro y hy
      have h := hcon y hy
      have he := Real.exp_pos (((y : ℝ) - μ) * t)
      have : q y * (((y : ℝ) - μ) ^ 2 * Real.exp (((y : ℝ) - μ) * t)) =
          (q y * ((y : ℝ) - μ) ^ 2) * Real.exp (((y : ℝ) - μ) * t) := by ring
      rw [this] at h
      by_contra hh; push Not at hh
      nlinarith [mul_pos hh he]
    linarith [Finset.sum_nonpos h1]

theorem Fr1_neg_pos (hn : ∀ z, 0 ≤ q z) (hmean : ∑ y ∈ R, q y * ((y : ℝ) - μ) = 0)
    (hvar : 0 < ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2) :
    (∀ t, t < 0 → Fr1 R q μ t < 0) ∧ (∀ t, 0 < t → 0 < Fr1 R q μ t) := by
  have hmono : StrictMono (Fr1 R q μ) :=
    strictMono_of_deriv_pos (fun t => by rw [(hasDerivAt_Fr1 R q μ t).deriv]; exact Fr2_pos R q μ hn hvar t)
  have h0 := Fr1_zero R q μ hmean
  exact ⟨fun t ht => by have := hmono ht; rw [h0] at this; exact this,
    fun t ht => by have := hmono ht; rw [h0] at this; exact this⟩

theorem exists_pos_support (hn : ∀ z, 0 ≤ q z) (hmean : ∑ y ∈ R, q y * ((y : ℝ) - μ) = 0)
    (hvar : 0 < ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2) :
    (∃ y ∈ R, 0 < q y ∧ 0 < (y : ℝ) - μ) ∧ (∃ y ∈ R, 0 < q y ∧ (y : ℝ) - μ < 0) := by
  constructor
  · by_contra h
    push Not at h
    have hle : ∀ y ∈ R, q y * ((y : ℝ) - μ) ≤ 0 := by
      intro y hy
      rcases (hn y).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · exact mul_nonpos_of_nonneg_of_nonpos h0.le (h y hy h0)
    have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).mp hmean
    have : ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2 = 0 :=
      Finset.sum_eq_zero fun y hy => by
        have := hz y hy
        calc q y * ((y : ℝ) - μ) ^ 2 = (q y * ((y : ℝ) - μ)) * ((y : ℝ) - μ) := by ring
          _ = 0 := by rw [this]; ring
    linarith
  · by_contra h
    push Not at h
    have hle : ∀ y ∈ R, 0 ≤ q y * ((y : ℝ) - μ) := by
      intro y hy
      rcases (hn y).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · exact mul_nonneg h0.le (h y hy h0)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hle).mp hmean
    have : ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2 = 0 :=
      Finset.sum_eq_zero fun y hy => by
        have := hz y hy
        calc q y * ((y : ℝ) - μ) ^ 2 = (q y * ((y : ℝ) - μ)) * ((y : ℝ) - μ) := by ring
          _ = 0 := by rw [this]; ring
    linarith

theorem Fr_ge_term (hn : ∀ z, 0 ≤ q z) {y : ℤ} (hy : y ∈ R) (t : ℝ) :
    q y * Real.exp (((y : ℝ) - μ) * t) ≤ Fr R q μ t := by
  unfold Fr
  exact Finset.single_le_sum (f := fun y => q y * Real.exp (((y : ℝ) - μ) * t))
    (fun y _ => mul_nonneg (hn y) (Real.exp_pos _).le) hy

theorem conv_Fr (hn : ∀ z, 0 ≤ q z) (hsum : ∑ y ∈ R, q y = 1)
    (hmean : ∑ y ∈ R, q y * ((y : ℝ) - μ) = 0)
    (hvar : 0 < ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2) : Conv (Fr R q μ) := by
  obtain ⟨hneg, hpos⟩ := Fr1_neg_pos R q μ hn hmean hvar
  obtain ⟨⟨yp, hyp, hqp, hbp⟩, ⟨ym, hym, hqm, hbm⟩⟩ := exists_pos_support R q μ hn hmean hvar
  refine ⟨analyticAt_Fr R q μ, Fr_zero R q μ hsum, fun u hu => ?_, fun u hu => ?_, ?_, ?_⟩
  · rw [deriv_Fr]; exact hneg u hu
  · rw [deriv_Fr]; exact hpos u hu
  · refine tendsto_atTop_mono (fun t => Fr_ge_term R q μ hn hyp t) ?_
    refine Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hbp) |>.const_mul_atTop hqp
  · refine tendsto_atTop_mono (fun t => Fr_ge_term R q μ hn hym t) ?_
    refine Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atBot_of_neg hbm) |>.const_mul_atTop hqm


theorem deriv_Fcx_ofReal (t : ℝ) : deriv (Fcx R q μ) (t : ℂ) = (Fr1 R q μ t : ℂ) := by
  have hd : HasDerivAt (Fcx R q μ) (deriv (Fcx R q μ) (t : ℂ)) (t : ℂ) :=
    (differentiable_Fcx R q μ (t : ℂ)).hasDerivAt
  have h1 : HasDerivAt (fun y : ℝ => Fcx R q μ (y : ℂ)) (deriv (Fcx R q μ) (t : ℂ)) t :=
    hd.comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => ((Fr R q μ y : ℝ) : ℂ)) ((Fr1 R q μ t : ℝ) : ℂ) t :=
    (hasDerivAt_Fr R q μ t).ofReal_comp
  have h3 : (fun y : ℝ => Fcx R q μ (y : ℂ)) = fun y : ℝ => ((Fr R q μ y : ℝ) : ℂ) := by
    funext y; exact Fcx_ofReal' R q μ y
  rw [h3] at h1
  exact h1.unique h2

end RealF

set_option linter.deprecated false in
theorem Kb_ofReal {β : ℝ} (hβ : β ≠ 0) {t : ℝ} (ht : t ≠ 0) : Kb β (t : ℂ) = (kbR β t : ℂ) := by
  unfold Kb Kc kbR
  have h1 : Real.exp t - 1 ≠ 0 := exp_sub_one_ne ht
  have h1' : Complex.exp (t : ℂ) - 1 ≠ 0 := by
    have : ((Real.exp t - 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1
    simpa using this
  rw [if_pos hβ]
  push_cast
  have e : Complex.exp ((1 - (β:ℂ)) * t) = Complex.exp t * Complex.exp (-(β:ℂ) * t) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [e]
  field_simp
  ring

section Bridge
variable (R : Finset ℤ) (q : ℤ → ℝ) (μ : ℝ)

theorem deriv_Fcx_s {s : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0)
    (hFs : ∀ᶠ v in 𝓝 (0:ℂ), Fcx R q μ (s v) = 1 + v ^ 2) :
    ∀ᶠ v in 𝓝 (0:ℂ), deriv (Fcx R q μ) (s v) * deriv s v = 2 * v := by
  filter_upwards [hsa.eventually_analyticAt, hFs.eventually_nhds] with v hv hFv
  have h1 : HasDerivAt (fun x => Fcx R q μ (s x)) (deriv (Fcx R q μ) (s v) * deriv s v) v :=
    HasDerivAt.comp v (differentiable_Fcx R q μ (s v)).hasDerivAt hv.differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun x : ℂ => 1 + x ^ 2) (2 * v) v := by
    have := ((hasDerivAt_pow 2 v).const_add 1)
    simpa using this
  have h3 : HasDerivAt (fun x => Fcx R q μ (s x)) (2 * v) v :=
    h2.congr_of_eventuallyEq hFv
  exact h1.unique h3

theorem Qc_s {β : ℝ} {s Γ : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0)
    (hFs : ∀ᶠ v in 𝓝 (0:ℂ), Fcx R q μ (s v) = 1 + v ^ 2)
    (hK : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Kb β (s v) * deriv s v = 2 / v + Γ v) :
    ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 →
      Kb β (s v) / deriv (Fcx R q μ) (s v) = (2 / v + Γ v) / (2 * v) := by
  filter_upwards [deriv_Fcx_s R q μ hsa hFs, hK] with v h1 h2 hv
  have hs' : deriv s v ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; exact mul_ne_zero two_ne_zero hv h1.symm
  have hF' : deriv (Fcx R q μ) (s v) ≠ 0 := by
    intro h; rw [h, zero_mul] at h1; exact mul_ne_zero two_ne_zero hv h1.symm
  rw [← h2 hv, ← h1]
  field_simp

theorem w_real_pos {w : ℂ → ℂ} {c : ℝ} (hc : 0 < c) (hwd : HasDerivAt w (c : ℂ) 0)
    (hw0 : w 0 = 0) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < (w (u : ℂ)).re := by
  have h1 : HasDerivAt (fun y : ℝ => w (y : ℂ)) (c : ℂ) 0 := by
    have := hwd.comp_ofReal (z := (0:ℝ))
    simpa using this
  have h2 := h1.tendsto_slope_zero_right
  have h3 := (Complex.continuous_re.tendsto _).comp h2
  have h4 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (t⁻¹ • (w ((0 + t : ℝ) : ℂ) - w ((0:ℝ):ℂ))).re := by
    refine h3.eventually (lt_mem_nhds ?_)
    simpa using hc
  filter_upwards [h4, self_mem_nhdsWithin] with t ht ht0
  have ht0' : 0 < t := ht0
  simp only [zero_add, Complex.ofReal_zero, hw0, sub_zero, Complex.real_smul] at ht
  rw [show ((t⁻¹ : ℝ) : ℂ) * w t = ((t⁻¹ : ℝ) : ℂ) * w t from rfl, Complex.re_ofReal_mul] at ht
  exact pos_of_mul_pos_right ht (inv_pos.mpr ht0').le

theorem hloc_of_odd {R : Finset ℤ} {q : ℤ → ℝ} {μ : ℝ} (hn : ∀ z, 0 ≤ q z)
    (hsum : ∑ y ∈ R, q y = 1) (hmean : ∑ y ∈ R, q y * ((y : ℝ) - μ) = 0)
    (hvar : 0 < ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2) {β : ℝ} (h0 : 0 < β)
    {s Γ : ℂ → ℂ} (hf : LocalFactsG (Kb β) R q μ s Γ)
    (hodd : ∀ᶠ v in 𝓝 (0:ℂ), Γ (-v) = -Γ v) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), kbR β u / deriv (Fr R q μ) u =
      kbR β (sig (Fr R q μ) u) / deriv (Fr R q μ) (sig (Fr R q μ) u) := by
  obtain ⟨hsa, hs0, hds0, hΓa, hsc, hFs, hK, w, c, hc, hwa, hw0, hwd, hFw, hws, hsw, hwc⟩ := hf
  have hF := conv_Fr R q μ hn hsum hmean hvar
  have hA := Qc_s R q μ hsa hFs hK
  have hneg : Tendsto (fun v : ℂ => -v) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℂ))
  have hev : ∀ᶠ v in 𝓝 (0:ℂ),
      (v ≠ 0 → Kb β (s v) / deriv (Fcx R q μ) (s v) = (2 / v + Γ v) / (2 * v)) ∧
      (-v ≠ 0 → Kb β (s (-v)) / deriv (Fcx R q μ) (s (-v)) = (2 / (-v) + Γ (-v)) / (2 * (-v))) ∧
      Γ (-v) = -Γ v ∧ w (s v) = v ∧ w (s (-v)) = -v ∧ Fcx R q μ (s v) = 1 + v ^ 2 ∧
      Fcx R q μ (s (-v)) = 1 + (-v) ^ 2 ∧ s (starRingEnd ℂ (-v)) = starRingEnd ℂ (s (-v)) := by
    filter_upwards [hA, hneg.eventually hA, hodd, hws, hneg.eventually hws, hFs,
      hneg.eventually hFs, hneg.eventually hsc] with v a1 a2 a3 a4 a5 a6 a7 a8
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  have hx0 : Tendsto (fun u : ℝ => w (u : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have := hwa.continuousAt.tendsto.comp this
    rw [hw0] at this
    exact this
  have hu0 : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hwd' : HasDerivAt w (c : ℂ) 0 := by
    have := hwa.differentiableAt.hasDerivAt; rwa [hwd] at this
  filter_upwards [hx0.eventually hev, hu0.eventually hsw, hu0.eventually hwc,
    w_real_pos hc hwd' hw0, self_mem_nhdsWithin] with u e1 e2 e3 e4 e5
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := e1
  have hu : 0 < u := e5
  set x := w (u : ℂ) with hx
  -- x is real
  have hxc : starRingEnd ℂ x = x := by
    rw [hx, ← e3, Complex.conj_ofReal]
  obtain ⟨xr, hxr⟩ := Complex.conj_eq_iff_real.mp hxc
  have hxpos : 0 < xr := by
    have : x.re = xr := by rw [hxr]; simp
    rw [← this]; exact e4
  have hxne : x ≠ 0 := by rw [hxr]; exact_mod_cast hxpos.ne'
  have hnxne : -x ≠ 0 := neg_ne_zero.mpr hxne
  -- the partner is real
  set y := s (-x) with hy
  have hyc : starRingEnd ℂ y = y := by
    have hcx : starRingEnd ℂ (-x) = -x := by rw [map_neg, hxc]
    rw [hcx] at q8
    exact q8.symm
  obtain ⟨ρ, hρ⟩ := Complex.conj_eq_iff_real.mp hyc
  have hFρ : Fr R q μ ρ = Fr R q μ u := by
    have h1 : Fcx R q μ (ρ : ℂ) = Fcx R q μ (u : ℂ) := by
      rw [← hρ, ← e2]
      have : Fcx R q μ (s x) = 1 + x ^ 2 := q6
      rw [this]
      have := q7; rw [neg_sq] at this; exact this
    rw [Fcx_ofReal', Fcx_ofReal'] at h1
    exact_mod_cast h1
  have hρneg : ρ < 0 := by
    by_contra hcon
    push Not at hcon
    rcases hcon.eq_or_lt with h | h
    · -- ρ = 0
      have := hF.one_lt hu
      rw [← hFρ, ← h, hF.zero] at this
      exact lt_irrefl _ this
    · have : ρ = u := hF.strictMonoOn.injOn (show ρ ∈ Ici 0 from h.le) (show u ∈ Ici 0 from hu.le) hFρ
      have hsx : y = s x := by rw [hρ, this, ← e2]
      have hxx : -x = x := calc -x = w y := q5.symm
        _ = w (s x) := by rw [hsx]
        _ = x := q4
      apply hxne; linear_combination (-1/2 : ℂ) * hxx
  have hsig : sig (Fr R q μ) u = ρ := hF.sig_eq hu hρneg hFρ
  rw [hsig]
  -- the complex relation
  have hrel : Kb β (s x) / deriv (Fcx R q μ) (s x) = Kb β (s (-x)) / deriv (Fcx R q μ) (s (-x)) := by
    rw [q1 hxne, q2 hnxne, q3]
    field_simp
    ring
  rw [e2, ← hy, hρ] at hrel
  have hρne : ρ ≠ 0 := hρneg.ne
  rw [Kb_ofReal h0.ne' hu.ne', Kb_ofReal h0.ne' hρne, deriv_Fcx_ofReal, deriv_Fcx_ofReal] at hrel
  rw [deriv_Fr, deriv_Fr]
  exact_mod_cast hrel

theorem Gamma_conj_gen {Kern : ℂ → ℂ} (hKc : ∀ u, Kern (starRingEnd ℂ u) = starRingEnd ℂ (Kern u))
    {s Γ : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0)
    (hc : ∀ᶠ v in 𝓝 (0:ℂ), s (starRingEnd ℂ v) = starRingEnd ℂ (s v))
    (hG : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Kern (s v) * deriv s v = 2 / v + Γ v) :
    ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Γ (starRingEnd ℂ v) = starRingEnd ℂ (Γ v) := by
  have hconj : Tendsto (fun v : ℂ => starRingEnd ℂ v) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_conj.tendsto 0)
  filter_upwards [hG, hconj.eventually hG, hc, deriv_conj_symm hsa hc] with v h1 h2 h3 h4 hv
  have hv' : starRingEnd ℂ v ≠ 0 := by simpa using hv
  have e1 := h1 hv
  have e2 := h2 hv'
  rw [h3, h4, hKc] at e2
  have : Γ v = Kern (s v) * deriv s v - 2 / v := by linear_combination -e1
  have h5 : Γ (starRingEnd ℂ v) = starRingEnd ℂ (Kern (s v)) * starRingEnd ℂ (deriv s v) -
      2 / starRingEnd ℂ v := by
    linear_combination -e2
  rw [h5, this]; simp [map_sub, map_mul, map_div₀, map_ofNat]

theorem exists_g_real {R : Finset ℤ} {q : ℤ → ℝ} {μ : ℝ} {w : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (hwa : AnalyticAt ℂ w 0) (hw0 : w 0 = 0) (hwd : deriv w 0 = (c : ℂ))
    (hFw : ∀ u, Fcx R q μ u = 1 + w u ^ 2) :
    ∃ g : ℝ → ℝ, ContinuousAt g 0 ∧ 0 < g 0 ∧ ∀ t, Fr R q μ t = 1 + t ^ 2 * g t := by
  obtain ⟨w1, hw1a, hw10, hw1⟩ := exists_divisor hwa hw0
  refine ⟨fun t => (w1 (t : ℂ) ^ 2).re, ?_, ?_, fun t => ?_⟩
  · have : ContinuousAt (fun t : ℝ => w1 (t : ℂ)) 0 :=
      ContinuousAt.comp (g := w1) (f := fun t : ℝ => (t : ℂ)) (by simpa using hw1a.continuousAt)
        Complex.continuous_ofReal.continuousAt
    exact Complex.continuous_re.continuousAt.comp (this.pow 2)
  · simp only [Complex.ofReal_zero, hw10, hwd]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]; positivity
  · have h := hFw (t : ℂ)
    rw [Fcx_ofReal', hw1] at h
    have h2 := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.add_re, Complex.one_re] at h2
    rw [h2, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem exists_M_r {β : ℝ} (hβ : β ≠ 0) :
    ∃ M r : ℝ, 0 < r ∧ ∀ t : ℝ, -r ≤ t → t < 0 → |kbR β t - 2 / t| ≤ M := by
  obtain ⟨k, hka, hk⟩ := Kb_pole β
  have hev : ∀ᶠ z in 𝓝 (0:ℂ), ‖k z‖ < ‖k 0‖ + 1 :=
    (hka.continuousAt.norm).eventually (gt_mem_nhds (lt_add_one ‖k 0‖))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨‖k 0‖ + 1, r / 2, by positivity, fun t h1 h2 => ?_⟩
  have htne : t ≠ 0 := h2.ne
  have hex : Complex.exp (t : ℂ) ≠ 1 := by
    rw [← Complex.ofReal_exp]
    intro h
    have : Real.exp t = 1 := by exact_mod_cast h
    exact exp_sub_one_ne htne (by linarith)
  have h3 := hk (t : ℂ) (by exact_mod_cast htne) hex
  rw [Kb_ofReal hβ htne] at h3
  have h4 : ((kbR β t - 2 / t : ℝ) : ℂ) = k (t : ℂ) := by push_cast; linear_combination h3
  have hdist : dist (t : ℂ) 0 < r := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_neg h2]; linarith
  have := hball hdist
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h4]
  exact this.le

theorem generic_false {R : Finset ℤ} {q : ℤ → ℝ} {μ : ℝ} (hn : ∀ z, 0 ≤ q z)
    (hsum : ∑ y ∈ R, q y = 1) (hmean : ∑ y ∈ R, q y * ((y : ℝ) - μ) = 0)
    (hvar : 0 < ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2) {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hne : β ≠ 1 / 2) {s Γ : ℂ → ℂ} (hf : LocalFactsG (Kb β) R q μ s Γ)
    (hvan : ∀ᶠ x : ℝ in 𝓝 0, (I * Γ (I * (x : ℂ))).im = 0) : False := by
  have hf' := hf
  obtain ⟨hsa, hs0, hds0, hΓa, hsc, hFs, hK, w, c, hc, hwa, hw0, hwd, hFw, hws, hsw, hwc⟩ := hf'
  have hΓc := Gamma_conj_gen (fun u => Kb_conj β u) hsa hsc hK
  have hodd := Gamma_odd hΓa hΓc hvan
  have hloc := hloc_of_odd hn hsum hmean hvar h0 hf hodd
  obtain ⟨g, hg, hg0, hFg⟩ := exists_g_real (R := R) (q := q) (μ := μ) hc hwa hw0 hwd hFw
  obtain ⟨M, r, hr, hM⟩ := exists_M_r h0.ne'
  exact global_contra (conv_Fr R q μ hn hsum hmean hvar) h0 h1 hne hr hM hg hg0 hFg hloc

end Bridge
end JeffriesDiceTournaments.Ties
