import Conjectures.JeffriesDiceTournaments.TiesKernelR
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open Filter Topology Set MeasureTheory intervalIntegral

namespace JeffriesDiceTournaments.Ties

theorem kbR_intervalIntegrable_neg (β : ℝ) {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    IntervalIntegrable (kbR β) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have : t < 0 := by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at ht; linarith [ht.2]
    · rw [uIcc_of_ge h] at ht; linarith [ht.2]
  exact (continuousAt_kbR β this.ne).continuousWithinAt

/-- Primitive of the kernel on the negative half-line. -/
noncomputable def Pn (β x : ℝ) : ℝ := ∫ t in (-1:ℝ)..x, kbR β t

theorem Pn_hasDerivAt (β : ℝ) {x : ℝ} (hx : x < 0) : HasDerivAt (Pn β) (kbR β x) x := by
  unfold Pn
  refine intervalIntegral.integral_hasDerivAt_right
    (kbR_intervalIntegrable_neg β (by norm_num) hx) ?_ (continuousAt_kbR β hx.ne)
  have : Measurable (kbR β) := by unfold kbR; fun_prop
  exact this.stronglyMeasurable.stronglyMeasurableAtFilter

theorem integral_kbR_eq (β : ℝ) {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    ∫ t in a..b, kbR β t = Pn β b - Pn β a := by
  unfold Pn
  have := intervalIntegral.integral_add_adjacent_intervals
    (kbR_intervalIntegrable_neg β (by norm_num : (-1:ℝ) < 0) ha) (kbR_intervalIntegrable_neg β ha hb)
  linarith

/-- The constant-in-`u` combination. -/
noncomputable def Aab (F : ℝ → ℝ) (β u : ℝ) : ℝ := Jf β u + Pn β (-u) - Pn β (sig F u)

theorem Aab_hasDerivAt {F : ℝ → ℝ} (hF : Conv F) {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {u : ℝ}
    (hu : 0 < u) :
    HasDerivAt (Aab F β) (kbR β u - kbR β (sig F u) * (deriv F u / deriv F (sig F u))) u := by
  have hJ := Jf_hasDerivAt h0 h1 hu
  have hP1 : HasDerivAt (fun x => Pn β (-x)) (kbR β (-u) * (-1)) u := by
    have := (Pn_hasDerivAt β (by linarith : -u < 0))
    exact HasDerivAt.comp u this (hasDerivAt_neg u)
  have hP2 : HasDerivAt (fun x => Pn β (sig F x))
      (kbR β (sig F u) * (deriv F u / deriv F (sig F u))) u :=
    HasDerivAt.comp u (Pn_hasDerivAt β (hF.sig_neg hu)) (hF.sig_hasDerivAt hu)
  have := (hJ.add hP1).sub hP2
  refine this.congr_deriv ?_
  have : jjR β u = kbR β u + kbR β (-u) := rfl
  rw [this]; ring

theorem Aab_deriv_zero {F : ℝ → ℝ} (hF : Conv F) {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {u : ℝ}
    (hu : 0 < u)
    (hQ : kbR β u / deriv F u = kbR β (sig F u) / deriv F (sig F u)) :
    deriv (Aab F β) u = 0 := by
  rw [(Aab_hasDerivAt hF h0 h1 hu).deriv]
  have h1' : deriv F u ≠ 0 := (hF.pos u hu).ne'
  have h2' : deriv F (sig F u) ≠ 0 := (hF.neg _ (hF.sig_neg hu)).ne
  have : kbR β (sig F u) = kbR β u / deriv F u * deriv F (sig F u) := by
    rw [hQ]; field_simp
  rw [this]; field_simp; ring

theorem Aab_const {F : ℝ → ℝ} (hF : Conv F) {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hQ : ∀ u, 0 < u → kbR β u / deriv F u = kbR β (sig F u) / deriv F (sig F u))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Aab F β x = Aab F β y := by
  refine IsOpen.is_const_of_deriv_eq_zero (f := Aab F β) (isOpen_Ioi (a := (0:ℝ)))
    (convex_Ioi 0).isPreconnected ?_ ?_ (show x ∈ Ioi (0:ℝ) from hx) (show y ∈ Ioi (0:ℝ) from hy)
  · intro u hu
    exact (Aab_hasDerivAt hF h0 h1 hu).differentiableAt.differentiableWithinAt
  · intro u hu
    exact Aab_deriv_zero hF h0 h1 hu (hQ u hu)

theorem Aab_tendsto_zero {F : ℝ → ℝ} (hF : Conv F) {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    {M r : ℝ} (hr : 0 < r) (hM : ∀ t : ℝ, -r ≤ t → t < 0 → |kbR β t - 2 / t| ≤ M)
    {g : ℝ → ℝ} (hg : ContinuousAt g 0) (hg0 : 0 < g 0) (hFg : ∀ t, F t = 1 + t ^ 2 * g t) :
    Tendsto (Aab F β) (𝓝[>] 0) (𝓝 0) := by
  have hσ := hF.sig_tendsto_zero
  have hratio := hF.sig_ratio hg hg0 hFg
  -- the three pieces
  have hJ := Jf_tendsto_zero h0 h1
  have hlog : Tendsto (fun u => -2 * Real.log (-(sig F u) / u)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [Real.log_one] at this
    simpa using this.const_mul (-2)
  have hE : Tendsto (fun u => M * |-u - sig F u|) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun u : ℝ => -u - sig F u) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun u : ℝ => -u) (𝓝[>] 0) (𝓝 0) := by
        simpa using (continuous_neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
      simpa using this.sub hσ
    simpa using (h2.abs).const_mul M
  -- error term
  have hsq : ∀ᶠ u in 𝓝[>] (0:ℝ), |Aab F β u - (Jf β u + -2 * Real.log (-(sig F u) / u))| ≤
      M * |-u - sig F u| := by
    have hs1 : ∀ᶠ u in 𝓝[>] (0:ℝ), -r < sig F u :=
      hσ.eventually (lt_mem_nhds (by linarith))
    have hs2 : ∀ᶠ u in 𝓝[>] (0:ℝ), u < r :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hr)
    filter_upwards [hs1, hs2, self_mem_nhdsWithin] with u hu1 hu2 hu0
    have hu0' : 0 < u := hu0
    have hneg := hF.sig_neg hu0'
    have hnu : -u < 0 := by linarith
    have hsplit : Aab F β u = Jf β u + ∫ t in (sig F u)..(-u), kbR β t := by
      rw [integral_kbR_eq β hneg hnu]; unfold Aab; ring
    have hint1 : IntervalIntegrable (fun t => kbR β t - 2 / t) volume (sig F u) (-u) := by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      have : t < 0 := by
        rcases le_total (sig F u) (-u) with h | h
        · rw [uIcc_of_le h] at ht; linarith [ht.2]
        · rw [uIcc_of_ge h] at ht; linarith [ht.2]
      exact ((continuousAt_kbR β this.ne).sub (continuousAt_const.div continuousAt_id this.ne)).continuousWithinAt
    have hint2 : IntervalIntegrable (fun t : ℝ => 2 / t) volume (sig F u) (-u) := by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      have : t < 0 := by
        rcases le_total (sig F u) (-u) with h | h
        · rw [uIcc_of_le h] at ht; linarith [ht.2]
        · rw [uIcc_of_ge h] at ht; linarith [ht.2]
      exact (continuousAt_const.div continuousAt_id this.ne).continuousWithinAt
    have hdecomp : ∫ t in (sig F u)..(-u), kbR β t =
        (∫ t in (sig F u)..(-u), (kbR β t - 2 / t)) + ∫ t in (sig F u)..(-u), 2 / t := by
      rw [← intervalIntegral.integral_add hint1 hint2]
      congr 1; funext t; ring
    have hlogint : ∫ t in (sig F u)..(-u), 2 / t = -2 * Real.log (-(sig F u) / u) := by
      have : ∀ t : ℝ, 2 / t = 2 * (1 / t) := fun t => by ring
      simp_rw [this]
      rw [intervalIntegral.integral_const_mul, integral_one_div_of_neg hneg hnu]
      have : -u / sig F u = (-(sig F u) / u)⁻¹ := by
        field_simp
      rw [this, Real.log_inv]; ring
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := sig F u) (b := -u)
      (f := fun t => kbR β t - 2 / t) (C := M) (fun t ht => by
        have htt : t < 0 ∧ -r ≤ t := by
          rcases le_total (sig F u) (-u) with h | h
          · rw [uIoc_of_le h] at ht; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
          · rw [uIoc_of_ge h] at ht; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rw [Real.norm_eq_abs]; exact hM t htt.2 htt.1)
    rw [hsplit, hdecomp, hlogint]
    have : Jf β u + ((∫ t in (sig F u)..(-u), (kbR β t - 2 / t)) + -2 * Real.log (-(sig F u) / u)) -
        (Jf β u + -2 * Real.log (-(sig F u) / u)) = ∫ t in (sig F u)..(-u), (kbR β t - 2 / t) := by ring
    rw [this]
    exact hbd
  have hmain : Tendsto (fun u => Jf β u + -2 * Real.log (-(sig F u) / u)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hJ.add hlog
  have herr : Tendsto (fun u => Aab F β u - (Jf β u + -2 * Real.log (-(sig F u) / u)))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hE
    filter_upwards [hsq] with u hu
    rwa [Real.norm_eq_abs]
  have := herr.add hmain
  simpa using this

theorem analyticAt_kbR (β : ℝ) {t : ℝ} (ht : t ≠ 0) : AnalyticAt ℝ (kbR β) t := by
  unfold kbR
  have h1 : AnalyticAt ℝ (fun t : ℝ => 2 * Real.exp ((1 - β) * t)) t :=
    analyticAt_const.mul (analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id))
  have h2 : AnalyticAt ℝ (fun t : ℝ => Real.exp t - 1) t :=
    analyticAt_rexp.sub analyticAt_const
  exact h1.div h2 (exp_sub_one_ne ht)

theorem Q_all {F : ℝ → ℝ} (hF : Conv F) {β : ℝ}
    (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), kbR β u / deriv F u = kbR β (sig F u) / deriv F (sig F u)) :
    ∀ u, 0 < u → kbR β u / deriv F u = kbR β (sig F u) / deriv F (sig F u) := by
  obtain ⟨ε, hε0, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hloc
  have hε : 0 < ε := hε0
  set G : ℝ → ℝ := fun u => kbR β u / deriv F u - kbR β (sig F u) / deriv F (sig F u) with hG
  have hana : AnalyticOnNhd ℝ G (Ioi 0) := by
    intro u hu
    have hu' : 0 < u := hu
    have hFd : ∀ x, AnalyticAt ℝ (deriv F) x := fun x => (hF.ana x).deriv
    have hs := hF.sig_analytic hu'
    have hneg := hF.sig_neg hu'
    refine ((analyticAt_kbR β hu'.ne').div (hFd u) (hF.pos u hu').ne').sub ?_
    exact ((analyticAt_kbR β hneg.ne).comp hs).div ((hFd _).comp hs) (hF.neg _ hneg).ne
  have hzero : G =ᶠ[𝓝 (ε / 2)] 0 := by
    have : Ioo 0 ε ∈ 𝓝 (ε / 2) := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [this] with u hu
    simp only [hG, Pi.zero_apply]
    rw [hsub hu]; ring
  have := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_Ioi (0:ℝ)).isPreconnected
    (show ε / 2 ∈ Ioi (0:ℝ) from by simp; linarith) hzero
  intro u hu
  have := this (show u ∈ Ioi (0:ℝ) from hu)
  simp only [hG, Pi.zero_apply] at this
  linarith

theorem kbR_bound_neg {β t : ℝ} (_hβ : β ≤ 1) (ht : t ≤ -1) :
    |kbR β t| ≤ 4 * Real.exp ((1 - β) * t) := by
  unfold kbR
  have hlt : Real.exp t < 1 := by
    have := Real.exp_lt_exp.mpr (show t < 0 by linarith)
    rwa [Real.exp_zero] at this
  have hhalf : Real.exp t ≤ 1 / 2 := by
    have h1 : Real.exp t ≤ Real.exp (-1) := Real.exp_le_exp.mpr ht
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have := Real.add_one_le_exp (1:ℝ)
      rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      norm_num; linarith
    linarith
  have hden : 1 / 2 ≤ |Real.exp t - 1| := by
    rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
  have hpos : 0 < |Real.exp t - 1| := by linarith
  rw [abs_div, abs_mul, abs_two, abs_of_pos (Real.exp_pos _), div_le_iff₀ hpos]
  have := Real.exp_pos ((1 - β) * t)
  nlinarith

theorem tail_int {β : ℝ} (h1 : β < 1) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ -1) :
    |∫ t in a..b, kbR β t| ≤ 4 / (1 - β) * Real.exp ((1 - β) * b) := by
  have hc : 0 < 1 - β := by linarith
  have ha : a < 0 := by linarith
  have hint := kbR_intervalIntegrable_neg β ha (by linarith : b < 0)
  have hd : ∀ t : ℝ, HasDerivAt (fun t => 4 / (1 - β) * Real.exp ((1 - β) * t))
      (4 * Real.exp ((1 - β) * t)) t := by
    intro t
    have h := ((hasDerivAt_id t).const_mul (1 - β)).exp
    have := h.const_mul (4 / (1 - β))
    refine this.congr_deriv ?_
    simp; field_simp
  have hcont : Continuous (fun t : ℝ => 4 * Real.exp ((1 - β) * t)) := by fun_prop
  have hI : ∫ t in a..b, 4 * Real.exp ((1 - β) * t) =
      4 / (1 - β) * Real.exp ((1 - β) * b) - 4 / (1 - β) * Real.exp ((1 - β) * a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hcont.intervalIntegrable _ _)
  calc |∫ t in a..b, kbR β t| ≤ ∫ t in a..b, |kbR β t| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, 4 * Real.exp ((1 - β) * t) := by
        apply intervalIntegral.integral_mono_on hab hint.abs (hcont.intervalIntegrable _ _)
        intro t ht
        exact kbR_bound_neg h1.le (by linarith [ht.2])
    _ ≤ _ := by
        rw [hI]
        have : 0 ≤ 4 / (1 - β) * Real.exp ((1 - β) * a) := by positivity
        linarith

theorem jjR_symm (β t : ℝ) : jjR (1 - β) t = - jjR β t := by
  by_cases ht : t = 0
  · subst ht; simp [jjR, kbR]
  · rw [jjR_eq ht, jjR_eq ht]
    rw [show (1 - (1 - β)) * t = β * t by ring, show (1 - β) * t = (1 - β) * t from rfl,
      show β * t = β * t from rfl]
    have : Real.exp (β * t) - Real.exp ((1 - β) * t) = -(Real.exp ((1 - β) * t) - Real.exp (β * t)) := by ring
    rw [show 2 * (Real.exp (β * t) - Real.exp ((1 - β) * t)) / (Real.exp t - 1) =
      -(2 * (Real.exp ((1 - β) * t) - Real.exp (β * t)) / (Real.exp t - 1)) by
        rw [this]; ring]

theorem Jf_symm (β u : ℝ) : Jf (1 - β) u = - Jf β u := by
  unfold Jf
  rw [← intervalIntegral.integral_neg]
  congr 1; funext t; exact jjR_symm β t

theorem Jf_abs_ge {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (hne : β ≠ 1 / 2) :
    ∃ m : ℝ, 0 < m ∧ ∀ u : ℝ, 1 ≤ u → m ≤ |Jf β u| := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨Jf β 1, Jf_one_pos h0 h1 hlt, fun u hu => ?_⟩
    rw [abs_of_pos (lt_of_lt_of_le (Jf_one_pos h0 h1 hlt) (Jf_mono_pos h0 h1 hlt hu))]
    exact Jf_mono_pos h0 h1 hlt hu
  · have h0' : 0 < 1 - β := by linarith
    have h1' : 1 - β < 1 := by linarith
    have hlt : 1 - β < 1 / 2 := by linarith
    refine ⟨Jf (1 - β) 1, Jf_one_pos h0' h1' hlt, fun u hu => ?_⟩
    have hm := Jf_mono_pos h0' h1' hlt hu
    have hs : Jf β u = -Jf (1 - β) u := by have := Jf_symm β u; linarith
    rw [hs, abs_neg, abs_of_pos (lt_of_lt_of_le (Jf_one_pos h0' h1' hlt) hm)]
    exact hm

/-- Global contradiction: a local reflection symmetry of `kbR / F'` cannot hold for `β ∉ {0, 1/2, 1}`. -/
theorem global_contra {F : ℝ → ℝ} (hF : Conv F) {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hne : β ≠ 1 / 2) {M r : ℝ} (hr : 0 < r)
    (hM : ∀ t : ℝ, -r ≤ t → t < 0 → |kbR β t - 2 / t| ≤ M)
    {g : ℝ → ℝ} (hg : ContinuousAt g 0) (hg0 : 0 < g 0) (hFg : ∀ t, F t = 1 + t ^ 2 * g t)
    (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), kbR β u / deriv F u = kbR β (sig F u) / deriv F (sig F u)) :
    False := by
  have hQ := Q_all hF hloc
  have hconst : ∀ u, 0 < u → Aab F β u = Aab F β 1 := fun u hu =>
    Aab_const hF h0 h1 hQ hu one_pos
  have hlim := Aab_tendsto_zero hF h0 h1 hr hM hg hg0 hFg
  have hzero : Aab F β 1 = 0 := by
    have h2 : Tendsto (Aab F β) (𝓝[>] 0) (𝓝 (Aab F β 1)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (hconst u hu).symm
    exact tendsto_nhds_unique h2 hlim
  have hA0 : ∀ u, 0 < u → Aab F β u = 0 := fun u hu => by rw [hconst u hu, hzero]
  obtain ⟨m, hm, hJm⟩ := Jf_abs_ge h0 h1 hne
  set c := 1 - β with hc
  have hcpos : 0 < c := by linarith
  have hT : Tendsto (fun u => 4 / c * (Real.exp (-c * u) + Real.exp (c * sig F u))) atTop (𝓝 0) := by
    have e1 : Tendsto (fun u : ℝ => Real.exp (-c * u)) atTop (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      exact tendsto_id.const_mul_atTop_of_neg (by linarith)
    have e2 : Tendsto (fun u => Real.exp (c * sig F u)) atTop (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      exact (hF.sig_tendsto).const_mul_atBot hcpos
    simpa using (e1.add e2).const_mul (4 / c)
  have hev1 : ∀ᶠ u in atTop, 4 / c * (Real.exp (-c * u) + Real.exp (c * sig F u)) < m :=
    hT.eventually (gt_mem_nhds hm)
  have hev2 : ∀ᶠ u in atTop, sig F u ≤ -1 := hF.sig_tendsto.eventually (eventually_le_atBot (-1))
  obtain ⟨u, h1', h2', h3'⟩ := (hev1.and (hev2.and (eventually_ge_atTop (1:ℝ)))).exists
  have hu0 : 0 < u := by linarith
  have hneg := hF.sig_neg hu0
  have hdiff : |Pn β (-u) - Pn β (sig F u)| ≤ 4 / c * (Real.exp (-c * u) + Real.exp (c * sig F u)) := by
    have hI : ∫ t in (sig F u)..(-u), kbR β t = Pn β (-u) - Pn β (sig F u) :=
      integral_kbR_eq β hneg (by linarith)
    rw [← hI]
    have hpos1 := Real.exp_pos (-c * u)
    have hpos2 := Real.exp_pos (c * sig F u)
    rcases le_total (sig F u) (-u) with h | h
    · have := tail_int (β := β) (by linarith) h (by linarith)
      have e : (1 - β) * (-u) = -c * u := by rw [hc]; ring
      rw [e] at this
      refine this.trans ?_
      have : 0 ≤ 4 / c * Real.exp (c * sig F u) := by positivity
      nlinarith
    · rw [intervalIntegral.integral_symm, abs_neg]
      have := tail_int (β := β) (by linarith) h (by linarith [hF.sig_neg hu0] : sig F u ≤ -1)
      have e : (1 - β) * (sig F u) = c * sig F u := by rw [hc]
      rw [e] at this
      refine this.trans ?_
      have : 0 ≤ 4 / c * Real.exp (-c * u) := by positivity
      nlinarith
  have hA : Aab F β u = Jf β u + (Pn β (-u) - Pn β (sig F u)) := by unfold Aab; ring
  have hJ := hJm u h3'
  have := hA0 u hu0
  rw [hA] at this
  have h5 : |Jf β u| = |Pn β (-u) - Pn β (sig F u)| := by
    have : Jf β u = -(Pn β (-u) - Pn β (sig F u)) := by linarith
    rw [this, abs_neg]
  linarith

end JeffriesDiceTournaments.Ties
