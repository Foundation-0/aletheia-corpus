import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic

/-!
# Jeffries dice ties: the analytic coordinate `F = 1 + w²`

`Fcx R q μ u = ∑ q_y e^{(y-μ)u}` (centered moment generating function, complex argument).
`coordinate_for_law`: if `∑ q = 1`, the mean is `μ` and the variance `σ² > 0`, there are functions
`w, s : ℂ → ℂ`, analytic at `0`, with `w 0 = s 0 = 0`, `deriv w 0 = √(σ²/2)`, `F = 1 + w²` everywhere,
`w ∘ s = id` and `s ∘ w = id` near `0` (so `F (s v) = 1 + v²`), and both commute with complex
conjugation near `0` (real Taylor coefficients). Built from `exists_g` (`F = 1 + u² g`),
`wco g u = u √(g u)` and Mathlib's analytic local inverse.
-/

open Complex Filter Topology

namespace JeffriesDiceTournaments.Ties


/-- `F = 1 + u² g` with `g` analytic. -/
theorem exists_g {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h0 : F 0 = 1) (h1 : deriv F 0 = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ u, F u = 1 + u ^ 2 * g u := by
  have hA : AnalyticAt ℂ F 0 := (hF.analyticAt 0)
  obtain ⟨p, hp⟩ := hA
  have hp1 := hp.has_fpower_series_dslope_fslope
  have hp2 := hp1.has_fpower_series_dslope_fslope
  refine ⟨dslope (dslope F 0) 0, hp2.analyticAt, fun u => ?_⟩
  have e1 : dslope F 0 0 = 0 := by
    rw [dslope_same]; exact h1
  have a := sub_smul_dslope F 0 u
  have b := sub_smul_dslope (dslope F 0) 0 u
  rw [e1] at b
  simp only [sub_zero, smul_eq_mul, h0] at a b
  linear_combination (-1) * a + (-u) * b

/-- The coordinate `w(u) = u √(g u)`. -/
noncomputable def wco (g : ℂ → ℂ) (u : ℂ) : ℂ := u * g u ^ ((2 : ℂ)⁻¹)

theorem wco_sq (g : ℂ → ℂ) (u : ℂ) : wco g u ^ 2 = u ^ 2 * g u := by
  unfold wco
  have h := Complex.cpow_nat_inv_pow (g u) (n := 2) (by norm_num)
  simp only [Nat.cast_ofNat] at h
  rw [mul_pow, h]

theorem analyticAt_wco {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) {c : ℝ} (hc : 0 < c) (hg0 : g 0 = c) :
    AnalyticAt ℂ (wco g) 0 := by
  unfold wco
  refine analyticAt_id.mul (hg.cpow analyticAt_const ?_)
  rw [hg0]; exact Complex.ofReal_mem_slitPlane.mpr hc

theorem wco_zero (g : ℂ → ℂ) : wco g 0 = 0 := by simp [wco]

theorem deriv_wco {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) {c : ℝ} (hc : 0 < c) (hg0 : g 0 = c) :
    deriv (wco g) 0 = ((Real.sqrt c : ℝ) : ℂ) := by
  have hh : AnalyticAt ℂ (fun u => g u ^ ((2 : ℂ)⁻¹)) 0 :=
    hg.cpow analyticAt_const (by rw [hg0]; exact Complex.ofReal_mem_slitPlane.mpr hc)
  have hd := (hasDerivAt_id (0:ℂ)).mul hh.differentiableAt.hasDerivAt
  have : deriv (wco g) 0 = 1 * g 0 ^ ((2 : ℂ)⁻¹) + 0 * deriv (fun u => g u ^ ((2 : ℂ)⁻¹)) 0 := by
    exact hd.deriv
  rw [this, hg0]
  have e : ((c:ℂ)) ^ ((2:ℂ)⁻¹) = ((Real.sqrt c : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hc.le]; norm_num
  rw [e]; ring

theorem exists_inverse {w : ℂ → ℂ} (hw : AnalyticAt ℂ w 0) (hw0 : w 0 = 0)
    (hw' : deriv w 0 ≠ 0) :
    ∃ s : ℂ → ℂ, AnalyticAt ℂ s 0 ∧ s 0 = 0 ∧ (∀ᶠ v in 𝓝 0, w (s v) = v) ∧
      (∀ᶠ u in 𝓝 0, s (w u) = u) := by
  have hs := hw.hasStrictDerivAt
  refine ⟨hs.localInverse _ _ _ hw', ?_, ?_, ?_, ?_⟩
  · have := hw.analyticAt_localInverse hw'
    rwa [hw0] at this
  · have : (hs.localInverse _ _ _ hw') (w 0) = 0 := HasStrictFDerivAt.localInverse_apply_image ..
    rwa [hw0] at this
  · have := HasStrictDerivAt.eventually_right_inverse hs hw'
    rwa [hw0] at this
  · have := HasStrictDerivAt.eventually_left_inverse hs hw'
    exact this

/-- Uniqueness of the local inverse among functions continuous at `0` vanishing there. -/
theorem inverse_unique {w s s' : ℂ → ℂ} (hl : ∀ᶠ u in 𝓝 (0:ℂ), s (w u) = u)
    (hs'0 : s' 0 = 0) (hc : ContinuousAt s' 0) (hr : ∀ᶠ v in 𝓝 (0:ℂ), w (s' v) = v) :
    ∀ᶠ v in 𝓝 (0:ℂ), s' v = s v := by
  have h1 : Tendsto s' (𝓝 0) (𝓝 0) := by simpa [hs'0] using hc.tendsto
  filter_upwards [hr, h1.eventually hl] with v hv hv2
  rw [← hv2, hv]

theorem wco_conj {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) {c : ℝ} (hc : 0 < c) (hg0 : g 0 = c)
    (hreal : ∀ u, g ((starRingEnd ℂ) u) = (starRingEnd ℂ) (g u)) :
    ∀ᶠ u in 𝓝 (0:ℂ), wco g ((starRingEnd ℂ) u) = (starRingEnd ℂ) (wco g u) := by
  have hslit : ∀ᶠ u in 𝓝 (0:ℂ), g u ∈ Complex.slitPlane := by
    have : g 0 ∈ Complex.slitPlane := by rw [hg0]; exact Complex.ofReal_mem_slitPlane.mpr hc
    exact hg.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds this)
  filter_upwards [hslit] with u hu
  have harg := (Complex.mem_slitPlane_iff_arg.mp hu).1
  unfold wco
  rw [hreal, map_mul, Complex.conj_cpow _ _ harg]
  have : (starRingEnd ℂ) ((2:ℂ)⁻¹) = (2:ℂ)⁻¹ := by rw [map_inv₀, map_ofNat]
  rw [this]

theorem inverse_conj {w s : ℂ → ℂ} (hw : ∀ᶠ u in 𝓝 (0:ℂ), w ((starRingEnd ℂ) u) = (starRingEnd ℂ) (w u))
    (hsA : AnalyticAt ℂ s 0) (hs0 : s 0 = 0) (hr : ∀ᶠ v in 𝓝 (0:ℂ), w (s v) = v)
    (hl : ∀ᶠ u in 𝓝 (0:ℂ), s (w u) = u) :
    ∀ᶠ v in 𝓝 (0:ℂ), s ((starRingEnd ℂ) v) = (starRingEnd ℂ) (s v) := by
  set s' : ℂ → ℂ := fun v => (starRingEnd ℂ) (s ((starRingEnd ℂ) v)) with hs'
  have hcont : ContinuousAt s' 0 := by
    have h1 : ContinuousAt (fun v => s ((starRingEnd ℂ) v)) 0 := by
      have : ContinuousAt s ((starRingEnd ℂ) 0) := by simpa using hsA.continuousAt
      exact this.comp (Complex.continuous_conj.continuousAt)
    exact Complex.continuous_conj.continuousAt.comp h1
  have hc : Tendsto (starRingEnd ℂ) (𝓝 (0:ℂ)) (𝓝 0) := by
    simpa using Complex.continuous_conj.tendsto 0
  have hr' : ∀ᶠ v in 𝓝 (0:ℂ), w (s' v) = v := by
    have e1 : ∀ᶠ v in 𝓝 (0:ℂ), w (s ((starRingEnd ℂ) v)) = (starRingEnd ℂ) v := hc.eventually hr
    have e2 : ∀ᶠ v in 𝓝 (0:ℂ), w ((starRingEnd ℂ) (s ((starRingEnd ℂ) v))) =
        (starRingEnd ℂ) (w (s ((starRingEnd ℂ) v))) := by
      have hsc : Tendsto (fun v => s ((starRingEnd ℂ) v)) (𝓝 0) (𝓝 0) := by
        have := hsA.continuousAt.tendsto
        rw [hs0] at this
        exact this.comp hc
      exact hsc.eventually hw
    filter_upwards [e1, e2] with v h1 h2
    simp only [hs']
    rw [h2, h1]; simp
  have := inverse_unique hl (by simp [hs', hs0]) hcont hr'
  filter_upwards [this] with v hv
  simp only [hs'] at hv
  rw [← hv]; simp

theorem g_real {F g : ℂ → ℂ} (hFg : ∀ u, F u = 1 + u ^ 2 * g u)
    (hreal : ∀ u, F ((starRingEnd ℂ) u) = (starRingEnd ℂ) (F u)) {c : ℝ} (hg0 : g 0 = c) (u : ℂ) :
    g ((starRingEnd ℂ) u) = (starRingEnd ℂ) (g u) := by
  by_cases hu : u = 0
  · subst hu; simp [hg0]
  · have h := hreal u
    rw [hFg, hFg, map_add, map_mul, map_pow, map_one] at h
    have hu' : ((starRingEnd ℂ) u) ^ 2 ≠ 0 := pow_ne_zero _ (by simpa using hu)
    have := add_left_cancel h
    exact mul_left_cancel₀ hu' this

/-- The analytic coordinate `w` with `F = 1 + w²` and its local inverse `s`. -/
theorem exists_coordinate {F g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hFg : ∀ u, F u = 1 + u ^ 2 * g u)
    (hreal : ∀ u, F ((starRingEnd ℂ) u) = (starRingEnd ℂ) (F u)) {c : ℝ} (hc : 0 < c)
    (hg0 : g 0 = c) :
    ∃ w s : ℂ → ℂ, AnalyticAt ℂ w 0 ∧ AnalyticAt ℂ s 0 ∧ w 0 = 0 ∧ s 0 = 0 ∧
      deriv w 0 = ((Real.sqrt c : ℝ) : ℂ) ∧ (∀ u, F u = 1 + w u ^ 2) ∧
      (∀ᶠ v in 𝓝 (0:ℂ), w (s v) = v) ∧ (∀ᶠ u in 𝓝 (0:ℂ), s (w u) = u) ∧
      (∀ᶠ v in 𝓝 (0:ℂ), F (s v) = 1 + v ^ 2) ∧
      (∀ᶠ u in 𝓝 (0:ℂ), w ((starRingEnd ℂ) u) = (starRingEnd ℂ) (w u)) ∧
      (∀ᶠ v in 𝓝 (0:ℂ), s ((starRingEnd ℂ) v) = (starRingEnd ℂ) (s v)) := by
  have hw := analyticAt_wco hg hc hg0
  have hd := deriv_wco hg hc hg0
  have hd0 : deriv (wco g) 0 ≠ 0 := by
    rw [hd]; exact_mod_cast (Real.sqrt_pos.mpr hc).ne'
  obtain ⟨s, hsA, hs0, hr, hl⟩ := exists_inverse hw (wco_zero g) hd0
  have hwc := wco_conj hg hc hg0 (g_real hFg hreal hg0)
  refine ⟨wco g, s, hw, hsA, wco_zero g, hs0, hd, fun u => ?_, hr, hl, ?_, hwc,
    inverse_conj hwc hsA hs0 hr hl⟩
  · rw [hFg, wco_sq]
  · filter_upwards [hr] with v hv
    rw [hFg, ← wco_sq, hv]



theorem g_zero_eq {F g : ℂ → ℂ} (hFg : ∀ u, F u = 1 + u ^ 2 * g u) (hg : AnalyticAt ℂ g 0) :
    deriv (deriv F) 0 = 2 * g 0 := by
  have hgd : ∀ᶠ u in 𝓝 (0:ℂ), DifferentiableAt ℂ g u := hg.eventually_analyticAt.mono fun u hu => hu.differentiableAt
  have hd1 : ∀ᶠ u in 𝓝 (0:ℂ), deriv F u = 2 * u * g u + u ^ 2 * deriv g u := by
    filter_upwards [hgd] with u hu
    have hF : F = fun u => 1 + u ^ 2 * g u := funext hFg
    rw [hF]
    have h1 : HasDerivAt (fun u : ℂ => u ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have := (h1.mul hu.hasDerivAt).const_add 1
    exact this.deriv
  have hg1 : AnalyticAt ℂ (deriv g) 0 := hg.deriv
  have hgg : DifferentiableAt ℂ g 0 := hg.differentiableAt
  have heq : deriv F =ᶠ[𝓝 0] fun u => 2 * u * g u + u ^ 2 * deriv g u := hd1
  rw [heq.deriv_eq]
  have ha : HasDerivAt (fun u : ℂ => 2 * u) 2 0 := by simpa using (hasDerivAt_id (0:ℂ)).const_mul 2
  have hb : HasDerivAt (fun u : ℂ => u ^ 2) (2 * 0) 0 := by simpa using hasDerivAt_pow 2 (0:ℂ)
  have h3 := (ha.mul hgg.hasDerivAt).add (hb.mul hg1.differentiableAt.hasDerivAt)
  have h4 : deriv (fun u => 2 * u * g u + u ^ 2 * deriv g u) 0 = _ := h3.deriv
  rw [h4]; simp

/-- The centered moment generating function `F(u) = ∑ q_y e^{(y-μ)u}` (complex argument). -/
noncomputable def Fcx (R : Finset ℤ) (q : ℤ → ℝ) (μ : ℝ) (u : ℂ) : ℂ :=
  ∑ y ∈ R, (q y : ℂ) * Complex.exp ((((y : ℝ) - μ : ℝ) : ℂ) * u)

section
variable (R : Finset ℤ) (q : ℤ → ℝ) (μ : ℝ)

theorem hasDerivAt_term (k : ℕ) (y : ℤ) (u : ℂ) :
    HasDerivAt (fun u : ℂ => (q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) ^ k *
        Complex.exp ((((y : ℝ) - μ : ℝ) : ℂ) * u))
      ((q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) ^ (k + 1) *
        Complex.exp ((((y : ℝ) - μ : ℝ) : ℂ) * u)) u := by
  have h1 : HasDerivAt (fun u : ℂ => (((y:ℝ) - μ : ℝ) : ℂ) * u) (((y:ℝ) - μ : ℝ) : ℂ) u := by
    simpa using (hasDerivAt_id u).const_mul (((y:ℝ) - μ : ℝ) : ℂ)
  have h2 := (h1.cexp).const_mul ((q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) ^ k)
  convert h2 using 1
  ring

theorem hasDerivAt_Fcx_iter (k : ℕ) (u : ℂ) :
    HasDerivAt (fun u : ℂ => ∑ y ∈ R, (q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) ^ k *
        Complex.exp ((((y : ℝ) - μ : ℝ) : ℂ) * u))
      (∑ y ∈ R, (q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) ^ (k + 1) *
        Complex.exp ((((y : ℝ) - μ : ℝ) : ℂ) * u)) u :=
  HasDerivAt.fun_sum fun y _ => hasDerivAt_term q μ k y u

theorem deriv_Fcx_iter (k : ℕ) :
    deriv (fun u : ℂ => ∑ y ∈ R, (q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) ^ k *
        Complex.exp ((((y : ℝ) - μ : ℝ) : ℂ) * u)) =
      fun u => ∑ y ∈ R, (q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) ^ (k + 1) *
        Complex.exp ((((y : ℝ) - μ : ℝ) : ℂ) * u) :=
  funext fun u => (hasDerivAt_Fcx_iter R q μ k u).deriv

theorem Fcx_eq : Fcx R q μ = fun u => ∑ y ∈ R, (q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) ^ 0 *
        Complex.exp ((((y : ℝ) - μ : ℝ) : ℂ) * u) := by
  funext u; simp [Fcx]

theorem differentiable_Fcx : Differentiable ℂ (Fcx R q μ) := by
  intro u
  rw [Fcx_eq]
  exact (hasDerivAt_Fcx_iter R q μ 0 u).differentiableAt

theorem deriv_Fcx_zero : deriv (Fcx R q μ) 0 = ∑ y ∈ R, (q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) := by
  rw [Fcx_eq, deriv_Fcx_iter]; simp

theorem deriv_deriv_Fcx_zero :
    deriv (deriv (Fcx R q μ)) 0 = ∑ y ∈ R, (q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) ^ 2 := by
  have : deriv (Fcx R q μ) = fun u => ∑ y ∈ R, (q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) ^ (0 + 1) *
        Complex.exp ((((y : ℝ) - μ : ℝ) : ℂ) * u) := by
    rw [Fcx_eq, deriv_Fcx_iter]
  rw [this, deriv_Fcx_iter]; simp

theorem Fcx_zero : Fcx R q μ 0 = ∑ y ∈ R, (q y : ℂ) := by simp [Fcx]

theorem Fcx_conj (u : ℂ) :
    Fcx R q μ ((starRingEnd ℂ) u) = (starRingEnd ℂ) (Fcx R q μ u) := by
  unfold Fcx
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]

end


/-- Coordinates `w, s` with `F = 1 + w²` for the centered moment generating function of a law
with unit mass, mean `μ` and positive variance. -/
theorem coordinate_for_law (R : Finset ℤ) (q : ℤ → ℝ) (μ : ℝ) (hsum : ∑ y ∈ R, q y = 1)
    (hmean : ∑ y ∈ R, q y * ((y : ℝ) - μ) = 0) (hvar : 0 < ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2) :
    ∃ w s : ℂ → ℂ, AnalyticAt ℂ w 0 ∧ AnalyticAt ℂ s 0 ∧ w 0 = 0 ∧ s 0 = 0 ∧
      deriv w 0 = ((Real.sqrt ((∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2) / 2) : ℝ) : ℂ) ∧
      (∀ u, Fcx R q μ u = 1 + w u ^ 2) ∧
      (∀ᶠ v in 𝓝 (0:ℂ), w (s v) = v) ∧ (∀ᶠ u in 𝓝 (0:ℂ), s (w u) = u) ∧
      (∀ᶠ v in 𝓝 (0:ℂ), Fcx R q μ (s v) = 1 + v ^ 2) ∧
      (∀ᶠ u in 𝓝 (0:ℂ), w ((starRingEnd ℂ) u) = (starRingEnd ℂ) (w u)) ∧
      (∀ᶠ v in 𝓝 (0:ℂ), s ((starRingEnd ℂ) v) = (starRingEnd ℂ) (s v)) := by
  have h0 : Fcx R q μ 0 = 1 := by rw [Fcx_zero]; exact_mod_cast hsum
  have h1 : deriv (Fcx R q μ) 0 = 0 := by
    rw [deriv_Fcx_zero]; exact_mod_cast hmean
  obtain ⟨g, hg, hFg⟩ := exists_g (differentiable_Fcx R q μ) h0 h1
  have h2 := g_zero_eq hFg hg
  rw [deriv_deriv_Fcx_zero] at h2
  set σ2 := ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2 with hσ
  have hg0 : g 0 = ((σ2 / 2 : ℝ) : ℂ) := by
    have : (2:ℂ) * g 0 = (σ2 : ℂ) := by
      rw [← h2]; simp only [hσ]; push_cast; refine Finset.sum_congr rfl fun y _ => ?_; ring
    push_cast; linear_combination this / 2
  exact exists_coordinate hg hFg (Fcx_conj R q μ) (by positivity) hg0

end JeffriesDiceTournaments.Ties
