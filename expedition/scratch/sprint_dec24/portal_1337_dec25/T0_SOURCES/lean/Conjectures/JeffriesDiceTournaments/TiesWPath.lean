import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Tactic

/-!
# Jeffries dice ties: the path `W θ = -i w (i θ)`

`Wp`, `hasDerivAt_Wp` (`W' θ = w'(iθ)`), `Wp_slope` (`W θ / θ → c` when `w'(0) = c`),
`Wp_tendsto_zero`, `Wp_arg_tendsto` (`arg W → 0`), `Wp_slit` (`W θ ∈ slitPlane` near `0+`).
-/

open Complex Filter Topology Set

namespace JeffriesDiceTournaments.Ties

/-- The path `W θ = -i w (i θ)`. -/
noncomputable def Wp (w : ℂ → ℂ) (θ : ℝ) : ℂ := -I * w (θ * I)

theorem hasDerivAt_Wp {w : ℂ → ℂ} {w' : ℂ} {θ : ℝ} (hw : HasDerivAt w w' (θ * I)) :
    HasDerivAt (Wp w) w' θ := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I
  have h2 := (hw.scomp θ h1).const_mul (-I)
  refine h2.congr_deriv ?_
  rw [smul_eq_mul]; ring_nf; rw [Complex.I_sq]; ring

theorem Wp_slope {w : ℂ → ℂ} {c : ℝ} (hw0 : w 0 = 0) (hw : HasDerivAt w (c : ℂ) 0) :
    Tendsto (fun θ : ℝ => Wp w θ / θ) (𝓝[>] 0) (𝓝 (c:ℂ)) := by
  have h := hasDerivAt_Wp (w := w) (θ := 0) (by simpa using hw)
  have hs := h.tendsto_slope_zero_right
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have : Wp w 0 = 0 := by simp [Wp, hw0]
  simp only [zero_add, this, sub_zero, Complex.real_smul]
  push_cast; ring

/-- Properties of the path near `0+`. -/
theorem Wp_tendsto_zero {w : ℂ → ℂ} (hw0 : w 0 = 0) (hwc : ContinuousAt w 0) :
    Tendsto (Wp w) (𝓝[>] 0) (𝓝 0) := by
  have : ContinuousAt (Wp w) 0 := by
    unfold Wp
    exact continuousAt_const.mul (by
      have h1 : ContinuousAt (fun t : ℝ => (t : ℂ) * I) 0 := by fun_prop
      have := hwc.comp_of_eq h1 (by simp)
      exact this)
  have h0 : Wp w 0 = 0 := by simp [Wp, hw0]
  rw [← h0]
  exact this.tendsto.mono_left nhdsWithin_le_nhds

theorem Wp_arg_tendsto {w : ℂ → ℂ} {c : ℝ} (hc : 0 < c) (hw0 : w 0 = 0) (hw : HasDerivAt w (c : ℂ) 0) :
    Tendsto (fun θ => (Wp w θ).arg) (𝓝[>] 0) (𝓝 0) := by
  have hs := Wp_slope hw0 hw
  have hslit : (c:ℂ) ∈ slitPlane := Or.inl (by simpa using hc)
  have ha := (Complex.continuousAt_arg hslit).tendsto.comp hs
  have h0 : ((c:ℂ)).arg = 0 := Complex.arg_ofReal_of_nonneg hc.le
  rw [h0] at ha
  refine ha.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ' : (0:ℝ) < θ := hθ
  simp only [Function.comp]
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.arg_mul_real (inv_pos.mpr hθ')]

theorem Wp_slit {w : ℂ → ℂ} {c : ℝ} (hc : 0 < c) (hw0 : w 0 = 0) (hw : HasDerivAt w (c : ℂ) 0) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, Wp w θ ∈ slitPlane := by
  have hs := Wp_slope hw0 hw
  have hslit : (c:ℂ) ∈ slitPlane := Or.inl (by simpa using hc)
  have := hs.eventually (isOpen_slitPlane.mem_nhds hslit)
  filter_upwards [this, self_mem_nhdsWithin] with θ h1 hθ
  have hθ' : (0:ℝ) < θ := hθ
  have hθc : (θ:ℂ) ≠ 0 := by exact_mod_cast hθ'.ne'
  have e : Wp w θ = (θ:ℂ) * (Wp w θ / θ) := by field_simp
  rw [e]
  rcases h1 with h1 | h1
  · exact Or.inl (by rw [Complex.re_ofReal_mul]; exact mul_pos hθ' h1)
  · exact Or.inr (by rw [Complex.im_ofReal_mul]; exact mul_ne_zero hθ'.ne' h1)

end JeffriesDiceTournaments.Ties
