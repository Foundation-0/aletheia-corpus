import Mathlib
import ZilberPink.ModularCurves.LocalBranches.Dichotomy
import ZilberPink.ModularCurves.LocalBranches.Homogenisation
import ZilberPink.ModularCurves.LocalBranches.Lifting

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.P.LocalBranches

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

noncomputable section

theorem expTwoPiI_add_I_mul (u : ℂ) (y : ℝ) :
    ee (u + Complex.I * y) = (Real.exp (-2 * Real.pi * y) : ℂ) * ee u := by
  unfold ee
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (2 * (Real.pi : ℂ) * (y : ℂ)) * Complex.I_mul_I

theorem exp_small {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ y : ℝ, Y ≤ y → Real.exp (-2 * Real.pi * y) < ε := by
  obtain ⟨Y, hY0, hY⟩ := exists_norm_expTwoPiI_lt hε
  refine ⟨Y, hY0, fun y hy => ?_⟩
  have h := hY (Complex.I * y) (by simpa using hy)
  rwa [norm_expTwoPiI₄, show (Complex.I * (y : ℂ)).im = y by simp] at h

theorem exponential_arg (q : ℂ) (hq : q ≠ 0) (c : ℕ) :
    ee (((q.arg / (2 * Real.pi) + c : ℝ) : ℂ) +
      Complex.I * ((-Real.log ‖q‖ / (2 * Real.pi) : ℝ) : ℂ)) = q := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hlog : Complex.log q = (Real.log ‖q‖ : ℂ) + (q.arg : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  have key : 2 * (Real.pi : ℂ) * Complex.I * (((q.arg / (2 * Real.pi) + c : ℝ) : ℂ) +
      Complex.I * ((-Real.log ‖q‖ / (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.log q + (c : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hlog]
    push_cast
    field_simp
    linear_combination (-(Real.log ‖q‖ : ℂ)) * Complex.I_mul_I
  unfold ee
  rw [key, Complex.exp_add, Complex.exp_log hq, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem exists_expTwoPiI_eq {q : ℂ} (hq : q ≠ 0) :
    ∃ u : ℂ, ee u = q ∧ 0 ≤ u.re ∧ u.re ≤ 1 ∧ u.im = -Real.log ‖q‖ / (2 * Real.pi) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have h1 := Complex.neg_pi_lt_arg q
  have h2 := Complex.arg_le_pi q
  by_cases ha : q.arg < 0
  · refine ⟨_, exponential_arg q hq 1, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im] <;> push_cast
    · have : -(1 / 2 : ℝ) < q.arg / (2 * Real.pi) := by
        rw [lt_div_iff₀ hπ]; linarith
      linarith
    · have : q.arg / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos ha hπ
      linarith
    · ring
  · refine ⟨_, exponential_arg q hq 0, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im] <;> push_cast
    · have : 0 ≤ q.arg / (2 * Real.pi) := div_nonneg (not_lt.mp ha) hπ.le
      linarith
    · have : q.arg / (2 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ hπ]; linarith
      linarith
    · ring

theorem ram_ne_zero (e : ℕ+) {f : O} (hf : f ≠ 0) : ram e f ≠ 0 := by
  intro h
  obtain ⟨g, hg, hfg, -⟩ := JInvariantLift.exists_rep f
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), fn f (s ^ (e : ℕ)) = 0 := by
    have h0 := JInvariantLift.fn_ram e f
    rw [h] at h0
    filter_upwards [h0.symm.trans fn_zero'] with s hs using hs
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), g (s ^ (e : ℕ)) = 0 := by
    filter_upwards [h1, (JInvariantLift.tendsto_pow_nhds_zero_complex e (PNat.ne_zero e)).eventually hfg] with s h1 h2
    rw [← h2]
    exact h1
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h3 | h3
  · exact hf (JInvariantLift.eq_zero_of_fn f (hfg.trans h3))
  · have h4 := (JInvariantLift.tendsto_pow_punct e (PNat.ne_zero e)).eventually h3
    obtain ⟨s, hs1, hs2⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and h4).exists
    exact hs2 hs1

theorem exists_bounds {n : ℕ} (φ : Fin n → ℂ → ℂ)
    (hB : ∀ k, ∃ B : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B)
    (hY : ∀ k, ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (φ k q).im) :
    ∃ B y : ℝ, 0 < y ∧ ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B ∧ y ≤ (φ k q).im := by
  classical
  choose Bk hBk using hB
  choose ck hck0 hck using hY
  obtain ⟨B, hB⟩ := finite_upper Finset.univ Bk
  let s : Finset ℝ := insert 1 (Finset.univ.image ck)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨B, s.min' hs, ?_, fun k q hq =>
    ⟨(hBk k q hq).trans (hB k (Finset.mem_univ _)), ?_⟩⟩
  · rcases Finset.mem_insert.mp (s.min'_mem hs) with h | h
    · rw [h]
      exact one_pos
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
      rw [← hk]
      exact hck0 k
  · exact (s.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ k)))).trans (hck k q hq)

def pieceOf {n : ℕ} (e : Fin n → ℕ) (φ : Fin n → ℂ → ℂ)
    (hd : ∀ k, DifferentiableOn ℂ (φ k) (ball 0 1))
    (hb : ∃ B y : ℝ, 0 < y ∧ ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B ∧ y ≤ (φ k q).im) :
    Piece n where
  e := e
  φ := φ
  B := Classical.choose hb
  y0 := Classical.choose (Classical.choose_spec hb)
  diff := hd
  bound := fun k q hq => ((Classical.choose_spec (Classical.choose_spec hb)).2 k q hq).1
  y0_pos := (Classical.choose_spec (Classical.choose_spec hb)).1
  im_ge := fun k q hq => ((Classical.choose_spec (Classical.choose_spec hb)).2 k q hq).2

theorem coord_lift (φ : O) (e' : ℕ) (h : 0 < e' ∨ 0 < (ev φ).im) :
    ∃ Ymin : ℝ, ∀ y1 : ℝ, Ymin ≤ y1 →
      DifferentiableOn ℂ (fun q => (e' : ℂ) * (Complex.I * y1) +
        fn φ ((Real.exp (-2 * Real.pi * y1) : ℂ) * q)) (ball 0 1) ∧
      (∃ B : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖(e' : ℂ) * (Complex.I * y1) +
        fn φ ((Real.exp (-2 * Real.pi * y1) : ℂ) * q)‖ ≤ B) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ ((e' : ℂ) * (Complex.I * y1) +
        fn φ ((Real.exp (-2 * Real.pi * y1) : ℂ) * q)).im := by
  obtain ⟨g, hg, hfg, -⟩ := JInvariantLift.exists_rep φ
  set w0 := fn φ 0 with hw0def
  have hw0 : w0 = ev φ := (JInvariantLift.ev_eq_fn φ).symm
  set δ : ℝ := if e' = 0 then w0.im / 2 else 1 with hδ
  have hδpos : 0 < δ := by
    simp only [hδ]
    split_ifs with he
    · rcases h with h | h
      · omega
      · rw [hw0]
        linarith
    · exact one_pos
  have hdiff : ∀ᶠ x in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fn φ) x := by
    filter_upwards [hfg.eventuallyEq_nhds, hg.eventually_analyticAt] with x h1 h2
    exact h2.differentiableAt.congr_of_eventuallyEq h1
  have hcont : ∀ᶠ x in 𝓝 (0 : ℂ), ‖fn φ x - w0‖ < δ := by
    have hc0 : ContinuousAt (fn φ) 0 := hdiff.self_of_nhds.continuousAt
    filter_upwards [hc0.eventually (Metric.ball_mem_nhds w0 hδpos)] with x hx
    rwa [dist_eq_norm] at hx
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hdiff.and hcont)
  obtain ⟨Yr, -, hYr⟩ := exp_small (lt_min hr one_pos)
  refine ⟨max Yr (|w0.im| + 2), fun y1 hy1 => ?_⟩
  set ρ1 := Real.exp (-2 * Real.pi * y1) with hρ1def
  have hρ1 : ρ1 < min r 1 := hYr y1 (le_trans (le_max_left _ _) hy1)
  have hρ0 : 0 < ρ1 := Real.exp_pos _
  have hmem : ∀ q ∈ ball (0 : ℂ) 1, dist ((ρ1 : ℂ) * q) 0 < r := by
    intro q hq
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
    rw [mem_ball, dist_zero_right] at hq
    have : ρ1 * ‖q‖ ≤ ρ1 * 1 := mul_le_mul_of_nonneg_left hq.le hρ0.le
    linarith [min_le_left r 1]
  refine ⟨?_, ⟨‖(e' : ℂ) * (Complex.I * y1)‖ + ‖w0‖ + δ, fun q hq => ?_⟩, ⟨δ, hδpos, fun q hq => ?_⟩⟩
  · intro q hq
    have h1 := (hball (hmem q hq)).1
    exact ((differentiableAt_const _).add
      (h1.comp q (differentiableAt_id.const_mul _))).differentiableWithinAt
  · have h2 := (hball (hmem q hq)).2
    have h3 : ‖fn φ ((ρ1 : ℂ) * q)‖ ≤ ‖w0‖ + ‖fn φ ((ρ1 : ℂ) * q) - w0‖ := norm_le_insert' _ _
    calc ‖(e' : ℂ) * (Complex.I * y1) + fn φ ((ρ1 : ℂ) * q)‖
        ≤ ‖(e' : ℂ) * (Complex.I * y1)‖ + ‖fn φ ((ρ1 : ℂ) * q)‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  · have h2 := (hball (hmem q hq)).2
    have h3 : |(fn φ ((ρ1 : ℂ) * q) - w0).im| ≤ ‖fn φ ((ρ1 : ℂ) * q) - w0‖ :=
      Complex.abs_im_le_norm _
    have him : ((e' : ℂ) * (Complex.I * y1) + fn φ ((ρ1 : ℂ) * q)).im =
        e' * y1 + (fn φ ((ρ1 : ℂ) * q)).im := by simp
    rw [him]
    have h4 : w0.im - δ ≤ (fn φ ((ρ1 : ℂ) * q)).im := by
      have h5 := neg_abs_le (fn φ ((ρ1 : ℂ) * q) - w0).im
      rw [Complex.sub_im] at h5 h3
      linarith
    by_cases he : e' = 0
    · have hδ' : δ = w0.im / 2 := by simp only [hδ, if_pos he]
      rw [hδ'] at h4 ⊢
      rw [he]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      linarith
    · have hδ' : δ = 1 := by simp only [hδ, if_neg he]
      rw [hδ'] at h4 ⊢
      have he1 : (1 : ℝ) ≤ e' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
      have hy : |w0.im| + 2 ≤ y1 := le_trans (le_max_right _ _) hy1
      have hy0 : 0 ≤ y1 := by linarith [abs_nonneg w0.im]
      nlinarith [neg_abs_le w0.im, mul_le_mul_of_nonneg_right he1 hy0]

end

end ZilberPinkModularCurves.P.LocalBranches
