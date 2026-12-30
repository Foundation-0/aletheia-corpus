import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.TrigonometricInterpolant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.InterpolationBounds

open Complex Set Filter Topology Metric

theorem strip_main : IsogenyEstimate.TranscendenceArgument.A.A1strip := by
  intro φ Y M ε n hodd hnY hε hd hper hM hnode t ht
  obtain ⟨p, hp⟩ := hodd
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hnY
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp; linarith))
  have hclU : closure (im ⁻¹' Ioo (-Y) Y) = {t : ℂ | |t.im| ≤ Y} := by
    rw [Complex.closure_preimage_im, closure_Ioo (by linarith)]
    ext z; simp [abs_le]
  have hUo : IsOpen (im ⁻¹' Ioo (-Y) Y) := isOpen_Ioo.preimage continuous_im
  have hUS : im ⁻¹' Ioo (-Y) Y ⊆ {t : ℂ | |t.im| ≤ Y} := by rw [← hclU]; exact subset_closure
  have hQd : Differentiable ℂ (sint φ p n) := by unfold sint trigKernel; fun_prop
  have hsd : Differentiable ℂ (sinPiMul n) := fun z => (sinPiMul_hasDerivAt n z).differentiableAt
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun w => φ w - sint φ p n w := ⟨_, rfl⟩
  have hgd : DifferentiableOn ℂ g (im ⁻¹' Ioo (-Y) Y) := by
    rw [hg]; exact (hd.mono hUS).sub hQd.differentiableOn
  have hgc : ContinuousOn g (closure (im ⁻¹' Ioo (-Y) Y)) := by
    rw [hclU, hg]; exact hd.continuousOn.sub hQd.continuous.continuousOn
  have hgper : ∀ w : ℂ, |w.im| ≤ Y → g (w + 1) = g w := by
    intro w hw; rw [hg]; simp only [trigInterp_add_one, hper w hw]
  have hgzero : ∀ z, sinPiMul n z = 0 → g z = 0 := by
    intro z hz; rw [hg]; exact (sub_sint_eq_zero_of_sinPiMul_eq_zero φ hp hY.le hper hz).1
  have hzU : ∀ z, sinPiMul n z = 0 → z ∈ im ⁻¹' Ioo (-Y) Y := by
    intro z hz
    have := (sub_sint_eq_zero_of_sinPiMul_eq_zero φ hp hY.le hper hz).2
    simp only [mem_preimage, mem_Ioo, this]; constructor <;> linarith
  have hzero : ∀ z ∈ im ⁻¹' Ioo (-Y) Y, sinPiMul n z = 0 → g z = 0 ∧ deriv (sinPiMul n) z ≠ 0 :=
    fun z _ hz => ⟨hgzero z hz, sinPiMul_deriv_ne hn hz⟩
  have hout : ∀ z ∈ closure (im ⁻¹' Ioo (-Y) Y), z ∉ im ⁻¹' Ioo (-Y) Y → sinPiMul n z ≠ 0 :=
    fun z _ hz h0 => hz (hzU z h0)
  have hDC := quo_diffContOnCl hUo hgd hsd hgc hzero hout
  have hcont : ContinuousOn (quo g (sinPiMul n)) {t : ℂ | |t.im| ≤ Y} := hclU ▸ hDC.continuousOn
  have hanti : ∀ u : ℂ, |u.im| ≤ Y → quo g (sinPiMul n) (u + 1) = - quo g (sinPiMul n) u := by
    intro u hu
    by_cases hs0 : sinPiMul n u = 0
    · have huU := hzU u hs0
      have hs1 : sinPiMul n (u + 1) = 0 := by rw [sinPiMul_add_one hp, hs0, neg_zero]
      rw [quo_eq_of_eq hs1, quo_eq_of_eq hs0]
      have hdg : deriv g (u + 1) = deriv g u := by
        rw [← deriv_comp_add_const]
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [hUo.mem_nhds huU] with x hx
        exact hgper x (hUS hx)
      rw [hdg, sinPiMul_deriv_add_one hp, div_neg]
    · have hs1 : sinPiMul n (u + 1) ≠ 0 := by rw [sinPiMul_add_one hp]; exact neg_ne_zero.2 hs0
      rw [quo_eq_of_ne hs1, quo_eq_of_ne hs0, hgper u hu, sinPiMul_add_one hp, div_neg]
  have hnormk : ∀ m : ℕ, ∀ u : ℂ, |u.im| ≤ Y → ‖quo g (sinPiMul n) (u + m)‖ = ‖quo g (sinPiMul n) u‖ := by
    intro m
    induction m with
    | zero => intro u _; simp
    | succ k ih =>
      intro u hu
      have hk : |(u + (k : ℂ)).im| ≤ Y := by simpa using hu
      rw [Nat.cast_succ, ← add_assoc, hanti _ hk, norm_neg, ih u hu]

  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ, ∀ z ∈ (re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y), ‖quo g (sinPiMul n) z‖ ≤ Kb := by
    have hK0S : re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y ⊆ {t : ℂ | |t.im| ≤ Y} := by
      intro z hz; simp only [mem_inter_iff, mem_preimage, mem_Icc] at hz
      show |z.im| ≤ Y
      exact abs_le.2 hz.2
    have hK0c : IsCompact (re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y) := by
      refine Metric.isCompact_of_isClosed_isBounded
        ((isClosed_Icc.preimage continuous_re).inter (isClosed_Icc.preimage continuous_im)) ?_
      refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1 + Y)).subset ?_
      intro z hz
      simp only [mem_inter_iff, mem_preimage, mem_Icc] at hz
      rw [mem_closedBall, dist_zero_right]
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      have h1 : |z.re| ≤ 1 := abs_le.2 ⟨by linarith, hz.1.2⟩
      have h2 : |z.im| ≤ Y := abs_le.2 hz.2
      linarith
    exact hK0c.exists_bound_of_continuousOn (hcont.mono hK0S)
  have hbound : ∀ z : ℂ, |z.im| ≤ Y → ‖quo g (sinPiMul n) z‖ ≤ Kb := by
    intro z hz
    have hz0 : z - (⌊z.re⌋ : ℂ) ∈ re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y := by
      have h1 := Int.floor_le z.re
      have h2 := Int.lt_floor_add_one z.re
      simp only [mem_inter_iff, mem_preimage, mem_Icc, Complex.sub_re, Complex.sub_im,
        Complex.intCast_re, Complex.intCast_im, sub_zero]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.1 hz⟩
    have hz0S : |(z - (⌊z.re⌋ : ℂ)).im| ≤ Y := by simpa using hz
    obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg ⌊z.re⌋
    · have : z = (z - (⌊z.re⌋ : ℂ)) + (m : ℂ) := by rw [hm]; push_cast; ring
      rw [this, hnormk m _ hz0S]; exact hKb _ hz0
    · have : z - (⌊z.re⌋ : ℂ) = z + (m : ℂ) := by rw [hm]; push_cast; ring
      rw [← hnormk m z hz, ← this]; exact hKb _ hz0
  have hsh : 0 < Real.sinh (Real.pi * n * Y) := Real.sinh_pos_iff.2 (by positivity)
  have hbdry : ∀ z : ℂ, |z.im| = Y →
      ‖quo g (sinPiMul n) z‖ ≤ (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
    intro z hz
    have hlow := sinPiMul_norm_ge n z
    have habs : |Real.sinh (Real.pi * n * z.im)| = Real.sinh (Real.pi * n * Y) := by
      rcases abs_eq (hY.le) |>.1 hz with h | h
      · rw [h, abs_of_pos hsh]
      · rw [h, mul_neg, Real.sinh_neg, abs_neg, abs_of_pos hsh]
    rw [habs] at hlow
    have hs0 : sinPiMul n z ≠ 0 := by intro h0; rw [h0, norm_zero] at hlow; linarith
    rw [quo_eq_of_ne hs0, norm_div]
    have hgz : ‖g z‖ ≤ M + n * ε * Real.exp (Real.pi * n * Y) := by
      rw [hg]
      have h1 := norm_sub_le (φ z) (sint φ p n z)
      have h2 := hM z (le_of_eq hz)
      have h3 := norm_trigInterp_le φ hp hnode z
      have h4 : Real.exp (2 * Real.pi * p * |z.im|) ≤ Real.exp (Real.pi * n * Y) := by
        apply Real.exp_le_exp.2
        rw [hz]
        have : (n : ℝ) = 2 * p + 1 := by rw [hp]; push_cast; ring
        rw [this]; nlinarith [Real.pi_pos]
      have h5 : n * ε * Real.exp (2 * Real.pi * p * |z.im|) ≤ n * ε * Real.exp (Real.pi * n * Y) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      simp only
      linarith
    have hA : 0 ≤ M + n * ε * Real.exp (Real.pi * n * Y) := le_trans (norm_nonneg _) hgz
    rw [div_le_div_iff₀ (by linarith) hsh]
    nlinarith [norm_nonneg (g z), mul_le_mul_of_nonneg_left hlow hA]
  have hPL : ∀ z : ℂ, |z.im| ≤ Y →
      ‖quo g (sinPiMul n) z‖ ≤ (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
    intro z hz
    have hz' := abs_le.1 hz
    refine PhragmenLindelof.horizontal_strip (a := -Y) (b := Y) hDC ?_ ?_ ?_ hz'.1 hz'.2
    · refine ⟨0, div_pos Real.pi_pos (by linarith), 0, ?_⟩
      simp only [zero_mul, Real.exp_zero]
      refine Asymptotics.IsBigO.of_bound Kb ?_
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with w hw
      rw [norm_one, mul_one]; exact hbound w (hUS hw)
    · intro w hw; exact hbdry w (by rw [hw, abs_neg, abs_of_pos hY])
    · intro w hw; exact hbdry w (by rw [hw, abs_of_pos hY])

  have htS : |t.im| ≤ Y := ht.trans hnY
  have hnt : (n : ℝ) * |t.im| ≤ 1 := by
    have := (le_div_iff₀ hnR).1 ht; linarith
  have hrepr : φ t = sint φ p n t + sinPiMul n t * quo g (sinPiMul n) t := by
    rw [mul_quo (hgzero t), hg]; ring
  have hQt : ‖sint φ p n t‖ ≤ 24 * n * ε := by
    refine (norm_trigInterp_le φ hp hnode t).trans ?_
    have h1 : Real.exp (2 * Real.pi * p * |t.im|) ≤ Real.exp Real.pi := by
      apply Real.exp_le_exp.2
      have hnn : (n : ℝ) = 2 * p + 1 := by rw [hp]; push_cast; ring
      have : (2 * p : ℝ) * |t.im| ≤ 1 := by rw [hnn] at hnt; nlinarith [abs_nonneg t.im]
      nlinarith [Real.pi_pos]
    have h2 := exp_pi_lt
    calc n * ε * Real.exp (2 * Real.pi * p * |t.im|) ≤ n * ε * 24 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 24 * n * ε := by ring
  have hst : ‖sinPiMul n t‖ ≤ 12 := by
    refine (sinPiMul_norm_le n t).trans (le_trans (Real.cosh_le_cosh.2 ?_) cosh_pi_le)
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hnR]
    nlinarith [Real.pi_pos]
  have hht := hPL t htS
  rw [hrepr]
  calc ‖sint φ p n t + sinPiMul n t * quo g (sinPiMul n) t‖
      ≤ ‖sint φ p n t‖ + ‖sinPiMul n t‖ * ‖quo g (sinPiMul n) t‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ 24 * n * ε + 12 * ((M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y)) :=
        add_le_add hQt (mul_le_mul hst hht (norm_nonneg _) (by norm_num))
    _ = 24 * n * ε + 12 * (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
        rw [mul_div_assoc]

end IsogenyEstimate.TranscendenceArgument.InterpolationBounds

namespace IsogenyEstimate.TranscendenceArgument

theorem A1strip_holds : IsogenyEstimate.TranscendenceArgument.A.A1strip := IsogenyEstimate.TranscendenceArgument.InterpolationBounds.strip_main

end IsogenyEstimate.TranscendenceArgument
