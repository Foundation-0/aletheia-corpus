import Mathlib
import ZilberPink.ModularCurves.LocalBranches.Branches

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.P.LocalBranches

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem exists_root_small {t : ℂ} (ht : t ≠ 0) {M : ℕ} (hM : M ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (htc : ‖t‖ < c ^ M) : ∃ s : ℂ, s ^ M = t ∧ s ≠ 0 ∧ ‖s‖ < c := by
  refine ⟨t ^ ((M : ℂ)⁻¹), Complex.cpow_nat_inv_pow t hM, ?_, ?_⟩
  · intro h
    apply ht
    rw [← Complex.cpow_nat_inv_pow t hM, h, zero_pow hM]
  · by_contra h
    push_neg at h
    have h2 := pow_le_pow_left₀ hc h M
    rw [← norm_pow, Complex.cpow_nat_inv_pow t hM] at h2
    linarith

theorem hit {ρ1 : ℝ} (hρ : 0 < ρ1) {M : ℕ} (hM : M ≠ 0) (Y : ℝ) {t : ℂ} (ht : t ≠ 0)
    (htc : ‖t‖ < (ρ1 * Real.exp (-2 * Real.pi * Y)) ^ M) :
    ∃ u : ℂ, ((ρ1 : ℂ) * ee u) ^ M = t ∧ 0 ≤ u.re ∧ u.re ≤ 1 ∧ Y < u.im := by
  obtain ⟨s, hs, hs0, hsc⟩ := exists_root_small ht hM (by positivity) htc
  have hρc : (ρ1 : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hq : s / ρ1 ≠ 0 := div_ne_zero hs0 hρc
  obtain ⟨u, hu, hre0, hre1, him⟩ := exists_expTwoPiI_eq hq
  refine ⟨u, ?_, hre0, hre1, ?_⟩
  · rw [hu, mul_div_cancel₀ _ hρc, hs]
  · rw [him]
    have h1 : ‖s / ρ1‖ < Real.exp (-2 * Real.pi * Y) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_lt_iff₀ hρ, mul_comm]
      exact hsc
    have h2 : Real.log ‖s / ρ1‖ < -2 * Real.pi * Y := by
      rw [Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hq)]
      exact h1
    rw [lt_div_iff₀ (by positivity)]
    linarith

theorem norm_pow_small {ρ1 : ℝ} (h0 : 0 < ρ1) (h1 : ρ1 ≤ 1) {M : ℕ} (hM : M ≠ 0) {q : ℂ}
    (hq : ‖q‖ ≤ 1) : ‖((ρ1 : ℂ) * q) ^ M‖ ≤ ρ1 := by
  have hn : ‖(ρ1 : ℂ) * q‖ ≤ ρ1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    calc ρ1 * ‖q‖ ≤ ρ1 * 1 := mul_le_mul_of_nonneg_left hq h0.le
      _ = ρ1 := mul_one _
  rw [norm_pow]
  exact (pow_le_of_le_one (norm_nonneg _) (hn.trans h1) hM).trans hn

theorem analyticAt_jInvariant_add {z0 : ℂ} (hz0 : z0 ∈ UpperHalfPlaneSet₅) : AnalyticAt ℂ (fun t => modularJComplex₂ (z0 + t)) 0 := by
  have h : AnalyticAt ℂ modularJComplex₂ (z0 + 0) := by
    rw [add_zero]
    exact ZilberPinkModularCurves.J.J1_holds.1.1.analyticAt (ZilberPinkModularCurves.A.TaylorAndDominanceEstimates.hc_open.mem_nhds hz0)
  exact h.comp (analyticAt_const.add analyticAt_id)

theorem ball_sub_Hc {z0 : ℂ} {r : ℝ} (hr : r ≤ z0.im) : ball z0 r ⊆ UpperHalfPlaneSet₅ := by
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  have h := Complex.abs_im_le_norm (w - z0)
  rw [Complex.sub_im] at h
  show 0 < w.im
  linarith [neg_abs_le (w.im - z0.im)]

theorem isNondegenerateQuotient_point {z0 : ℂ} (hz0 : z0 ∈ UpperHalfPlaneSet₅) :
    IsNondegenerateQuotient (JInvariantLift.mkO (fun t => modularJComplex₂ (z0 + t)) (analyticAt_jInvariant_add hz0)) 1 := by
  intro p hp hev
  have hfA := JInvariantLift.fn_mkO_eventuallyEq (fun t => modularJComplex₂ (z0 + t)) (analyticAt_jInvariant_add hz0)
  have hf1 : fn (1 : O) =ᶠ[𝓝 0] 1 := fn_of_germ _ _ rfl
  have h2 : ∀ᶠ t in 𝓝 (0 : ℂ), p.eval (modularJComplex₂ (z0 + t)) = 0 := by
    filter_upwards [hev, hfA, hf1] with t h1 h2 h3
    have h2' : fn (JInvariantLift.mkO (fun t => modularJComplex₂ (z0 + t)) (analyticAt_jInvariant_add hz0)) t =
      modularJComplex₂ (z0 + t) := h2
    have h3' : fn (1 : O) t = 1 := h3
    rw [h2', h3'] at h1
    simpa using h1
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h2
  have hr : 0 < min ε z0.im := lt_min hε hz0
  refine jInvariant_image_infinite_of_isOpen ZilberPinkModularCurves.J.J1_holds isOpen_ball (ball_sub_Hc (min_le_right _ _))
    ⟨z0, mem_ball_self hr⟩ ((Polynomial.finite_setOf_isRoot hp).subset ?_)
  rintro _ ⟨w, hw, rfl⟩
  have h := hb (show dist (w - z0) 0 < ε by
    rw [dist_zero_right, ← dist_eq_norm]
    exact lt_of_lt_of_le hw (min_le_left _ _))
  rw [add_sub_cancel] at h
  exact h

theorem mobius_one_apply (w : ℂ) : moebiusActionComplex 1 w = w := by simp [moebiusActionComplex]

theorem P4a_of_J3c (hJ3c : J3c) : P4a := by
  classical
  intro n V i hi z0 hz0
  have hJ1 := ZilberPinkModularCurves.J.J1_holds
  set A := JInvariantLift.mkO (fun t => modularJComplex₂ (z0 + t)) (analyticAt_jInvariant_add hz0) with hAdef
  obtain ⟨M, Ymin, -, hcore⟩ := core hJ3c V i hi A 1 (isNondegenerateQuotient_point hz0)
  have hM0 : (M : ℕ) ≠ 0 := PNat.ne_zero M
  have hfA := JInvariantLift.fn_mkO_eventuallyEq (fun t => modularJComplex₂ (z0 + t)) (analyticAt_jInvariant_add hz0)
  have hf1 : fn (1 : O) =ᶠ[𝓝 0] 1 := fn_of_germ _ _ rfl
  obtain ⟨ε1, hε1, hb1⟩ := Metric.eventually_nhds_iff.mp (hfA.and hf1)
  obtain ⟨Y2, -, hY2⟩ := exp_small (lt_min one_pos (half_pos hz0))
  set y1 := max Ymin Y2 with hyp528
  set ρ1 := Real.exp (-2 * Real.pi * y1) with hρ1def
  have hρ1 : ρ1 < min 1 (z0.im / 2) := hY2 y1 (le_max_right _ _)
  have hρ0 : 0 < ρ1 := Real.exp_pos _
  have hρ11 : ρ1 ≤ 1 := (lt_of_lt_of_le hρ1 (min_le_left _ _)).le
  have hρ12 : ρ1 < z0.im / 2 := lt_of_lt_of_le hρ1 (min_le_right _ _)
  set φi : ℂ → ℂ := fun q => z0 + ((ρ1 : ℂ) * q) ^ (M : ℕ) with hφidef
  have hφd : DifferentiableOn ℂ φi (ball 0 1) :=
    ((differentiable_const _).add (((differentiable_const _).mul differentiable_id).pow _)).differentiableOn
  have hsm : ∀ q ∈ ball (0 : ℂ) 1, ‖((ρ1 : ℂ) * q) ^ (M : ℕ)‖ ≤ ρ1 := fun q hq =>
    norm_pow_small hρ0 hρ11 hM0 (by rw [mem_ball, dist_zero_right] at hq; exact hq.le)
  obtain ⟨BB, hBBp, hBBc⟩ := hcore y1 (le_max_left _ _) 0 φi hφd
    ⟨‖z0‖ + 1, fun q hq => (norm_add_le _ _).trans (by linarith [hsm q hq])⟩
    ⟨z0.im / 2, half_pos hz0, fun q hq => by
      have h1 := Complex.abs_im_le_norm (((ρ1 : ℂ) * q) ^ (M : ℕ))
      have h2 := neg_abs_le (((ρ1 : ℂ) * q) ^ (M : ℕ)).im
      simp only [hφidef, Complex.add_im]
      linarith [hsm q hq]⟩
  obtain ⟨Yt, hYt⟩ := over_threshold hJ1 BB V.G
  set Ys := max Yt 1 with hYsdef
  set ρ := min ε1 ((ρ1 * Real.exp (-2 * Real.pi * Ys)) ^ (M : ℕ)) with hρdef
  have hρpos : 0 < ρ := lt_min hε1 (by positivity)
  have hρle : ρ ≤ (ρ1 * Real.exp (-2 * Real.pi * Ys)) ^ (M : ℕ) := min_le_right _ _
  have hβi : ∀ β ∈ BB, ∀ u : ℂ, β.β u i = z0 + ((ρ1 : ℂ) * ee u) ^ (M : ℕ) := by
    intro β hβ u
    obtain ⟨he, hφ, -⟩ := hBBp β hβ
    simp [Piece.β, he, hφ, hφidef]
  have hhit : ∀ β ∈ BB, ∀ w : ℂ, 0 < ‖w - z0‖ → ‖w - z0‖ < ρ → ∃ u ∈ UpperHalfPlaneSet₅, β.β u i = w := by
    intro β hβ w hw0 hw
    obtain ⟨u, hu, -, -, him⟩ := hit hρ0 hM0 Ys (norm_pos_iff.mp hw0) (lt_of_lt_of_le hw hρle)
    refine ⟨u, show 0 < u.im by linarith [le_max_right Yt 1], ?_⟩
    rw [hβi β hβ u, hu]
    ring
  have hover : ∀ β ∈ BB, ∀ u : ℂ, Ys ≤ u.im → modularJTuple₂ (β.β u) ∈ V.V → Over β V := by
    intro β hβ u hu hV
    refine over_of V β i (fun k hk => ?_) ?_ (hYt β hβ u (le_trans (le_max_left _ _) hu) hV)
    · obtain ⟨-, -, hc⟩ := hBBp β hβ
      obtain ⟨he, w, hw⟩ := hc k hk
      exact ⟨he, w, fun u _ => by simp [Piece.β, he, hw]⟩
    · let U : Set ℂ := ball z0 ρ ∩ {z0}ᶜ
      have hUo : IsOpen U := isOpen_ball.inter isOpen_compl_singleton
      have hUH : U ⊆ UpperHalfPlaneSet₅ := fun w hw => ball_sub_Hc (r := ρ) (by
        have h1 : (ρ1 * Real.exp (-2 * Real.pi * Ys)) ^ (M : ℕ) ≤ ρ1 * Real.exp (-2 * Real.pi * Ys) :=
          pow_le_of_le_one (by positivity) (by
            have : Real.exp (-2 * Real.pi * Ys) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              nlinarith [Real.pi_pos, le_max_right Yt 1]
            nlinarith) hM0
        have h2 : ρ1 * Real.exp (-2 * Real.pi * Ys) ≤ ρ1 := by
          have : Real.exp (-2 * Real.pi * Ys) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            nlinarith [Real.pi_pos, le_max_right Yt 1]
          nlinarith
        linarith) hw.1
      have hUne : U.Nonempty := by
        refine ⟨z0 + ((ρ / 2 : ℝ) : ℂ), ?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (half_pos hρpos)]
          linarith
        · intro h
          have h' : ((ρ / 2 : ℝ) : ℂ) = 0 := by
            have := congrArg (fun x => x - z0) (Set.mem_singleton_iff.mp h)
            simpa using this
          have : ρ / 2 = 0 := by exact_mod_cast h'
          linarith
      refine (jInvariant_image_infinite_of_isOpen hJ1 hUo hUH hUne).mono (Set.image_mono ?_)
      intro w hw
      have hw1 : ‖w - z0‖ < ρ := by rw [← dist_eq_norm]; exact hw.1
      have hw0 : 0 < ‖w - z0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.2)
      obtain ⟨u, hu, hβu⟩ := hhit β hβ w hw0 hw1
      exact ⟨u, hu, hβu⟩
  refine ⟨ρ, hρpos, ↑(BB.filter (fun β => Over β V)), Finset.finite_toSet _,
    fun β hβ => (Finset.mem_filter.mp hβ).2, ?_, fun β hβ => hhit β (Finset.mem_filter.mp hβ).1⟩
  intro z hz hV hzi0 hzi
  obtain ⟨u, hu, hre0, hre1, him⟩ :=
    hit hρ0 hM0 Ys (norm_pos_iff.mp hzi0) (lt_of_lt_of_le hzi hρle)
  have huR : u ∈ R := ⟨hre0, hre1, by linarith [le_max_right Yt 1]⟩
  have hu0 : 0 < u.im := by linarith [le_max_right Yt 1]
  have hq : ee (u + Complex.I * y1) ^ (M : ℕ) = z i - z0 := by rw [expTwoPiI_add_I_mul, ← hρ1def, hu]
  have ht : dist (z i - z0) 0 < ε1 := by
    rw [dist_zero_right]
    exact lt_of_lt_of_le hzi (min_le_left _ _)
  obtain ⟨hA1, hB1⟩ := hb1 ht
  have hA1' : fn A (z i - z0) = modularJComplex₂ (z0 + (z i - z0)) := hA1
  have hB1' : fn (1 : O) (z i - z0) = 1 := hB1
  obtain ⟨β, hβ, hg⟩ := hBBc z hz hV u hu0 (by rw [hq, hB1']; exact one_ne_zero)
    (by rw [hq, hA1', hB1', div_one, add_sub_cancel])
  choose g hg' using hg
  let γ : Fin n → SL(2, ℤ) := fun k => if h : k = i then 1 else g k h
  have hz_eq : z = act γ (β.β u) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [act, γ, dif_pos rfl, mobius_one_apply]
      rw [hβi β hβ u, hu]
      ring
    · simp only [act, γ, dif_neg hk]
      exact hg' k hk
  have hVβ : modularJTuple₂ (β.β u) ∈ V.V := by
    rw [← jInvariantTuple_act hJ1 γ (fun k => beta_mem_Hc β hu0 k), ← hz_eq]
    exact hV
  refine ⟨β, Finset.mem_filter.mpr ⟨hβ, hover β hβ u him.le hVβ⟩, u, huR, γ, by simp [γ], hz_eq⟩

end

end ZilberPinkModularCurves.P.LocalBranches
