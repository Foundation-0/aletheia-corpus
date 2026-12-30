import Mathlib
import ZilberPink.ModularCurves.LocalBranches.PointNeighbourhood

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.P.LocalBranches

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem qParamOne_sub_int (x : ℂ) (k : ℤ) : ee (x - k) = ee x := by
  unfold ee
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x - k) =
      2 * Real.pi * Complex.I * x + (-k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem mobius_T_zpow (k : ℤ) {w : ℂ} (hw : w ∈ UpperHalfPlaneSet₅) : moebiusActionComplex (ModularGroup.T ^ k) w = w + k := by
  have h := moebius_coe_eq_smul (ModularGroup.T ^ k) ⟨w, hw⟩
  rw [ModularGroup.coe_T_zpow_smul_eq] at h
  exact h

theorem cusp_param (M : ℕ+) (y1 : ℝ) (w : ℂ) (a : ℝ) (ha : a * M = w.re) :
    (M : ℂ) * (((a : ℝ) : ℂ) + Complex.I * ((w.im / M - y1 : ℝ) : ℂ)) +
      Complex.I * ((M : ℂ) * y1) = w := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast PNat.ne_zero M
  apply Complex.ext
  · simp
    linarith [mul_comm a (M : ℝ)]
  · simp
    field_simp
    ring

theorem isNondegenerateQuotient_cusp : IsNondegenerateQuotient 1 (JInvariantLift.mkO hInf ZilberPinkModularCurves.J.J1_holds.2.2.2.1) := by
  intro p hp hev
  have hJ1 := ZilberPinkModularCurves.J.J1_holds
  obtain ⟨Y0, C, hY0⟩ := hJ1.2.2.2.2.2
  have hfB := JInvariantLift.fn_mkO_eventuallyEq hInf hJ1.2.2.2.1
  have hf1 : fn (1 : O) =ᶠ[𝓝 0] 1 := fn_of_germ _ _ rfl
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp (hev.and (hfB.and hf1))
  obtain ⟨Yε, hYε0, hYε⟩ := exists_norm_expTwoPiI_lt hε
  set Y' := max (max Yε Y0) 0 with hY'
  have hroot : ∀ z : ℂ, Y' < z.im → p.eval (modularJComplex₂ z) = 0 := by
    intro z hz
    have h1 : Yε ≤ z.im := by linarith [le_max_left Yε Y0, le_max_left (max Yε Y0) 0]
    have h2 : Y0 ≤ z.im := by linarith [le_max_right Yε Y0, le_max_left (max Yε Y0) 0]
    obtain ⟨hn, hB, h1'⟩ := hb (show dist (ee z) 0 < ε by rw [dist_zero_right]; exact hYε z h1)
    have hB' : fn (JInvariantLift.mkO hInf hJ1.2.2.2.1) (ee z) = hInf (ee z) := hB
    have h1'' : fn (1 : O) (ee z) = 1 := h1'
    have hj := (hY0 z h2).1
    have hne : hInf (ee z) ≠ 0 := fun h => by rw [h, mul_zero] at hj; exact zero_ne_one hj
    have hn2 : ¬(fn (JInvariantLift.mkO hInf hJ1.2.2.2.1) (ee z) ≠ 0 ∧
        p.eval (fn (1 : O) (ee z) / fn (JInvariantLift.mkO hInf hJ1.2.2.2.1) (ee z)) ≠ 0) := hn
    rw [hB', h1''] at hn2
    have hval : 1 / hInf (ee z) = modularJComplex₂ z := by
      rw [one_div]
      exact (eq_inv_of_mul_eq_one_left hj).symm
    rw [hval] at hn2
    by_contra hc
    exact hn2 ⟨hne, hc⟩
  have hUo : IsOpen {z : ℂ | Y' < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hUH : {z : ℂ | Y' < z.im} ⊆ UpperHalfPlaneSet₅ := fun z hz => by
    show 0 < z.im
    have : (0 : ℝ) ≤ Y' := le_max_right _ _
    exact lt_of_le_of_lt this hz
  have hUne : ({z : ℂ | Y' < z.im}).Nonempty := ⟨Complex.I * ((Y' + 1 : ℝ) : ℂ), by simp⟩
  refine jInvariant_image_infinite_of_isOpen hJ1 hUo hUH hUne ((Polynomial.finite_setOf_isRoot hp).subset ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact hroot z hz

theorem cuspNeighbourhood_of_jInvariant (hJ3c : J3c) : P4b := by
  classical
  intro n V i hi
  have hJ1 := ZilberPinkModularCurves.J.J1_holds
  obtain ⟨Y0, C, hY0⟩ := hJ1.2.2.2.2.2
  set Bh := JInvariantLift.mkO hInf hJ1.2.2.2.1 with hBhdef
  obtain ⟨M, Ymin, -, hcore⟩ := core hJ3c V i hi 1 Bh isNondegenerateQuotient_cusp
  have hM0 : (M : ℕ) ≠ 0 := PNat.ne_zero M
  have hMr : (0 : ℝ) < M := by exact_mod_cast PNat.pos M
  have hfB := JInvariantLift.fn_mkO_eventuallyEq hInf hJ1.2.2.2.1
  have hf1 : fn (1 : O) =ᶠ[𝓝 0] 1 := fn_of_germ _ _ rfl
  obtain ⟨ε1, hε1, hb1⟩ := Metric.eventually_nhds_iff.mp (hfB.and hf1)
  obtain ⟨Yε, -, hYε⟩ := exists_norm_expTwoPiI_lt hε1
  set y1 := max Ymin 1 with hyp528
  have hy11 : 1 ≤ y1 := le_max_right _ _
  set φi : ℂ → ℂ := fun _ => Complex.I * ((M : ℂ) * y1) with hφidef
  have hφim : ∀ q, (φi q).im = M * y1 := fun q => by simp [hφidef]
  obtain ⟨BB, hBBp, hBBc⟩ := hcore y1 (le_max_left _ _) M φi (differentiableOn_const _)
    ⟨‖Complex.I * ((M : ℂ) * y1)‖, fun _ _ => le_rfl⟩
    ⟨M * y1, by positivity, fun q _ => (hφim q).ge⟩
  obtain ⟨Yt, hYt⟩ := over_threshold hJ1 BB V.G
  set Ys := max Yt 1 with hYsdef
  have hYs1 : 1 ≤ Ys := le_max_right _ _
  set Y := max (M * (Ys + y1)) (max Yε Y0) with hYdef
  have hβi : ∀ β ∈ BB, ∀ u : ℂ, β.β u i = (M : ℂ) * u + Complex.I * ((M : ℂ) * y1) := by
    intro β hβ u
    obtain ⟨he, hφ, -⟩ := hBBp β hβ
    simp [Piece.β, he, hφ, hφidef]
  have hhit : ∀ β ∈ BB, ∀ w : ℂ, M * y1 < w.im → ∃ u ∈ UpperHalfPlaneSet₅, β.β u i = w := by
    intro β hβ w hw
    refine ⟨((w.re / M : ℝ) : ℂ) + Complex.I * ((w.im / M - y1 : ℝ) : ℂ), ?_, ?_⟩
    · show 0 < (((w.re / M : ℝ) : ℂ) + Complex.I * ((w.im / M - y1 : ℝ) : ℂ)).im
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
      rw [sub_pos, lt_div_iff₀ hMr]
      linarith
    · rw [hβi β hβ]
      exact cusp_param M y1 w _ (by field_simp)
  have hover : ∀ β ∈ BB, ∀ u : ℂ, Ys ≤ u.im → modularJTuple₂ (β.β u) ∈ V.V → Over β V := by
    intro β hβ u hu hV
    refine over_of V β i (fun k hk => ?_) ?_ (hYt β hβ u (le_trans (le_max_left _ _) hu) hV)
    · obtain ⟨-, -, hc⟩ := hBBp β hβ
      obtain ⟨he, w, hw⟩ := hc k hk
      exact ⟨he, w, fun u _ => by simp [Piece.β, he, hw]⟩
    · have hUo : IsOpen {w : ℂ | M * y1 < w.im} := isOpen_lt continuous_const Complex.continuous_im
      have hUH : {w : ℂ | M * y1 < w.im} ⊆ UpperHalfPlaneSet₅ := fun w hw => by
        show 0 < w.im
        have : (0 : ℝ) ≤ M * y1 := by positivity
        exact lt_of_le_of_lt this hw
      have hUne : ({w : ℂ | M * y1 < w.im}).Nonempty :=
        ⟨Complex.I * ((M * y1 + 1 : ℝ) : ℂ), by simp⟩
      refine (jInvariant_image_infinite_of_isOpen hJ1 hUo hUH hUne).mono (Set.image_mono ?_)
      intro w hw
      obtain ⟨u, hu, hβu⟩ := hhit β hβ w hw
      exact ⟨u, hu, hβu⟩
  have hYM : M * (Ys + y1) ≤ Y := le_max_left _ _
  refine ⟨Y, ↑(BB.filter (fun β => Over β V)), Finset.finite_toSet _, fun β hβ => ?_, ?_,
    fun β hβ w hw => hhit β (Finset.mem_filter.mp hβ).1 w ?_⟩
  · obtain ⟨hβB, hO⟩ := Finset.mem_filter.mp hβ
    refine ⟨hO, ?_⟩
    rw [(hBBp β hβB).1]
    exact PNat.pos M
  · intro z hz hV hzi
    have hzY0 : Y0 ≤ (z i).im := by linarith [le_max_right Yε Y0, le_max_right (M * (Ys + y1)) (max Yε Y0)]
    have hzYε : Yε ≤ (z i).im := by linarith [le_max_left Yε Y0, le_max_right (M * (Ys + y1)) (max Yε Y0)]
    set x := (z i).re / M with hxdef
    set kk : ℤ := ⌊x⌋ * ((M : ℕ) : ℤ) with hkkdef
    set u : ℂ := ((Int.fract x : ℝ) : ℂ) + Complex.I * (((z i).im / M - y1 : ℝ) : ℂ) with hudef
    have hfr : Int.fract x * M = (z i - kk).re := by
      rw [Complex.sub_re, Complex.intCast_re, hkkdef]
      push_cast
      rw [← Int.self_sub_floor, hxdef]
      field_simp
    have hzu : (M : ℂ) * u + Complex.I * ((M : ℂ) * y1) = z i - kk := by
      have h := cusp_param M y1 (z i - kk) (Int.fract x) hfr
      rw [Complex.sub_im, Complex.intCast_im, sub_zero] at h
      exact h
    have huim : u.im = (z i).im / M - y1 := by simp [hudef]
    have huY : Ys ≤ u.im := by
      rw [huim, le_sub_iff_add_le, le_div_iff₀ hMr]
      linarith
    have hu0 : 0 < u.im := by linarith
    have huR : u ∈ R := ⟨by simp [hudef, Int.fract_nonneg], by
      have h := (Int.fract_lt_one x).le
      simpa [hudef] using h, by linarith⟩
    have hq : ee (u + Complex.I * y1) ^ (M : ℕ) = ee (z i) := by
      rw [← qParamOne_sub_int (z i) kk, ← hzu, ← add_zero ((M : ℂ) * u + _), show
        (M : ℂ) * u + Complex.I * ((M : ℂ) * y1) + 0 = ((M : ℕ) : ℂ) * (u + Complex.I * y1) + 0 by
          push_cast
          ring, qParamOne_nat_mul_add]
      simp [ee]
    have ht : dist (ee (z i)) 0 < ε1 := by
      rw [dist_zero_right]
      exact hYε _ hzYε
    obtain ⟨hB1, h11⟩ := hb1 ht
    have hB1' : fn Bh (ee (z i)) = hInf (ee (z i)) := hB1
    have h11' : fn (1 : O) (ee (z i)) = 1 := h11
    have hj := (hY0 (z i) hzY0).1
    have hne : hInf (ee (z i)) ≠ 0 := fun h => by rw [h, mul_zero] at hj; exact zero_ne_one hj
    obtain ⟨β, hβ, hg⟩ := hBBc z hz hV u hu0 (by rw [hq, hB1']; exact hne)
      (by rw [hq, hB1', h11', one_div]; exact eq_inv_of_mul_eq_one_left hj)
    choose g hg' using hg
    let γ : Fin n → SL(2, ℤ) := fun k => if h : k = i then ModularGroup.T ^ kk else g k h
    have hz_eq : z = act γ (β.β u) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [act, γ, dif_pos rfl]
        rw [mobius_T_zpow kk (beta_mem_Hc β hu0 _), hβi β hβ u, hzu]
        ring
      · simp only [act, γ, dif_neg hk]
        exact hg' k hk
    have hVβ : modularJTuple₂ (β.β u) ∈ V.V := by
      rw [← jInvariantTuple_act hJ1 γ (fun k => beta_mem_Hc β hu0 k), ← hz_eq]
      exact hV
    refine ⟨β, Finset.mem_filter.mpr ⟨hβ, hover β hβ u huY hVβ⟩, u, huR, γ, ?_, hz_eq⟩
    simp only [γ, dif_pos rfl]
    exact Subgroup.zpow_mem_zpowers _ _
  · have : (0 : ℝ) ≤ M * Ys := by positivity
    nlinarith

end

end ZilberPinkModularCurves.P.LocalBranches

namespace ZilberPinkModularCurves.P

theorem P4_of_J3 (hJ3 : J3) : P4 :=
  ⟨LocalBranches.P4a_of_J3c hJ3.2.2, LocalBranches.cuspNeighbourhood_of_jInvariant hJ3.2.2⟩

end ZilberPinkModularCurves.P
