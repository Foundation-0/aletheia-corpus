import Mathlib
import ZilberPink.ModularCurves.LocalBranches.UpperHalfPlane
import ZilberPink.ModularCurves.Analysis.TaylorEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.P.LocalBranches

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

theorem finite_upper {α : Type*} (s : Finset α) (f : α → ℝ) : ∃ Y : ℝ, ∀ a ∈ s, f a ≤ Y :=
  ⟨∑ a ∈ s, |f a|, fun a ha =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun a => |f a|) (fun _ _ => abs_nonneg _) ha)⟩

theorem expTwoPiI_ne_zero₂ (u : ℂ) : ee u ≠ 0 := Complex.exp_ne_zero _

theorem expTwoPiI_entire : Differentiable ℂ ee := fun u =>
  ((differentiableAt_id.const_mul (2 * Real.pi * Complex.I))).cexp

theorem qParamOne_nat_mul_add (e : ℕ) (u w : ℂ) : ee ((e : ℂ) * u + w) = ee u ^ e * ee w := by
  unfold ee
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

theorem exists_norm_expTwoPiI_lt {ε : ℝ} (hε : 0 < ε) : ∃ Y : ℝ, 0 ≤ Y ∧ ∀ u : ℂ, Y ≤ u.im → ‖ee u‖ < ε := by
  refine ⟨|Real.log ε| + 1, by positivity, fun u hu => ?_⟩
  rw [norm_expTwoPiI₄]
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp (Real.log ε) := by
        apply Real.exp_lt_exp.mpr
        have h1 : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
        have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have h3 : 0 ≤ u.im := by linarith [abs_nonneg (Real.log ε)]
        nlinarith [mul_nonneg (sub_nonneg.mpr h2) h3]
    _ = ε := Real.exp_log hε

theorem exists_jC_ne_const (hJ1 : J1) (c : ℂ) : ∃ z ∈ UpperHalfPlaneSet₅, modularJComplex₂ z ≠ c := by
  obtain ⟨Y0, C, hY⟩ := hJ1.2.2.2.2.2
  have hm := le_max_right Y0 (0 : ℝ)
  have hm' := le_max_left Y0 (0 : ℝ)
  have ha := abs_nonneg C
  have hb := abs_nonneg (Real.log ‖c‖)
  set y : ℝ := max Y0 0 + |C| + |Real.log ‖c‖| + 1 with hy
  have hIy : (Complex.I * (y : ℂ)).im = y := by simp
  have hy0 : 0 < y := by linarith
  refine ⟨Complex.I * y, by show 0 < (Complex.I * (y : ℂ)).im; rw [hIy]; exact hy0, fun h => ?_⟩
  have hb2 := (hY (Complex.I * y) (by rw [hIy]; linarith)).2
  rw [h, hIy] at hb2
  have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  nlinarith [le_abs_self C, le_abs_self (Real.log ‖c‖), mul_nonneg (sub_nonneg.mpr h2) hy0.le]

theorem jInvariant_image_infinite_of_isOpen (hJ1 : J1) {U : Set ℂ} (hUo : IsOpen U) (hUH : U ⊆ UpperHalfPlaneSet₅)
    (hne : U.Nonempty) : (modularJComplex₂ '' U).Infinite := by
  intro hfin
  obtain ⟨w, hw⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo w hw
  have hcont : ContinuousOn modularJComplex₂ (ball w ε) := hJ1.1.1.continuousOn.mono (hball.trans hUH)
  have hconst : ∀ x ∈ ball w ε, modularJComplex₂ x = modularJComplex₂ w := fun x hx =>
    (convex_ball w ε).isPreconnected.constant_of_mapsTo hfin.isDiscrete hcont
      (fun y hy => ⟨y, hball hy, rfl⟩) hx (mem_ball_self hε)
  have hA : AnalyticOnNhd ℂ (fun z => modularJComplex₂ z - modularJComplex₂ w) UpperHalfPlaneSet₅ :=
    (hJ1.1.1.sub (differentiableOn_const _)).analyticOnNhd ZilberPinkModularCurves.A.TaylorAndDominanceEstimates.hc_open
  have hev : (fun z => modularJComplex₂ z - modularJComplex₂ w) =ᶠ[𝓝 w] 0 := by
    filter_upwards [ball_mem_nhds w hε] with x hx
    simp [hconst x hx]
  have heq := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    ZilberPinkModularCurves.A.TaylorAndDominanceEstimates.hc_preconnected (hUH hw) hev
  obtain ⟨z, hz, hne⟩ := exists_jC_ne_const hJ1 (modularJComplex₂ w)
  exact hne (sub_eq_zero.mp (heq hz))

theorem mero_eval {n : ℕ} (m : Fin n → ℂ → ℂ) (hm : ∀ k, MeromorphicAt (m k) 0)
    (F : MvPolynomial (Fin n) ℂ) :
    MeromorphicAt (fun q => MvPolynomial.eval (fun k => m k q) F) 0 := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using MeromorphicAt.const a 0
  | add p r hp hr =>
    have h : (fun q => MvPolynomial.eval (fun k => m k q) (p + r)) =
        (fun q => MvPolynomial.eval (fun k => m k q) p) +
          (fun q => MvPolynomial.eval (fun k => m k q) r) := by
      funext q
      simp
    rw [h]
    exact hp.add hr
  | mul_X p k hp =>
    have h : (fun q => MvPolynomial.eval (fun k => m k q) (p * MvPolynomial.X k)) =
        (fun q => MvPolynomial.eval (fun k => m k q) p) * m k := by
      funext q
      simp
    rw [h]
    exact hp.mul (hm k)

theorem diff_eval {n : ℕ} {U : Set ℂ} (m : Fin n → ℂ → ℂ) (hm : ∀ k, DifferentiableOn ℂ (m k) U)
    (F : MvPolynomial (Fin n) ℂ) :
    DifferentiableOn ℂ (fun q => MvPolynomial.eval (fun k => m k q) F) U := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using differentiableOn_const a
  | add p r hp hr =>
    refine (hp.add hr).congr ?_
    intro x _
    simp
  | mul_X p k hp =>
    refine (hp.mul (hm k)).congr ?_
    intro x _
    simp

theorem coord_diff (hJ1 : J1) {n : ℕ} (P : Piece n) (k : Fin n) :
    DifferentiableOn ℂ (fun u => modularJComplex₂ (P.β u k)) UpperHalfPlaneSet₅ := by
  intro u hu
  have hφ : DifferentiableAt ℂ (P.φ k) (ee u) :=
    (P.diff k).differentiableAt (isOpen_ball.mem_nhds (expTwoPiI_mem_ball₂ hu))
  have h1 : DifferentiableAt ℂ (fun u => (P.e k : ℂ) * u + P.φ k (ee u)) u :=
    (differentiableAt_id.const_mul _).add (hφ.comp u (expTwoPiI_entire u))
  have h2 : DifferentiableAt ℂ modularJComplex₂ (P.β u k) :=
    hJ1.1.1.differentiableAt (ZilberPinkModularCurves.A.TaylorAndDominanceEstimates.hc_open.mem_nhds (beta_mem_Hc P hu k))
  exact (h2.comp u h1).differentiableWithinAt

theorem coord_mero (hJ1 : J1) {n : ℕ} (P : Piece n) (k : Fin n) :
    ∃ m : ℂ → ℂ, MeromorphicAt m 0 ∧ ∃ Y : ℝ, ∀ u : ℂ, Y ≤ u.im → modularJComplex₂ (P.β u k) = m (ee u) := by
  have hφ : AnalyticAt ℂ (P.φ k) 0 :=
    (P.diff k).analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  by_cases he : P.e k = 0
  · have hH : P.φ k 0 ∈ UpperHalfPlaneSet₅ := lt_of_lt_of_le P.y0_pos (P.im_ge k 0 h0)
    have hj : AnalyticAt ℂ modularJComplex₂ (P.φ k 0) :=
      hJ1.1.1.analyticAt (ZilberPinkModularCurves.A.TaylorAndDominanceEstimates.hc_open.mem_nhds hH)
    refine ⟨fun q => modularJComplex₂ (P.φ k q), (hj.comp hφ).meromorphicAt, 0, fun u _ => ?_⟩
    simp [Piece.β, he]
  · obtain ⟨Y0, C, hY⟩ := hJ1.2.2.2.2.2
    have hee : AnalyticAt ℂ ee (P.φ k 0) := expTwoPiI_entire.analyticAt _
    have hin : AnalyticAt ℂ (fun q => q ^ P.e k * ee (P.φ k q)) 0 :=
      (analyticAt_id.pow _).mul (hee.comp hφ)
    have hin0 : (fun q : ℂ => q ^ P.e k * ee (P.φ k q)) 0 = 0 := by simp [he]
    have hh : AnalyticAt ℂ (fun q => hInf (q ^ P.e k * ee (P.φ k q))) 0 :=
      AnalyticAt.comp_of_eq (g := hInf) hJ1.2.2.2.1 hin hin0
    refine ⟨fun q => (hInf (q ^ P.e k * ee (P.φ k q)))⁻¹, hh.meromorphicAt.inv, max Y0 1,
      fun u hu => ?_⟩
    have hu1 : 1 ≤ u.im := le_trans (le_max_right _ _) hu
    have huH : u ∈ UpperHalfPlaneSet₅ := show 0 < u.im by linarith
    have him := beta_im P huH k
    have hbe : (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (ee u)).im := by
      simp [Piece.β, Complex.add_im, Complex.mul_im]
    have he1 : (1 : ℝ) ≤ P.e k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
    have hφi := P.im_ge k (ee u) (expTwoPiI_mem_ball₂ huH)
    have hge : Y0 ≤ (P.β u k).im := by
      rw [hbe]
      nlinarith [le_max_left Y0 1, P.y0_pos, mul_le_mul_of_nonneg_right he1 (by linarith : (0:ℝ) ≤ u.im)]
    have h1 := (hY (P.β u k) hge).1
    have h2 : ee (P.β u k) = ee u ^ P.e k * ee (P.φ k (ee u)) := qParamOne_nat_mul_add _ _ _
    rw [h2] at h1
    exact eq_inv_of_mul_eq_one_left h1

theorem vanishes_or_eventually_ne_zero (hJ1 : J1) {n : ℕ} (P : Piece n) (F : MvPolynomial (Fin n) ℂ) :
    (∀ u ∈ UpperHalfPlaneSet₅, MvPolynomial.eval (modularJTuple₂ (P.β u)) F = 0) ∨
      ∃ Y : ℝ, ∀ u : ℂ, Y ≤ u.im → MvPolynomial.eval (modularJTuple₂ (P.β u)) F ≠ 0 := by
  choose m hm Ym hYm using coord_mero hJ1 P
  obtain ⟨Y1, hY1⟩ := finite_upper Finset.univ Ym
  have key : ∀ u : ℂ, Y1 ≤ u.im →
      MvPolynomial.eval (modularJTuple₂ (P.β u)) F = MvPolynomial.eval (fun k => m k (ee u)) F := by
    intro u hu
    rw [show modularJTuple₂ (P.β u) = fun k => m k (ee u) from
      funext fun k => hYm k u ((hY1 k (Finset.mem_univ _)).trans hu)]
  rcases (mero_eval m hm F).eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    obtain ⟨Y2, _, hee⟩ := exists_norm_expTwoPiI_lt hε
    set Y := max (max Y1 Y2) 1 with hYdef
    have hz : ∀ u : ℂ, Y < u.im → MvPolynomial.eval (modularJTuple₂ (P.β u)) F = 0 := fun u hu => by
      have h1 : Y1 ≤ u.im := by linarith [le_max_left Y1 Y2, le_max_left (max Y1 Y2) 1]
      have h2 : Y2 ≤ u.im := by linarith [le_max_right Y1 Y2, le_max_left (max Y1 Y2) 1]
      rw [key u h1]
      exact hball (by rw [dist_zero_right]; exact hee u h2)
        (Set.mem_compl_singleton_iff.mpr (expTwoPiI_ne_zero₂ u))
    have hA : AnalyticOnNhd ℂ (fun u => MvPolynomial.eval (modularJTuple₂ (P.β u)) F) UpperHalfPlaneSet₅ :=
      (diff_eval (fun k u => modularJComplex₂ (P.β u k)) (fun k => coord_diff hJ1 P k) F).analyticOnNhd
        ZilberPinkModularCurves.A.TaylorAndDominanceEstimates.hc_open
    have hY1' : (1 : ℝ) ≤ Y := le_max_right _ _
    have hu0 : (Complex.I * ((Y + 1 : ℝ) : ℂ)).im = Y + 1 := by simp
    have hev : (fun u => MvPolynomial.eval (modularJTuple₂ (P.β u)) F) =ᶠ[𝓝 (Complex.I * ((Y + 1 : ℝ) : ℂ))] 0 := by
      have hO : {u : ℂ | Y < u.im} ∈ 𝓝 (Complex.I * ((Y + 1 : ℝ) : ℂ)) :=
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by
          show Y < (Complex.I * ((Y + 1 : ℝ) : ℂ)).im
          rw [hu0]
          linarith)
      filter_upwards [hO] with u hu using hz u hu
    intro u hu
    exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero ZilberPinkModularCurves.A.TaylorAndDominanceEstimates.hc_preconnected
      (show 0 < (Complex.I * ((Y + 1 : ℝ) : ℂ)).im by rw [hu0]; linarith) hev hu
  · right
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    obtain ⟨Y2, _, hee⟩ := exists_norm_expTwoPiI_lt hε
    refine ⟨max Y1 Y2, fun u hu => ?_⟩
    rw [key u (le_trans (le_max_left _ _) hu)]
    exact hball (by rw [dist_zero_right]; exact hee u (le_trans (le_max_right _ _) hu))
      (Set.mem_compl_singleton_iff.mpr (expTwoPiI_ne_zero₂ u))

theorem over_threshold (hJ1 : J1) {n : ℕ} (B : Finset (Piece n))
    (G : Finset (MvPolynomial (Fin n) ℂ)) :
    ∃ Y : ℝ, ∀ P ∈ B, ∀ u : ℂ, Y ≤ u.im → modularJTuple₂ (P.β u) ∈ ZeroSet G →
      ∀ u' ∈ UpperHalfPlaneSet₅, modularJTuple₂ (P.β u') ∈ ZeroSet G := by
  have h : ∀ (P : Piece n) (F : MvPolynomial (Fin n) ℂ), ∃ Y : ℝ,
      (∀ u ∈ UpperHalfPlaneSet₅, MvPolynomial.eval (modularJTuple₂ (P.β u)) F = 0) ∨
        ∀ u : ℂ, Y ≤ u.im → MvPolynomial.eval (modularJTuple₂ (P.β u)) F ≠ 0 := by
    intro P F
    rcases vanishes_or_eventually_ne_zero hJ1 P F with h | ⟨Y, hY⟩
    exacts [⟨0, Or.inl h⟩, ⟨Y, Or.inr hY⟩]
  choose Yt hYt using h
  obtain ⟨Y, hY⟩ := finite_upper (B ×ˢ G) (fun p => Yt p.1 p.2)
  refine ⟨Y, fun P hP u hu hV u' hu' F hF => ?_⟩
  rcases hYt P F with h | h
  · exact h u' hu'
  · exact absurd (hV F hF) (h u ((hY (P, F) (Finset.mem_product.mpr ⟨hP, hF⟩)).trans hu))

theorem over_of {n : ℕ} (V : Curve n) (P : Piece n) (i : Fin n)
    (hconst : ∀ k, k ∉ V.S → P.e k = 0 ∧ ∃ z : ℂ, ∀ u ∈ UpperHalfPlaneSet₅, P.β u k = z)
    (hinf : (modularJComplex₂ '' ((fun u => P.β u i) '' UpperHalfPlaneSet₅)).Infinite)
    (hV : ∀ u ∈ UpperHalfPlaneSet₅, modularJTuple₂ (P.β u) ∈ V.V) : Over P V := by
  refine ⟨hV, hconst, fun k hk ⟨w, hw⟩ => hinf ?_⟩
  refine ((V.fibre k hk (modularJComplex₂ w)).image (fun x => x i)).subset ?_
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨modularJTuple₂ (P.β u), ⟨hV u hu, by simp [modularJTuple₂, hw u hu]⟩, rfl⟩

end ZilberPinkModularCurves.P.LocalBranches
