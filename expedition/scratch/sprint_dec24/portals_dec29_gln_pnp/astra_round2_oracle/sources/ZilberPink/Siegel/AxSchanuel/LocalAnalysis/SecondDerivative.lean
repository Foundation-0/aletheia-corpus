import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part01
set_option autoImplicit false
namespace SiegelZilberPink.AxSchanuelOnArc

open Complex Filter Topology Metric

noncomputable section

theorem fderiv_fderiv_eq_deriv_deriv_line (f : ℂ → ℝ) (u v : ℂ) (hf : AnalyticAt ℝ f u) :
    fderiv ℝ (fun z => fderiv ℝ f z v) u v = deriv (deriv (fun t : ℝ => f (u + (t : ℂ) * v))) 0 := by
  have hL : ∀ s : ℝ, HasDerivAt (fun t : ℝ => u + (t : ℂ) * v) v s := by
    intro s
    have := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const v).const_add u
    simpa using this
  have hc : Tendsto (fun t : ℝ => u + (t : ℂ) * v) (𝓝 0) (𝓝 u) := by
    have := (hL 0).continuousAt.tendsto
    simpa using this
  have ev : deriv (fun t : ℝ => f (u + (t : ℂ) * v)) =ᶠ[𝓝 0]
      fun s : ℝ => fderiv ℝ f (u + (s : ℂ) * v) v := by
    filter_upwards [hc.eventually hf.eventually_analyticAt] with s hs
    exact (hs.differentiableAt.hasFDerivAt.comp_hasDerivAt s (hL s)).deriv
  rw [ev.deriv_eq]
  have hd : DifferentiableAt ℝ (fun z => fderiv ℝ f z v) u :=
    (hf.fderiv.differentiableAt).clm_apply (differentiableAt_const v)
  have h2 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hL 0) (by simp)
  exact h2.deriv.symm

theorem deriv_deriv_nonpos_of_isLocalMax (g : ℝ → ℝ) (hc : ContinuousAt g 0) (hg : IsLocalMax g 0) :
    deriv (deriv g) 0 ≤ 0 := by
  by_contra h
  push_neg at h
  have hmin := isLocalMin_of_deriv_deriv_pos h hg.deriv_eq_zero hc
  have hconst : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hmin, hg] with y h1 h2
    exact le_antisymm h2 h1
  have hd : deriv g =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [hconst.eventually_nhds] with y hy
    have hy' : g =ᶠ[𝓝 y] fun _ => g 0 := hy
    rw [hy'.deriv_eq]
    simp
  rw [hd.deriv_eq] at h
  simp at h

theorem deriv_deriv_comp_add_sq_add_sq (φ φ1 φ2 : ℝ → ℝ) (p q : ℝ) (h0 : 0 < p ^ 2 + q ^ 2)
    (hφ : ∀ x > 0, HasDerivAt φ (φ1 x) x) (hφ1 : HasDerivAt φ1 (φ2 (p ^ 2 + q ^ 2)) (p ^ 2 + q ^ 2)) :
    deriv (deriv (fun t : ℝ => φ ((p + t) ^ 2 + q ^ 2))) 0 =
      φ2 (p ^ 2 + q ^ 2) * (2 * p) ^ 2 + φ1 (p ^ 2 + q ^ 2) * 2 := by
  have hN : ∀ s : ℝ, HasDerivAt (fun t : ℝ => (p + t) ^ 2 + q ^ 2) (2 * (p + s)) s := by
    intro s
    have := (((hasDerivAt_id s).const_add p).pow 2).add_const (q ^ 2)
    exact this.congr_deriv (by simp)
  have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < (p + s) ^ 2 + q ^ 2 := by
    have hcont : ContinuousAt (fun s : ℝ => (p + s) ^ 2 + q ^ 2) 0 := (hN 0).continuousAt
    have := hcont.eventually (lt_mem_nhds (a := 0) (by simpa using h0))
    exact this
  have ev : deriv (fun t : ℝ => φ ((p + t) ^ 2 + q ^ 2)) =ᶠ[𝓝 0]
      fun s => φ1 ((p + s) ^ 2 + q ^ 2) * (2 * (p + s)) := by
    filter_upwards [hpos] with s hs
    exact ((hφ _ hs).comp s (hN s)).deriv
  rw [ev.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ => φ1 ((p + s) ^ 2 + q ^ 2)) (φ2 (p ^ 2 + q ^ 2) * (2 * p)) 0 := by
    have := hφ1.comp_of_eq (0 : ℝ) (hN 0) (by simp)
    exact this.congr_deriv (by simp)
  have h2 : HasDerivAt (fun s : ℝ => 2 * (p + s)) 2 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add p).const_mul 2
    simpa using this
  have h3 : HasDerivAt (fun s : ℝ => φ1 ((p + s) ^ 2 + q ^ 2) * (2 * (p + s)))
      (φ2 (p ^ 2 + q ^ 2) * (2 * p) * (2 * (p + 0)) + φ1 ((p + 0) ^ 2 + q ^ 2) * 2) 0 := h1.mul h2
  rw [h3.deriv]
  simp
  ring

theorem lap_radial (φ φ1 φ2 : ℝ → ℝ) (a u : ℂ) (hu : u ≠ a)
    (hφ : ∀ x > 0, HasDerivAt φ (φ1 x) x) (hφ1 : ∀ x > 0, HasDerivAt φ1 (φ2 x) x)
    (han : AnalyticAt ℝ (fun z => φ (‖z - a‖ ^ 2)) u) :
    lap (fun z => φ (‖z - a‖ ^ 2)) u =
      4 * ‖u - a‖ ^ 2 * φ2 (‖u - a‖ ^ 2) + 4 * φ1 (‖u - a‖ ^ 2) := by
  have hN : ‖u - a‖ ^ 2 = (u - a).re ^ 2 + (u - a).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h0 : 0 < ‖u - a‖ ^ 2 := by
    have : 0 < ‖u - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
    positivity
  unfold lap
  rw [fderiv_fderiv_eq_deriv_deriv_line _ _ 1 han, fderiv_fderiv_eq_deriv_deriv_line _ _ I han]
  have e1 : (fun t : ℝ => φ (‖u + (t : ℂ) * 1 - a‖ ^ 2)) =
      fun t : ℝ => φ (((u - a).re + t) ^ 2 + (u - a).im ^ 2) := by
    funext t
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have e2 : (fun t : ℝ => φ (‖u + (t : ℂ) * I - a‖ ^ 2)) =
      fun t : ℝ => φ (((u - a).im + t) ^ 2 + (u - a).re ^ 2) := by
    funext t
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [e1, e2, deriv_deriv_comp_add_sq_add_sq φ φ1 φ2 _ _ (by rw [← hN]; exact h0) hφ (by rw [← hN]; exact hφ1 _ h0),
    deriv_deriv_comp_add_sq_add_sq φ φ1 φ2 _ _ (by rw [add_comm, ← hN]; exact h0) hφ
      (by rw [add_comm, ← hN]; exact hφ1 _ h0)]
  rw [add_comm ((u - a).im ^ 2), hN]
  ring

theorem analyticAt_norm_sub_sq (a u : ℂ) : AnalyticAt ℝ (fun z : ℂ => ‖z - a‖ ^ 2) u := by
  have e : (fun z : ℂ => ‖z - a‖ ^ 2) =
      fun z => (Complex.reCLM (z - a)) ^ 2 + (Complex.imCLM (z - a)) ^ 2 := by
    funext z
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [e]
  have hs : AnalyticAt ℝ (fun z : ℂ => z - a) u := analyticAt_id.sub analyticAt_const
  exact ((Complex.reCLM.analyticAt _).comp hs |>.pow 2).add ((Complex.imCLM.analyticAt _).comp hs |>.pow 2)

theorem K2a_holds : K2a := by
  refine ⟨?_, ?_, ?_⟩
  · intro f u hf hmax
    have key : ∀ v : ℂ, fderiv ℝ (fun z => fderiv ℝ f z v) u v ≤ 0 := by
      intro v
      rw [fderiv_fderiv_eq_deriv_deriv_line f u v hf]
      have hL : Continuous (fun t : ℝ => u + (t : ℂ) * v) := by fun_prop
      apply deriv_deriv_nonpos_of_isLocalMax
      · exact hf.continuousAt.comp_of_eq hL.continuousAt (by simp)
      · have hm : IsLocalMax f (u + ((0 : ℝ) : ℂ) * v) := by simpa using hmax
        exact IsLocalMax.comp_continuous (g := fun t : ℝ => u + (t : ℂ) * v) (b := 0) hm hL.continuousAt
    unfold lap
    linarith [key 1, key I]
  · intro f f' c u hf hf'
    have key : ∀ v : ℂ, fderiv ℝ (fun z => fderiv ℝ (fun z => f z + c * f' z) z v) u v =
        fderiv ℝ (fun z => fderiv ℝ f z v) u v + c * fderiv ℝ (fun z => fderiv ℝ f' z v) u v := by
      intro v
      have ev : (fun z => fderiv ℝ (fun z => f z + c * f' z) z v) =ᶠ[𝓝 u]
          fun z => fderiv ℝ f z v + c * fderiv ℝ f' z v := by
        filter_upwards [hf.eventually_analyticAt, hf'.eventually_analyticAt] with z h1 h2
        have hh : HasFDerivAt (fun y => f y + c * f' y) (fderiv ℝ f z + c • fderiv ℝ f' z) z :=
          h1.differentiableAt.hasFDerivAt.add (h2.differentiableAt.hasFDerivAt.const_mul c)
        rw [hh.fderiv]
        simp
      rw [ev.fderiv_eq]
      have hd : DifferentiableAt ℝ (fun z => fderiv ℝ f z v) u :=
        (hf.fderiv.differentiableAt).clm_apply (differentiableAt_const v)
      have hd' : DifferentiableAt ℝ (fun z => fderiv ℝ f' z v) u :=
        (hf'.fderiv.differentiableAt).clm_apply (differentiableAt_const v)
      have hh : HasFDerivAt (fun z => fderiv ℝ f z v + c * fderiv ℝ f' z v)
          (fderiv ℝ (fun z => fderiv ℝ f z v) u + c • fderiv ℝ (fun z => fderiv ℝ f' z v) u) u :=
        hd.hasFDerivAt.add (hd'.hasFDerivAt.const_mul c)
      rw [hh.fderiv]
      simp
    unfold lap
    rw [key 1, key I]
    ring
  · intro a u hu
    have hpos : 0 < ‖u - a‖ ^ 2 := by
      have : 0 < ‖u - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
      positivity
    have hlog : (fun t : ℂ => Real.log ‖t - a‖) = fun t => (fun x : ℝ => Real.log x / 2) (‖t - a‖ ^ 2) := by
      funext t
      simp only
      rw [Real.log_pow]
      push_cast
      ring
    have hanL : AnalyticAt ℝ (fun t : ℂ => Real.log ‖t - a‖) u := by
      rw [hlog]
      have h1 : AnalyticAt ℝ (fun t : ℂ => Real.log (‖t - a‖ ^ 2)) u := by
        exact (analyticAt_log hpos).comp_of_eq (analyticAt_norm_sub_sq a u) rfl
      show AnalyticAt ℝ (fun t : ℂ => Real.log (‖t - a‖ ^ 2) / 2) u
      exact h1.div_const
    have hanI : AnalyticAt ℝ (fun t : ℂ => (‖t - a‖ ^ 2)⁻¹) u :=
      (analyticAt_norm_sub_sq a u).inv hpos.ne'
    refine ⟨hanL, ?_, hanI, ?_⟩
    · rw [hlog] at hanL ⊢
      rw [lap_radial (fun x : ℝ => Real.log x / 2) (fun x => x⁻¹ / 2) (fun x => -(x ^ 2)⁻¹ / 2) a u hu
        (fun x hx => (Real.hasDerivAt_log hx.ne').div_const 2)
        (fun x hx => by simpa using (hasDerivAt_inv hx.ne').div_const 2) hanL]
      field_simp
      ring
    · have := lap_radial (fun x : ℝ => x⁻¹) (fun x => -(x ^ 2)⁻¹) (fun x => 2 * (x ^ 3)⁻¹) a u hu
        (fun x hx => hasDerivAt_inv hx.ne')
        (fun x hx => by
          have h := ((hasDerivAt_pow 2 x).inv (by positivity)).neg
          refine h.congr_deriv ?_
          have hx0 : x ≠ 0 := hx.ne'
          field_simp
          ring) hanI
      rw [this]
      beta_reduce
      have hN0 : ‖u - a‖ ^ 2 ≠ 0 := hpos.ne'
      have key : 4 * ‖u - a‖ ^ 2 * (2 * ((‖u - a‖ ^ 2) ^ 3)⁻¹) + 4 * -((‖u - a‖ ^ 2) ^ 2)⁻¹ =
          4 * ((‖u - a‖ ^ 2) ^ 2)⁻¹ := by
        field_simp
        ring
      rw [key]
      positivity

theorem isOpen_upperHalfPlaneSet_complex : IsOpen UpperHalfPlaneSet₃ := isOpen_lt continuous_const Complex.continuous_im

theorem cayley_im_pos (z : ℂ) (hz : ‖z‖ < 1) : 0 < (I * (1 + z) / (1 - z)).im := by
  have hz2 : z.re * z.re + z.im * z.im < 1 := by
    have h : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    rwa [Complex.sq_norm, Complex.normSq_apply] at h
  have hre : z.re < 1 := by nlinarith [mul_self_nonneg z.im, mul_self_nonneg (z.re - 1)]
  have hN : 0 < Complex.normSq (1 - z) := by
    rw [Complex.normSq_apply]
    simp
    nlinarith [mul_self_nonneg z.im]
  rw [Complex.div_im]
  simp
  apply div_lt_div_of_pos_right _ hN
  nlinarith

theorem norm_sub_div_sub_conj_lt_one (f0 w : ℂ) (hb : 0 < f0.im) (hw : 0 < w.im) :
    w - (starRingEnd ℂ) f0 ≠ 0 ∧ ‖(w - f0) / (w - (starRingEnd ℂ) f0)‖ < 1 := by
  have hne : w - (starRingEnd ℂ) f0 ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  refine ⟨hne, ?_⟩
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hne)]
  have hsq : ‖w - f0‖ ^ 2 < ‖w - (starRingEnd ℂ) f0‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

theorem schwarzPick_upperHalfPlane_bounds : K3a := by
  intro f hf hmap u hu
  have hI : I ∈ UpperHalfPlaneSet₃ := by simp [UpperHalfPlaneSet₃]
  have hb : 0 < (f I).im := hmap hI
  have hu' : 0 < u.im := hu
  have hy : 0 < (f u).im := hmap hu
  set f0 := f I with hf0
  set P : ℂ → ℂ := fun z => I * (1 + z) / (1 - z) with hP
  set Φ : ℂ → ℂ := fun w => (w - f0) / (w - (starRingEnd ℂ) f0) with hΦ
  have hPH : ∀ z ∈ ball (0 : ℂ) 1, P z ∈ UpperHalfPlaneSet₃ := by
    intro z hz
    have : ‖z‖ < 1 := by simpa using hz
    exact cayley_im_pos z this
  have h1z : ∀ z ∈ ball (0 : ℂ) 1, 1 - z ≠ 0 := by
    intro z hz h
    have : z = 1 := by linear_combination -h
    simp [this] at hz
  have hFd : DifferentiableOn ℂ (fun z => Φ (f (P z))) (ball 0 1) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    have hPd : DifferentiableAt ℂ P z := by
      simp only [hP]
      exact ((differentiableAt_const _).mul ((differentiableAt_const _).add differentiableAt_id)).div
        ((differentiableAt_const _).sub differentiableAt_id) (h1z z hz)
    have hfd : DifferentiableAt ℂ f (P z) :=
      (hf (P z) (hPH z hz)).differentiableAt (isOpen_upperHalfPlaneSet_complex.mem_nhds (hPH z hz))
    have hΦd : DifferentiableAt ℂ Φ (f (P z)) := by
      simp only [hΦ]
      exact (differentiableAt_id.sub (differentiableAt_const _)).div
        (differentiableAt_id.sub (differentiableAt_const _))
        (norm_sub_div_sub_conj_lt_one f0 _ hb (hmap (hPH z hz))).1
    exact hΦd.comp z (hfd.comp z hPd)
  have hmaps : Set.MapsTo (fun z => Φ (f (P z))) (ball 0 1) (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    exact (norm_sub_div_sub_conj_lt_one f0 _ hb (hmap (hPH z hz))).2.le
  have hF0 : (fun z => Φ (f (P z))) 0 = 0 := by
    simp [hP, hΦ, hf0]
  have huI : u + I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  set z0 := (u - I) / (u + I) with hz0
  have hz0n : ‖z0‖ < 1 := by
    rw [hz0, norm_div, div_lt_one (norm_pos_iff.mpr huI)]
    have hsq : ‖u - I‖ ^ 2 < ‖u + I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  have hPz0 : P z0 = u := by
    simp only [hP, hz0]
    have h2I : (2 : ℂ) * I ≠ 0 := by simp
    rw [div_eq_iff]
    · field_simp
      ring
    · rw [sub_div' huI]
      · simp only [ne_eq, div_eq_zero_iff, huI, or_false]
        ring_nf
        simpa using h2I
  have key := Complex.norm_le_norm_of_mapsTo_ball hFd hmaps hF0 hz0n
  simp only [hPz0, hΦ] at key
  rw [hz0] at key
  have hD : f u - (starRingEnd ℂ) f0 ≠ 0 := (norm_sub_div_sub_conj_lt_one f0 _ hb hy).1
  rw [norm_div, norm_div, div_le_div_iff₀ (norm_pos_iff.mpr hD) (norm_pos_iff.mpr huI)] at key
  have sq := mul_self_le_mul_self (by positivity) key
  have n1 : ‖f u - f0‖ ^ 2 = ((f u).re - f0.re) ^ 2 + ((f u).im - f0.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have n2 : ‖f u - (starRingEnd ℂ) f0‖ ^ 2 = ((f u).re - f0.re) ^ 2 + ((f u).im + f0.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have n3 : ‖u - I‖ ^ 2 = u.re ^ 2 + (u.im - 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have n4 : ‖u + I‖ ^ 2 = u.re ^ 2 + (u.im + 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have sq2 : ‖f u - f0‖ ^ 2 * ‖u + I‖ ^ 2 ≤ ‖u - I‖ ^ 2 * ‖f u - (starRingEnd ℂ) f0‖ ^ 2 := by
    nlinarith [sq]
  rw [n1, n2, n3, n4] at sq2
  set x := (f u).re
  set y := (f u).im
  set a := f0.re
  set b := f0.im
  set s := u.re
  set t := u.im
  have hK : 0 < s ^ 2 + (t + 1) ^ 2 := by positivity
  have main : t * ((x - a) ^ 2 + (y + b) ^ 2) ≤ (s ^ 2 + (t + 1) ^ 2) * b * y := by
    nlinarith [sq2]
  have hkap : kap u = (s ^ 2 + (t + 1) ^ 2) / t := by
    unfold kap
    rw [n4]
  rw [hkap]
  constructor
  · rw [div_div_eq_mul_div, div_le_iff₀ hK]
    have h1 : t * b ^ 2 ≤ (s ^ 2 + (t + 1) ^ 2) * b * y := by
      nlinarith [main, mul_nonneg hu'.le (sq_nonneg (x - a)), mul_nonneg hu'.le (mul_nonneg hy.le hb.le),
        mul_nonneg hu'.le (sq_nonneg y)]
    have h2 : b * (b * t) ≤ b * (y * (s ^ 2 + (t + 1) ^ 2)) := by nlinarith [h1]
    exact le_of_mul_le_mul_left h2 hb
  · set D := ‖f u - (starRingEnd ℂ) f0‖ with hDdef
    have hD0 : 0 < D := norm_pos_iff.mpr hD
    have hDy : y + b ≤ D := by
      nlinarith [n2, sq_nonneg (x - a)]
    have h3 : t * D ^ 2 ≤ (s ^ 2 + (t + 1) ^ 2) * b * D := by
      rw [n2]
      have : (s ^ 2 + (t + 1) ^ 2) * b * y ≤ (s ^ 2 + (t + 1) ^ 2) * b * D := by
        have hKb : 0 ≤ (s ^ 2 + (t + 1) ^ 2) * b := by positivity
        nlinarith [mul_le_mul_of_nonneg_left (show y ≤ D by linarith) hKb]
      linarith [main]
    rw [div_mul_eq_mul_div, le_div_iff₀ hu']
    have h4 : D * (D * t) ≤ D * ((s ^ 2 + (t + 1) ^ 2) * b) := by nlinarith [h3]
    exact le_of_mul_le_mul_left h4 hD0

end

end SiegelZilberPink.AxSchanuelOnArc
