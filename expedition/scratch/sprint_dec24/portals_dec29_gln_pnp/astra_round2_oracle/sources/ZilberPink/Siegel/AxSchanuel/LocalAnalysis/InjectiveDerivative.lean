import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part01
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Filter Topology

theorem exists_analytic_localInverse_of_fderiv_equiv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : E → F) (a : E) (e : E ≃L[ℂ] F) (hf : AnalyticAt ℂ f a)
    (hd : fderiv ℂ f a = (e : E →L[ℂ] F)) :
    ∃ ψ : F → E, AnalyticAt ℂ ψ (f a) ∧ (∀ᶠ y in 𝓝 a, ψ (f y) = y) ∧
      ∀ᶠ z in 𝓝 (f a), f (ψ z) = z := by
  have hs : HasStrictFDerivAt f (e : E →L[ℂ] F) a := hd ▸ hf.hasStrictFDerivAt
  obtain ⟨p, hp⟩ := hf
  refine ⟨hs.localInverse f e a, ?_, hs.eventually_left_inverse, hs.eventually_right_inverse⟩
  have h1 : p 1 = (continuousMultilinearCurryFin1 ℂ E F).symm e := by
    rw [← hd, hp.fderiv_eq]; simp
  exact ⟨_, (hs.toOpenPartialHomeomorph f).hasFPowerSeriesAt_symm
    hs.mem_toOpenPartialHomeomorph_source hp h1⟩

theorem exists_analytic_localInverse_of_fderiv_injective {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (f : E → E) (a : E) (hf : AnalyticAt ℂ f a) (hi : Function.Injective (fderiv ℂ f a)) :
    ∃ ψ : E → E, AnalyticAt ℂ ψ (f a) ∧ (∀ᶠ y in 𝓝 a, ψ (f y) = y) ∧
      ∀ᶠ z in 𝓝 (f a), f (ψ z) = z := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  let e : E ≃L[ℂ] E :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℂ f a : E →ₗ[ℂ] E) hi).toContinuousLinearEquiv
  exact exists_analytic_localInverse_of_fderiv_equiv f a e hf (by ext x; rfl)

theorem analytic_inverse_function_theorem : C0i := by
  intro κ _ φ v hφ hi
  exact exists_analytic_localInverse_of_fderiv_injective φ v hφ hi

theorem C0_mv {d : Type} [Fintype d] (c : MvPolynomial d ℂ) (w : d → ℂ) :
    AnalyticAt ℂ (fun w : d → ℂ => MvPolynomial.eval w c) w := by
  induction c using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    have hi : AnalyticAt ℂ (fun w : d → ℂ => w i) w :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : d => ℂ) i).analyticAt w
    simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul hi

theorem C0_ev {d : Type} [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) (q : (d → ℂ) × ℂ) :
    AnalyticAt ℂ (fun q : (d → ℂ) × ℂ => evP P q.1 q.2) q := by
  have h : (fun q : (d → ℂ) × ℂ => evP P q.1 q.2) = fun q =>
      ∑ i ∈ Finset.range (P.natDegree + 1), MvPolynomial.eval q.1 (P.coeff i) * q.2 ^ i := by
    funext q
    simp only [evP, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [h]
  have := Finset.analyticAt_sum (𝕜 := ℂ) (c := q) (Finset.range (P.natDegree + 1))
    (f := fun i (q : (d → ℂ) × ℂ) => MvPolynomial.eval q.1 (P.coeff i) * q.2 ^ i)
    (fun i _ => ((C0_mv (P.coeff i) q.1).comp analyticAt_fst).mul (analyticAt_snd.pow i))
  convert this using 1
  funext q
  simp [Finset.sum_apply]

theorem C0_holds : C0 := by
  intro d _ P w0 y0 h0 h1
  have hFan := C0_ev P
  have hΦan : AnalyticAt ℂ (fun q : (d → ℂ) × ℂ => (q.1, evP P q.1 q.2)) (w0, y0) :=
    analyticAt_fst.prod (hFan _)
  have hL := (hFan (w0, y0)).differentiableAt.hasFDerivAt
  have hΦd := (hasFDerivAt_fst (𝕜 := ℂ) (p := (w0, y0))).prodMk hL
  have hcomp : (fderiv ℂ (fun q : (d → ℂ) × ℂ => evP P q.1 q.2) (w0, y0)).comp
      (ContinuousLinearMap.inr ℂ (d → ℂ) ℂ) =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (evP (Polynomial.derivative P) w0 y0) := by
    have A := hL.comp y0 (hasFDerivAt_prodMk_right w0 y0)
    have B := ((Polynomial.map (MvPolynomial.eval w0) P).hasDerivAt y0).hasFDerivAt
    refine A.unique ?_
    have e1 : ((fun q : (d → ℂ) × ℂ => evP P q.1 q.2) ∘ fun y : ℂ => (w0, y)) =
        fun y => (Polynomial.map (MvPolynomial.eval w0) P).eval y := by
      funext y; rfl
    have e2 : evP (Polynomial.derivative P) w0 y0 =
        (Polynomial.map (MvPolynomial.eval w0) P).derivative.eval y0 := by
      simp only [evP, Polynomial.derivative_map]
    rw [e1, e2]
    exact B
  have hinj : Function.Injective
      (fderiv ℂ (fun q : (d → ℂ) × ℂ => (q.1, evP P q.1 q.2)) (w0, y0)) := by
    rw [hΦd.fderiv, injective_iff_map_eq_zero]
    intro v hv
    have hv1 : v.1 = 0 := congrArg Prod.fst hv
    have hv2 : (fderiv ℂ (fun q : (d → ℂ) × ℂ => evP P q.1 q.2) (w0, y0)) v = 0 :=
      congrArg Prod.snd hv
    have hv' : v = (0, v.2) := Prod.ext hv1 rfl
    have h3 := congrArg (fun L : ℂ →L[ℂ] ℂ => L v.2) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul] at h3
    rw [← hv', hv2] at h3
    have h4 : v.2 = 0 := by
      rcases mul_eq_zero.1 h3.symm with h | h
      · exact h
      · exact absurd h h1
    exact Prod.ext hv1 h4
  obtain ⟨ψ, hψan, hleft, hright⟩ := exists_analytic_localInverse_of_fderiv_injective _ (w0, y0) hΦan hinj
  have hΦ0 : ((w0, (0 : ℂ)) : (d → ℂ) × ℂ) =
      (fun q : (d → ℂ) × ℂ => (q.1, evP P q.1 q.2)) (w0, y0) := by
    simp [h0]
  have hψan' : AnalyticAt ℂ ψ (w0, 0) := by rw [hΦ0]; exact hψan
  have hright' : ∀ᶠ z in 𝓝 ((w0, 0) : (d → ℂ) × ℂ), ((ψ z).1, evP P (ψ z).1 (ψ z).2) = z := by
    rw [hΦ0]; exact hright
  have hemb : AnalyticAt ℂ (fun w : d → ℂ => ((w, (0 : ℂ)) : (d → ℂ) × ℂ)) w0 :=
    analyticAt_id.prod analyticAt_const
  refine ⟨fun w => (ψ (w, 0)).2, analyticAt_snd.comp (hψan'.comp_of_eq hemb rfl), ?_, ?_, ?_⟩
  · have h00 : ψ (w0, 0) = (w0, y0) := by
      rw [hΦ0]; exact hleft.self_of_nhds
    show (ψ (w0, 0)).2 = y0
    rw [h00]
  · have ht : Tendsto (fun w : d → ℂ => ((w, (0 : ℂ)) : (d → ℂ) × ℂ)) (𝓝 w0) (𝓝 (w0, 0)) :=
      hemb.continuousAt.tendsto
    filter_upwards [ht.eventually hright'] with w hw
    have hw1 : (ψ (w, 0)).1 = w := congrArg Prod.fst hw
    have hw2 : evP P (ψ (w, 0)).1 (ψ (w, 0)).2 = 0 := congrArg Prod.snd hw
    rw [hw1] at hw2
    exact hw2
  · filter_upwards [hleft] with q hq hPq
    have hq' : ψ (q.1, 0) = q := by rw [← hPq]; exact hq
    exact (congrArg Prod.snd hq').symm

end SiegelZilberPink.AxSchanuelOnArc
