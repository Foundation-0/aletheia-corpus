import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part03

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

private lemma continuousOn_evP {d : Type} (R : Polynomial (MvPolynomial d ℂ))
    {D : Set (d → ℂ)} {δ : (d → ℂ) → ℂ} (hδ : ContinuousOn δ D) :
    ContinuousOn (fun w => evP R w (δ w)) D := by
  have hsum : (fun w => evP R w (δ w)) = fun w => ∑ i ∈ Finset.range (R.natDegree + 1),
      MvPolynomial.eval w (R.coeff i) * δ w ^ i := by
    funext w
    simp only [evP, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [hsum]
  exact continuousOn_finsetSum _ fun i _ =>
    (MvPolynomial.continuous_eval _).continuousOn.mul (hδ.pow i)

private lemma eqOn_zero_of_germ {d : Type} [Fintype d] (D : Set (d → ℂ)) (δ : (d → ℂ) → ℂ)
    (a : ℂ → d → ℂ) (u0 : ℂ) (hD : IsOpen D) (hc : IsPreconnected D)
    (han : AnalyticOnNhd ℂ δ D) (hN : Nash D δ) (hind : GermAlgebraicallyIndependent u0 a)
    (hzero : ∀ᶠ u in 𝓝 u0, a u ∈ D ∧ δ (a u) = 0) : ∀ w ∈ D, δ w = 0 := by
  obtain ⟨P, hP0, hP⟩ := hN
  obtain ⟨R, hPR, hR⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP0 0
  rw [map_zero, sub_zero, Polynomial.X_dvd_iff] at hR
  generalize P.rootMultiplicity 0 = e at hPR
  have hsplit : ∀ w ∈ D, δ w ^ e * evP R w (δ w) = 0 := by
    intro w hw
    have hw' := hP w hw
    rw [hPR] at hw'
    simpa [evP, Polynomial.map_mul, Polynomial.map_pow] using hw'
  by_contra hne
  have hg : ∀ z ∈ D, evP R z (δ z) = 0 := by
    intro z hzD
    have hfreq : ∃ᶠ w in 𝓝 z, δ w ≠ 0 := by
      intro hev
      apply hne
      intro w hw
      have hevz : δ =ᶠ[𝓝 z] 0 := hev.mono fun x hx => by simpa using hx
      simpa using han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hzD hevz hw
    by_contra hgz
    have hcont : ContinuousAt (fun w => evP R w (δ w)) z :=
      (continuousOn_evP R han.continuousOn).continuousAt (hD.mem_nhds hzD)
    obtain ⟨w, ⟨hδw, hgw⟩, hwD⟩ :=
      ((hfreq.and_eventually (hcont.eventually_ne hgz)).and_eventually (hD.mem_nhds hzD)).exists
    exact hgw ((mul_eq_zero.mp (hsplit w hwD)).resolve_left (pow_ne_zero _ hδw))
  apply hR
  apply hind
  filter_upwards [hzero] with u hu
  have hgu := hg (a u) hu.1
  rwa [hu.2, evP, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hgu

private lemma analyticAt_eval_comp {d : Type} [Fintype d] {a : ℂ → d → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ a z) (P : MvPolynomial d ℂ) :
    AnalyticAt ℂ (fun w => MvPolynomial.eval (a w) P) z := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (((ContinuousLinearMap.proj i : (d → ℂ) →L[ℂ] ℂ).analyticAt _).comp ha)

theorem N1_holds : N1 := by
  intro d _
  refine ⟨fun D δ a u0 hD hc han hN hind hzero => eqOn_zero_of_germ D δ a u0 hD hc han hN hind hzero,
    ?_⟩
  intro Δ a hΔ ha hI u hu P hP
  apply hI
  intro w hw
  have hA : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (a v) P) Δ :=
    fun v hv => analyticAt_eval_comp (ha v hv) P
  simpa using hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΔ hu hP hw

end SiegelZilberPink.AxSchanuelOnArc
