module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFunctionField

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial Filter Topology

private theorem analyticOnNhd_eval₂Hom {g : ℕ} {ι : Type} (v : ι → (Fin g → ℂ) → ℂ)
    (hv : ∀ c, AnalyticOnNhd ℂ (v c) Set.univ) (P : MvPolynomial ι ℂ) :
    AnalyticOnNhd ℂ
      (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v P)
      Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂Hom_C]
    exact analyticOnNhd_const
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p c hp =>
    rw [map_mul, MvPolynomial.eval₂Hom_X']
    exact hp.mul (hv c)

private theorem ker_isPrime_of_analytic {g : ℕ} {ι : Type} (v : ι → (Fin g → ℂ) → ℂ)
    (hv : ∀ c, AnalyticOnNhd ℂ (v c) Set.univ) :
    (RingHom.ker (MvPolynomial.eval₂Hom
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v)).IsPrime := by
  set φ := MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v
  refine (Ideal.isPrime_iff).2 ⟨RingHom.ker_ne_top φ, ?_⟩
  intro P Q hPQ
  rw [RingHom.mem_ker, map_mul] at hPQ
  by_contra hne
  rw [not_or, RingHom.mem_ker, RingHom.mem_ker] at hne
  obtain ⟨hP, hQ⟩ := hne
  obtain ⟨z₁, hz₁⟩ : ∃ z, φ P z ≠ 0 := Function.ne_iff.1 hP
  have hAP := analyticOnNhd_eval₂Hom v hv P
  have hAQ := analyticOnNhd_eval₂Hom v hv Q
  have hnear : ∀ᶠ z in 𝓝 z₁, φ P z ≠ 0 :=
    (hAP z₁ (Set.mem_univ _)).continuousAt.eventually_ne hz₁
  have hQnear : φ Q =ᶠ[𝓝 z₁] 0 := by
    filter_upwards [hnear] with z hz
    have h0 : φ P z * φ Q z = 0 := congrFun hPQ z
    exact (mul_eq_zero.1 h0).resolve_left hz
  have hall := hAQ.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z₁) hQnear
  exact hQ (funext fun z => hall (Set.mem_univ z))

theorem twistedRelationsPrimeOf_holds : TwistedRelationsPrimeOf := by
  intro hθ g M τ σ ε hτ
  refine ker_isPrime_of_analytic _ fun c => ?_
  exact (analyticOnNhd_const.mul (hθ g M τ hτ (σ c)))

end AbcNumberFields.ThetaHeights
