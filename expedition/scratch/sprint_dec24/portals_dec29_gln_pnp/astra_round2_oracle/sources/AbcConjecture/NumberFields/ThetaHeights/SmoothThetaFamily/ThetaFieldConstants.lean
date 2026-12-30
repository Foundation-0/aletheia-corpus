module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFunctionField

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private theorem twistedThetaValue_eq_eval₂Hom {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ) (P : MvPolynomial (Characteristic g M) L) (z : Fin g → ℂ) :
    twistedThetaValue s τ σ ε P z =
      MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c z => ε c * thetaFunction M τ z (σ c)) P z := by
  have h := MvPolynomial.comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    (fun c z => ε c * thetaFunction M τ z (σ c)) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
  exact (congrArg (fun φ : MvPolynomial (Characteristic g M) L →+* ℂ => φ P) h).symm

private theorem analyticOnNhd_twistedThetaValue (hAn : ThetaAnalytic) {L : Type} [Field L]
    (s : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (σ : Characteristic g M ≃ Characteristic g M) (ε : Characteristic g M → ℂ)
    (P : MvPolynomial (Characteristic g M) L) :
    AnalyticOnNhd ℂ (twistedThetaValue s τ σ ε P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : twistedThetaValue s τ σ ε (C a) = fun _ => s a := by
      funext z; simp [twistedThetaValue]
    rw [h]; exact analyticOnNhd_const
  | add p q hp hq =>
    have h : twistedThetaValue s τ σ ε (p + q) =
        fun z => twistedThetaValue s τ σ ε p z + twistedThetaValue s τ σ ε q z := by
      funext z; simp [twistedThetaValue]
    rw [h]; exact hp.add hq
  | mul_X p c hp =>
    have h : twistedThetaValue s τ σ ε (p * X c) =
        fun z => twistedThetaValue s τ σ ε p z * (ε c * thetaFunction M τ z (σ c)) := by
      funext z; simp [twistedThetaValue]
    rw [h]; exact hp.mul (analyticOnNhd_const.mul (hAn g M τ hτ (σ c)))

private theorem twistedThetaValue_eq_of_map_eq {L : Type} [Field L] {F : Type} [Field F]
    [Algebra L F] {ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {σ : Characteristic g M ≃ Characteristic g M}
    {ε : Characteristic g M → ℂ} (hker : RingHom.ker ρ = twistedThetaRelations L s τ M σ ε)
    {P Q : MvPolynomial (Characteristic g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    twistedThetaValue s τ σ ε P z = twistedThetaValue s τ σ ε Q z := by
  have hmem : P - Q ∈ twistedThetaRelations L s τ M σ ε := by
    rw [← hker, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact h
  have h0 := congrFun (show MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    (fun c z => ε c * thetaFunction M τ z (σ c)) (P - Q) = 0 from hmem) z
  rw [twistedThetaValue_eq_eval₂Hom, twistedThetaValue_eq_eval₂Hom, ← sub_eq_zero]
  simpa only [map_sub, Pi.sub_apply, Pi.zero_apply] using h0

private theorem ae_twistedThetaValue_ne_zero (hAn : ThetaAnalytic) (hNull : AnalyticZeroSetNull)
    {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) {σ : Characteristic g M ≃ Characteristic g M}
    {ε : Characteristic g M → ℂ} (hker : RingHom.ker ρ = twistedThetaRelations L s τ M σ ε)
    {Q : MvPolynomial (Characteristic g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, twistedThetaValue s τ σ ε Q z ≠ 0 := by
  have hz : ∃ z, twistedThetaValue s τ σ ε Q z ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hQ
    have hmem : Q ∈ twistedThetaRelations L s τ M σ ε := by
      show MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c z => ε c * thetaFunction M τ z (σ c)) Q = 0
      funext z
      rw [← twistedThetaValue_eq_eval₂Hom]
      exact hcon z
    rw [← hker, RingHom.mem_ker] at hmem
    exact hmem
  have hnull := hNull g _ (analyticOnNhd_twistedThetaValue hAn s hτ σ ε Q) hz
  exact ae_iff.2 (by simpa only [ne_eq, not_not] using hnull)

private theorem thetaRealize_one_ae (hAn : ThetaAnalytic) (hNull : AnalyticZeroSetNull)
    {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F) (s : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ) (hker : RingHom.ker ρ = twistedThetaRelations L s τ M σ ε) :
    ∀ᵐ z, thetaRealize s τ σ ε ρ (1 : F) z = 1 := by
  have hex : ∃ PQ : MvPolynomial (Characteristic g M) L × MvPolynomial (Characteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ (1 : F) = ρ PQ.1 / ρ PQ.2 := ⟨(1, 1), by simp⟩
  obtain ⟨hQ, hPQ⟩ := hex.choose_spec
  have hPQ' : ρ hex.choose.1 = ρ hex.choose.2 := by
    rw [eq_div_iff hQ, one_mul] at hPQ
    exact hPQ.symm
  filter_upwards [ae_twistedThetaValue_ne_zero hAn hNull hτ hker hQ] with z hz
  rw [thetaRealize, dite_eq_left_of_eq_true (eq_true hex),
    twistedThetaValue_eq_of_map_eq hker hPQ' z, div_self hz]

theorem thetaFieldConstantsAtOf_holds : ThetaFieldConstantsAtOf := by
  intro hAn hNull g M hM hRI hAlg τ hτ L _ _ i y hy hζ hdef F _ _ ρ hcone s τ' σ ε hτ' hε hker k hk
  obtain ⟨c, hc⟩ := hk
  have h1 := thetaRealize_one_ae hAn hNull ρ s hτ' σ ε hker
  obtain ⟨e, he, hne, hsum⟩ := hRI τ hτ L i y hy hdef F ρ hcone s τ' σ ε hτ' hε hker 2 ![k, 1]
    ![1, -c] (by intro h; simpa using congrFun h 0)
    (by filter_upwards [hc, h1] with z hz h1z; simp [Fin.sum_univ_two, hz, h1z])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hsum
  have he0 : e 0 ≠ 0 := by
    intro h0
    have h1' : e 1 = 0 := by simpa [h0] using hsum
    exact hne (funext (Fin.forall_fin_two.2 ⟨h0, h1'⟩))
  have hkq : k = -(e 1) / e 0 := by
    rw [eq_div_iff he0]
    linear_combination hsum
  have halg : IsAlgebraic L k := by
    rw [hkq, div_eq_mul_inv]
    exact isAlgebraic_iff_isIntegral.2 ((isAlgebraic_iff_isIntegral.1 (he 1)).neg.mul
      (isAlgebraic_iff_isIntegral.1 (he 0).inv))
  exact hAlg τ hτ L i y hy hdef hζ F ρ hcone k halg

end AbcNumberFields.ThetaHeights
