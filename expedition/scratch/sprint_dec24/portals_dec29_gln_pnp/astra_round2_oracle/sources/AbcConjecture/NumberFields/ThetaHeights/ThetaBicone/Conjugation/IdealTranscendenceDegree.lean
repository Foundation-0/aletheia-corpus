module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Conjugate

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

private def coefficientConjugation {ι : Type} (φ : ℂ ≃+* ℂ) :
    MvPolynomial ι ℂ ≃+* MvPolynomial ι ℂ :=
  RingEquiv.ofRingHom (MvPolynomial.map (φ : ℂ →+* ℂ)) (MvPolynomial.map (φ.symm : ℂ →+* ℂ))
    (by ext <;> simp) (by ext <;> simp)

private def quotientConjugation {ι : Type} (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ)) :
    MvPolynomial ι ℂ ⧸ I ≃+* MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I :=
  Ideal.quotientEquiv I _ (coefficientConjugation φ) (by congr 1)

private lemma aeval_quotientConjugation {ι : Type} (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ))
    {n : ℕ} (v : Fin n → MvPolynomial ι ℂ ⧸ I) (F : MvPolynomial (Fin n) ℂ) :
    aeval (quotientConjugation φ I ∘ v) F =
      quotientConjugation φ I (aeval v (F.map (φ.symm : ℂ →+* ℂ))) := by
  have key : (aeval (quotientConjugation φ I ∘ v)).toRingHom =
      ((quotientConjugation φ I).toRingHom.comp
        ((aeval v).toRingHom.comp (MvPolynomial.map (φ.symm : ℂ →+* ℂ)))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, RingHom.coe_comp,
        Function.comp_apply, map_C, RingEquiv.toRingHom_eq_coe]
      rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ ⧸ I),
        IsScalarTower.algebraMap_apply ℂ (MvPolynomial ι ℂ)
          (MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq, quotientConjugation,
        Ideal.quotientEquiv_mk]
      simp [coefficientConjugation]
    · intro i
      simp
  exact congrArg (fun f => f F) key

theorem conjugateIdealTrdeg_holds : ConjugateIdealTrdeg := by
  intro ι _ φ I n ⟨v, hv⟩
  refine ⟨quotientConjugation φ I ∘ v, ?_⟩
  rw [algebraicIndependent_iff]
  intro F hF
  rw [aeval_quotientConjugation, map_eq_zero_iff _ (quotientConjugation φ I).injective] at hF
  have h0 := hv.eq_zero_of_aeval_eq_zero _ hF
  exact MvPolynomial.map_injective _ φ.symm.injective (by simpa using h0)

end AbcNumberFields.ThetaHeights
