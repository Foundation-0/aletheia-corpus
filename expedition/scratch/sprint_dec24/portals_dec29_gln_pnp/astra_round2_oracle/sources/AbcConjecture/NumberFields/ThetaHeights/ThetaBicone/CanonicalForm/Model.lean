module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NormalizedForm

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

private theorem aeval_mul_left_of_isHomogeneous {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {P : MvPolynomial σ R} {e : ℕ} (hP : P.IsHomogeneous e) (t : S) (r : σ → S) :
    aeval (fun c => t * r c) P = t ^ e * aeval r P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = e := by
    have := hP (mem_support_iff.mp hd)
    simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private theorem coe_aeval_thetaRatio {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F)
    (P : MvPolynomial (Characteristic g M) L) :
    ((aeval (thetaRatio hM ρ) P : thetaFunctionField hM ρ) : F) =
      aeval (fun c => ρ (X c) / ρ (X (zeroCharacteristic hM))) P := by
  change (thetaFunctionField hM ρ).val (aeval (thetaRatio hM ρ) P) = _
  rw [comp_aeval_apply]
  rfl

private theorem map_eq_pow_mul_aeval_thetaRatio {L : Type} [Field L] (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F)
    (h0 : ρ (X (zeroCharacteristic hM)) ≠ 0) {P : MvPolynomial (Characteristic g M) L} {e : ℕ}
    (hP : P.IsHomogeneous e) :
    ρ P = ρ (X (zeroCharacteristic hM)) ^ e *
      ((aeval (thetaRatio hM ρ) P : thetaFunctionField hM ρ) : F) := by
  rw [coe_aeval_thetaRatio, ← aeval_mul_left_of_isHomogeneous hP]
  simp_rw [mul_div_cancel₀ _ h0]
  exact DFunLike.congr_fun (aeval_unique ρ) P

private theorem adjoin_thetaRatio_eq_top {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F) :
    IntermediateField.adjoin L (Set.range (thetaRatio hM ρ)) = ⊤ := by
  apply IntermediateField.map_injective (thetaFunctionField hM ρ).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val,
    ← Set.range_comp]
  rfl

theorem modelOfIdentityOf_holds : ModelOfIdentityOf := by
  intro hTop g M hM L _ y F _ _ ρ b A B e x hA hB hρA hρB hyb h0 hx
  classical
  have hAe := map_eq_pow_mul_aeval_thetaRatio hM ρ h0 hA
  have hBe := map_eq_pow_mul_aeval_thetaRatio hM ρ h0 hB
  have ha : (aeval (thetaRatio hM ρ) A : thetaFunctionField hM ρ) ≠ 0 := by
    intro h
    apply hρA
    rw [hAe, h, IntermediateField.coe_zero, mul_zero]
  have hb : (aeval (thetaRatio hM ρ) B : thetaFunctionField hM ρ) ≠ 0 := by
    intro h
    apply hρB
    rw [hBe, h, IntermediateField.coe_zero, mul_zero]
  have hy : algebraMap L (thetaFunctionField hM ρ) (y b ^ 2) ≠ 0 :=
    (map_ne_zero _).mpr (pow_ne_zero 2 hyb)
  have hS : IntermediateField.adjoin L
      ((Finset.univ.image (thetaRatio hM ρ) : Finset (thetaFunctionField hM ρ)) :
        Set (thetaFunctionField hM ρ)) = ⊤ := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact adjoin_thetaRatio_eq_top hM ρ
  obtain ⟨m, hcoord, hcoeff⟩ := hTop L (thetaFunctionField hM ρ) g _ hS x
    (aeval (thetaRatio hM ρ) B /
      (aeval (thetaRatio hM ρ) A * algebraMap L (thetaFunctionField hM ρ) (y b ^ 2)))
    hx (div_ne_zero hb (mul_ne_zero ha hy))
  refine ⟨m, hcoord, ?_⟩
  have hcoe : ((algebraMap L (thetaFunctionField hM ρ) (y b ^ 2) : thetaFunctionField hM ρ) : F) =
      algebraMap L F (y b ^ 2) := rfl
  rw [hcoeff, hAe, hBe, IntermediateField.coe_div, IntermediateField.coe_mul, hcoe, mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero e h0)]

end AbcNumberFields.ThetaHeights
