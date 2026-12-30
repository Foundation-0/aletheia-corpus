module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Fourier

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

private theorem monomial_fourier_expansion (hM : 0 < M) (hexp : MonomialThetaExpansion g M)
    (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (hτ : Siegel τ) :
    Summable (fun Av : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖monomialFourierCoeff m Av.1 Av.2 * biconeExponential Av.1 Av.2 τ z‖) ∧
      HasSum (fun Av : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          monomialFourierCoeff m Av.1 Av.2 * biconeExponential Av.1 Av.2 τ z)
        (eval (biconeThetaPoint M τ z) (monomial m 1)) := by
  obtain ⟨hs, hh⟩ := hexp hM m τ z hτ
  set f : (MonomialSlot m → Fin g → ℤ) → ℂ := fun n =>
    slotPhase n * biconeExponential (slotTauFrequency n) (slotZFrequency n) τ z with hf
  let F : (MonomialSlot m → Fin g → ℤ) → Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) :=
    fun n => (slotTauFrequency n, slotZFrequency n)
  have key : ∀ Av : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      ∑' b : F ⁻¹' {Av}, f b =
        monomialFourierCoeff m Av.1 Av.2 * biconeExponential Av.1 Av.2 τ z := by
    intro Av
    let e : F ⁻¹' {Av} ≃
        {n : MonomialSlot m → Fin g → ℤ //
          slotTauFrequency n = Av.1 ∧ slotZFrequency n = Av.2} :=
      Equiv.subtypeEquivRight fun n => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, F, Prod.ext_iff]
    rw [monomialFourierCoeff, ← tsum_mul_right]
    calc ∑' b : F ⁻¹' {Av}, f b
        = ∑' b : F ⁻¹' {Av}, slotPhase (e b).1 * biconeExponential Av.1 Av.2 τ z := by
          refine tsum_congr fun b => ?_
          have hb : F b.1 = Av := b.2
          simp only [hf, e, Equiv.subtypeEquivRight_apply_coe]
          rw [show slotTauFrequency b.1 = Av.1 from congrArg Prod.fst hb,
            show slotZFrequency b.1 = Av.2 from congrArg Prod.snd hb]
      _ = _ := e.tsum_eq fun n => slotPhase n.1 * biconeExponential Av.1 Av.2 τ z
  have hsum := hh.tsum_fiberwise F
  have hnorm := hs.hasSum.tsum_fiberwise F
  simp only [key] at hsum
  refine ⟨?_, hsum⟩
  refine hnorm.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun Av => ?_
  rw [← key]
  exact norm_tsum_le_tsum_norm (hs.subtype _)

private theorem eval_eq_sum_monomial {σ : Type*} (x : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval x P = ∑ m ∈ P.support, P.coeff m * eval x (monomial m 1) := by
  rw [eval_eq]
  simp [eval_monomial, Finsupp.prod]

theorem biconeFourierExpansionOf_holds : BiconeFourierExpansionOf := by
  intro g M _hfin hexp hM P τ z hτ
  have hmono := fun m => monomial_fourier_expansion hM hexp m τ z hτ
  have hterm : ∀ Av : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      biconeFourierCoeff P Av.1 Av.2 * biconeExponential Av.1 Av.2 τ z =
        ∑ m ∈ P.support,
          P.coeff m * (monomialFourierCoeff m Av.1 Av.2 * biconeExponential Av.1 Av.2 τ z) := by
    intro Av
    simp only [biconeFourierCoeff, Finset.sum_mul, mul_assoc]
  simp only [hterm]
  rw [eval_eq_sum_monomial]
  refine ⟨?_, hasSum_sum fun m _ => (hmono m).2.mul_left (P.coeff m)⟩
  refine (summable_sum (s := P.support) fun m _ =>
    ((hmono m).1.mul_left ‖P.coeff m‖)).of_nonneg_of_le (fun _ => norm_nonneg _) fun Av => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]

end AbcNumberFields.ThetaHeights
