module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Fourier

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

private theorem vanish_iff_fourierCoeff_eq_zero {g M : ℕ} (hM : 0 < M)
    (hfin : MonomialFourierFinite g M) (hexp : BiconeFourierExpansion g M)
    (huniq : FourierUniquenessSiegel g) (hlat : MonomialFourierLattice g M)
    (R : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) :
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), Siegel τ →
      eval (biconeThetaPoint M τ z) R = 0) ↔ ∀ A v, biconeFourierCoeff R A v = 0 := by
  constructor
  · intro h A v
    have hc := huniq (M ^ 2) (fun Av => biconeFourierCoeff R Av.1 Av.2) (pow_pos hM 2) ?_ ?_
    · exact congrFun hc (A, v)
    · rintro ⟨A', v'⟩ hne
      have hne' : ∑ m ∈ R.support, R.coeff m * monomialFourierCoeff m A' v' ≠ 0 := hne
      obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
      exact (hlat hfin hM m A' v').2 (right_ne_zero_of_mul hm)
    · intro τ z hτ
      have hs := hexp hM R τ z hτ
      rw [h τ z hτ] at hs
      exact hs
  · intro h τ z hτ
    obtain ⟨-, hs⟩ := hexp hM R τ z hτ
    have h0 : HasSum (fun Av : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        biconeFourierCoeff R Av.1 Av.2 * biconeExponential Av.1 Av.2 τ z) 0 := by
      simp [h]
    exact hs.unique h0

theorem cyclotomicBiconeTwistOf_holds : CyclotomicBiconeTwistOf := by
  intro g M hM hcomp hfin hexp huniq hlat hcoef htc φ k hk hφ σ hσ P _hK
  have key := fun R => vanish_iff_fourierCoeff_eq_zero hM hfin hexp huniq hlat R
  calc P ∈ thetaBiconeIdeal g M
      ↔ ∀ d e A v, biconeFourierCoeff (biconeComponent d e P) A v = 0 := by
        rw [hcomp]
        exact forall₂_congr fun d e => key _
    _ ↔ ∀ d e A v, biconeFourierCoeff (biconeComponent d e
          (biconeTwist σ (twistScalar M k) (P.map (φ : ℂ →+* ℂ)))) A v = 0 := by
        refine forall₄_congr fun d e A v => ?_
        rw [htc, hcoef φ k hk hφ σ hσ, map_eq_zero_iff φ φ.injective]
    _ ↔ biconeTwist σ (twistScalar M k) (P.map (φ : ℂ →+* ℂ)) ∈ thetaBiconeIdeal g M := by
        rw [hcomp]
        exact (forall₂_congr fun d e => key _).symm

end AbcNumberFields.ThetaHeights

end
