module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Conjugate

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

private lemma thetaFunction_genus_zero (M : ℕ) (τ : Matrix (Fin 0) (Fin 0) ℂ) (z : Fin 0 → ℂ)
    (c : Characteristic 0 M) : thetaFunction M τ z c = 1 := by
  simp [thetaFunction, tsum_fintype]

private lemma twistScalar_genus_zero (M k : ℕ) (c : Characteristic 0 M) :
    twistScalar M k c = 1 := by
  simp [twistScalar]

theorem conjugateThetaAtZero_holds : ConjugateThetaAtZero := by
  intro M hM φ k _ _ σ _ τ hτ
  refine ⟨τ, 1, hτ, ?_, fun P => ?_⟩
  · funext c
    simp [thetaConstant, thetaFunction_genus_zero, twistScalar_genus_zero]
  · simp only [thetaFunction_genus_zero, twistScalar_genus_zero, mul_one, eval_map]
    have h : eval₂ (φ : ℂ →+* ℂ) (fun _ => (1 : ℂ)) P = φ (eval (fun _ => 1) P) := by
      rw [show φ (eval (fun _ => 1) P) = (φ : ℂ →+* ℂ) (eval (fun _ => 1) P) from rfl,
        eval₂_comp]
      simp [Function.comp_def]
    rw [h, map_eq_zero_iff _ φ.injective]

end AbcNumberFields.ThetaHeights
