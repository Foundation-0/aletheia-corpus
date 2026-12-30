module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Conjugate
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ProportionalThetaConstants

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix

def ThetaFunctionCongruenceTransformation : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      CongruentOne (M * N) γ → ∃ ε : Characteristic g M → ℂ,
        (∀ c c', SameClass M N c c' → ε c = ε c') ∧
        ∀ τ, Siegel τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, thetaFunction M (siegelAction γ τ) (A *ᵥ z) c = h z * ε c * thetaFunction M τ z c

theorem proportionalThetaNullsSameImage_of_stages (hB : ThetaNullsGiveTorsionValues)
    (hE : TorsionValuesGiveImage) (hLift : TorusMapLift) (hPer : LiftPeriodic)
    (hAff : TorusMapAffine) (hInj : ThetaMapInjective) (hJ : AffineTorusMapSymplectic)
    (hT : ThetaFunctionCongruenceTransformation) (hC : NullClassNonzero) :
    ProportionalThetaNullsSameImage := by
  intro g
  obtain ⟨K, hK, hCg⟩ := nullMapCongruent_of_stages hB hE hLift hPer hAff hInj hJ g
  obtain ⟨K₂, hK₂, hT'⟩ := hT g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM hdiv τ₁ τ₂ h₁ h₂ hprop z => ?_⟩
  obtain ⟨γ, hγ, hcong, hτ⟩ := hCg M hM (dvd_trans ⟨K₂, rfl⟩ hdiv) τ₁ τ₂ h₁ h₂ hprop
  have h2M : 2 ∣ M := dvd_trans ⟨K * K₂, by ring⟩ hdiv
  obtain ⟨ε, hεc, hτε⟩ := hT' M hM (dvd_trans ⟨2 * K, by ring⟩ hdiv) h2M γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := hτε τ₁ h₁
  obtain ⟨κ, hκ, hκe⟩ := hprop
  subst hτ
  have key : ∀ c, h 0 * ε c = κ := by
    intro c
    obtain ⟨c', hsame, hne⟩ := hC g 2 M τ₁ c le_rfl hM h2M h₁
    have e₁ := congrFun hκe c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [thetaConstant, Pi.smul_apply, smul_eq_mul] at e₁ hne
    rw [hεc c c' hsame]
    apply mul_right_cancel₀ hne
    rw [← e₁, e₂]
  refine ⟨A *ᵥ z, h z * (κ / h 0), mul_ne_zero (hh z) (div_ne_zero hκ (hh 0)), ?_⟩
  funext c
  simp only [thetaFunctionVector, Pi.smul_apply, smul_eq_mul]
  rw [hθ z c, ← key c]
  field_simp [hh 0]

end AbcNumberFields.ThetaHeights
