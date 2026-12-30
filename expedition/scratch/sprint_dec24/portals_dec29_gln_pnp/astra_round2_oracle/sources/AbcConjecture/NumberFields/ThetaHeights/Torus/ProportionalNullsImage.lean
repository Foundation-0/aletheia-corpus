module
public import AbcConjecture.NumberFields.ThetaHeights.Torus.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix

theorem proportionalThetaNullsSameImageOfTwo_holds : ProportionalThetaNullsSameImageOfTwo := by
  intro hCg hT hC g
  obtain ⟨K, hK, hCg⟩ := hCg g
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
    obtain ⟨c', hsame, hne⟩ := hC g M τ₁ c hM h2M h₁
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
