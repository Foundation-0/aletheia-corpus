module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.CommonFactor

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix

theorem thetaSquareMultiplierTrivial_of_stages (hL : ThetaCommonFactorLinear)
    (hN : ThetaCommonFactorNull) : ThetaSquareMultiplierTrivial := by
  intro g
  obtain ⟨K₁, hK₁, hL'⟩ := hL g
  obtain ⟨K₂, hK₂, hN'⟩ := hN g
  refine ⟨K₁ * K₂, Nat.mul_pos hK₁ hK₂, fun M hM hdiv γ hγ hcong τ hτ A h hθ => ?_⟩
  obtain ⟨hunit, rfl⟩ :=
    hL' M hM (dvd_trans (Dvd.intro K₂ rfl) hdiv) γ hγ hcong τ hτ A h hθ
  have h0 := hN' M hM (dvd_trans (Dvd.intro_left K₁ rfl) hdiv) γ hγ hcong τ hτ _ h hθ
  rw [h0, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hunit.ne_zero]

end AbcNumberFields.ThetaHeights
