module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.BracketIntegral
import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.RealisationAlmostEverywhere
import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.ThetaAnalytic
import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.ThetaPolynomialZeroSet
import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.AnalyticZeroSetNull

namespace AbcNumberFields.ThetaHeights

open MvPolynomial MeasureTheory Filter ThetaRealize

private theorem setting_of_siegel {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
    {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F} (hτ : Siegel τ)
    (hρ : IsThetaCone L i τ M F ρ) : Setting i τ ρ where
  cone := hρ
  differentiable c := differentiableOn_univ.mp (thetaAnalytic_holds g M τ hτ c).differentiableOn
  ae_ne_zero Q hQ :=
    thetaDenominatorsAeOf_holds thetaAnalytic_holds analyticZeroSetNull_holds g M τ hτ L i Q hQ

section

variable {g M : ℕ} {hM : 0 < M} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
  {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F}

private theorem realizeK_thetaRatio_eventually (hS : Setting i τ ρ) (c : Characteristic g M) :
    ∀ᶠ z in openFull g, realizeK i τ (thetaRatio hM ρ c) z =
      thetaFunction M τ z c / thetaFunction M τ z (zeroCharacteristic hM) := by
  by_cases h0 : ρ (X (zeroCharacteristic hM)) = 0
  · have h10 : ρ (1 : MvPolynomial (Characteristic g M) L) ≠ 0 := by simp
    have hr : ((thetaRatio hM ρ c : thetaFunctionField hM ρ) : F) = ρ 0 / ρ 1 := by
      change ρ (X c) / ρ (X (zeroCharacteristic hM)) = _
      rw [h0, div_zero, map_zero, zero_div]
    filter_upwards [realizeFun_eq_div hS h10 hr] with z hz
    have hθ : thetaFunction M τ z (zeroCharacteristic hM) = 0 := by
      simpa [polyValue, twistedThetaValue] using polyValue_eq_zero hS.cone h0 z
    change realizeFun i τ ρ _ z = _
    rw [hz.2, hθ]
    simp [polyValue, twistedThetaValue]
  · have hr : ((thetaRatio hM ρ c : thetaFunctionField hM ρ) : F) =
        ρ (X c) / ρ (X (zeroCharacteristic hM)) := rfl
    filter_upwards [realizeFun_eq_div hS h0 hr] with z hz
    change realizeFun i τ ρ _ z = _
    rw [hz.2]
    simp [polyValue, twistedThetaValue]

private theorem realizeK_aeval_eventually (hS : Setting i τ ρ) {ι : Type}
    (k : ι → thetaFunctionField hM ρ) (P : MvPolynomial ι L) :
    ∀ᶠ z in openFull g,
      realizeK i τ (aeval k P) z = eval₂ i (fun j => realizeK i τ (k j) z) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [realizeK_algebraMap (hM := hM) hS a] with z hz
    rw [aeval_C, hz, eval₂_C]
  | add p q hp hq =>
    filter_upwards [hp, hq, realizeK_add hS (aeval k p) (aeval k q)] with z h1 h2 h3
    rw [map_add, h3, h1, h2, eval₂_add]
  | mul_X p j hp =>
    filter_upwards [hp, realizeK_mul hS (aeval k p) (k j)] with z h1 h2
    rw [map_mul, aeval_X, h2, h1, eval₂_mul, eval₂_X]

end

public theorem realizeAeval_holds : RealizeAeval := by
  intro g M hM L _ _ i τ F _ _ ρ hτ hρ
  have hS := setting_of_siegel hτ hρ
  exact ⟨fun c => ae_of_openFull (realizeK_thetaRatio_eventually hS c),
    fun ι _ P k => ae_of_openFull (realizeK_aeval_eventually hS k P)⟩

end AbcNumberFields.ThetaHeights
