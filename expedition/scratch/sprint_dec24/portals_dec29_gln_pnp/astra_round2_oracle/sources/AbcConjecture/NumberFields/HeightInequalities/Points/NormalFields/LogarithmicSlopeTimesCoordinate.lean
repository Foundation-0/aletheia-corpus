import AbcConjecture.NumberFields.HeightInequalities.Points.NormalFields.Statements
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.NormalFields.Quotients

noncomputable section
namespace AbcNumberFields.Extra.Points.NormalFieldsOf
open MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.Extra.Towers.Normal.NormalFields.Quotients
open Fintype (card)

theorem mulLogSlope : MulLogSlope := by
  intro K γ σ τ _ _ _ _ _ s r 𝒮 c t ϑ z l w g₀ φ hφ ζ hζ i hW hB hA hϑ hreg
  have hz : ∀ k, QuotOfSize 1 w (Sum.elim z (0 : Fin s → K) k) := by
    rintro (k | k)
    · simpa [← congrFun hζ k] using quotOfSize_var (w := w) (ζ k)
    · exact quotOfSize_zero 1
  have hcoord := hreg.2.2 l
  unfold Sheet.coord at hcoord
  have hA0 : AbcNumberFields.V.evalRoot c t ϑ (𝒮.A l) ≠ 0 := by
    intro h; rw [h, zero_div] at hcoord; exact hcoord rfl
  have hB0 : AbcNumberFields.V.evalRoot c t ϑ 𝒮.B ≠ 0 := by
    intro h; rw [h, div_zero] at hcoord; exact hcoord rfl
  have hEA := quotOfSize_mono (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (quotOfSize_evalRoot c t φ hφ hϑ hA)
  have hEB := quotOfSize_mono (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (quotOfSize_evalRoot c t φ hφ hϑ hB)
  have hsA := quotOfSize_slope 𝒮 c t ϑ _ φ hφ hz hϑ hA hW hreg.2.1
  have hsB := quotOfSize_slope 𝒮 c t ϑ _ φ hφ hz hϑ hB hW hreg.2.1
  have key := quotOfSize_mul (quotOfSize_var (w := w) i)
    (quotOfSize_sub (quotOfSize_div hsA hEA hA0) (quotOfSize_div hsB hEB hB0))
  refine quotOfSize_mono ?_ key
  have h1 : (2 * g₀ + 1) ^ 3 ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (2 * g₀ + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  nlinarith

end AbcNumberFields.Extra.Points.NormalFieldsOf
