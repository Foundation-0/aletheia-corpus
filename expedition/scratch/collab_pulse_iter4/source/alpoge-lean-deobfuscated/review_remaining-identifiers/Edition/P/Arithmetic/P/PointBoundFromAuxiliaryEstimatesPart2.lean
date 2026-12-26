/- Reading edition
Shows quotient size bounds survive reindexing variables, and combines a quotient size
lemma with direction selection to derive the stated point bound.
-/

import P.Arithmetic.S.ScaledLevelEstimateComponentsPart2

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.ScaledPointBound
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformExplicitBoundsForm (IsTangentFrameAt height2 HasBoundedMatchedGenerators MatchedGenerated)
open StatementData (ht)
open Fintype (card)
open ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative.QuotientSizeBounds2

private theorem quotOfSize_of_comp2 {τ τ' K : Type} [CommRing K] {g : ℕ} {w : τ → K} (f : τ' → τ) {v : K}
    (h : QuotOfSize2 g (w ∘ f) v) : QuotOfSize2 g w v := by
  obtain ⟨p, q, hp, hq, hPQ, heq⟩ := h
  refine ⟨rename f p, rename f q, PolynomialBoundProperties.bounded_rename25 hp f, PolynomialBoundProperties.bounded_rename25 hq f, ?_, ?_⟩
  · rwa [aeval_rename]
  · rwa [aeval_rename, aeval_rename]

theorem point_bound_from_aux (h₁ : ScaledDerivativeQuotientSize) (h₂ : DirectionSelection) : BoundedTangentGeneratorsOfEstimates := by
  intro a G G' hOcticSplit F γ σ _ _ _ _ _ r g 𝓛 c₀ x V A ha hApprox ρ hρ 𝒮 c t ϑ Λ₀ Λ htx hSizeAux hLambdaLe hΛ hc hreg hCoord hq hCoordAux7
    z' hz' hAdmissible51 hApproxReg
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hsize := quadratic_base_le_power hOcticSplit g (card γ) (card σ) r 𝓛.s hSizeAux.1 hs ha
  refine ⟨γ ⊕ (Fin (card σ) × γ), inferInstance, Sum.elim c fun p => z' p.1 p.2, card σ,
    fun b l => x l * 𝒮.logDeriv4 c t ϑ (Sum.elim (z' b) 0) l, ?_, ?_, le_rfl, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact hsize.2
  · rintro (k | ⟨b, k⟩)
    · exact hc k
    · exact (hz' b k).trans hΛ
  · intro b l
    set w : (γ ⊕ Fin (card σ) × γ) ⊕ (σ ⊕ Fin r) → F := Sum.elim (Sum.elim c fun p => z' p.1 p.2) x with hw
    have hφ : w ∘ Sum.elim (fun k => .inl (.inl k)) (fun j => .inr (.inl (𝓛.e j))) = Sum.elim c t := by
      funext k
      rcases k with k | j
      · rfl
      · simp [hw, htx]
    have hGW : QuotOfSize2 (G g) w ϑ := by
      refine quotOfSize_of_comp2 (Sum.map Sum.inl id) ?_
      convert hq using 2
      funext k
      rcases k with k | j <;> rfl
    have hm := h₁ F γ σ _ 𝓛.s r 𝒮 c t ϑ (z' b) l w (G g) _ hφ (fun k => .inl (.inr (b, k))) rfl (.inr l)
      hSizeAux.2.1 hSizeAux.2.2.1 (hSizeAux.2.2.2.1 l) hGW hreg
    exact quot_of_size_mono hsize.1 hm
  · refine h₂ F γ σ r 𝓛 c₀ x V A hApprox ρ hρ 𝒮 c t ϑ htx hCoord hCoordAux7 z' Λ (hLambdaLe.trans hΛ) hAdmissible51 fun b => ?_
    refine ⟨(hApproxReg b).1, fun I v hI hIv l => ⟨((hApproxReg b).2 I v hI hIv l).1, fun w hw => ?_⟩⟩
    exact (((hApproxReg b).2 I v hI hIv l).2 w hw).trans (Real.exp_le_exp.mpr hΛ)

end ArithmeticCore.ExtendedVars.PointBounds2.ScaledPointBound
