/- Reading edition
Records nonnegativity of field constants and heights and monotonicity of auxiliary
polynomial bounds, then combines several estimates into the scaled point bound statement.
-/

import P.Arithmetic.S.ScaledLevelEstimateComponentsPart2

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.ScaledPointBound
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformExplicitBoundsForm (IsTangentFrameAt height2 HasBoundedMatchedGenerators)
open StatementData (ht)
open Fintype (card)
open ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative (add_two_le_growth growth_le_forward_growth size_mono25)

private theorem fieldHeightConst_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ ArithmeticCore.NumberFields.fieldConstant2 F := by
  unfold ArithmeticCore.NumberFields.fieldConstant2 ArithmeticCore.NumberFields.logRootDiscriminant
  have hd : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hn : (1 : ℝ) ≤ (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  linarith [Real.log_nonneg hn, div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))]

private theorem ht_nonneg {F : Type} [Field F] [NumberField F] (u : F) : 0 ≤ ht u :=
  div_nonneg (Height.zero_le_logHeight₁ u) (Nat.cast_nonneg _)

private theorem has_small_aux_polynomial_mono4 {ι F : Type} [Field F] [NumberField F] {e e' : ℕ} {R R' : ℝ} {t : ι → F}
    (he : e ≤ e') (hR : R ≤ R') (h : HasBoundedRelation e R t) : HasBoundedRelation e' R' t := by
  obtain ⟨P, hP, hd, hc, hz⟩ := h
  exact ⟨P, hP, hd.trans he, fun α => (hc α).trans hR, hz⟩

private theorem one_le_height2 {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) : 1 ≤ height2 c := by
  unfold ArithmeticCore.UniformExplicitBoundsForm.height2
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => ht_nonneg (c k)]

theorem rounding_balance_identity : ScaledLevelEstimates := by
  intro hRefinement hSE hSLe hBAux _ hT hSBasic hApproximation a G G' hOcticSplit hDichotomy hGinW hScale hSumAux F _ _ σ _ _ r 𝓛 c₀ g x V A ha hρ hsize hApprox
  choose ρ hρ using hρ
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have hHeight : 1 ≤ height2 c₀ := one_le_height2 c₀
  have he₀ : 0 ≤ ArithmeticCore.NumberFields.fieldConstant2 F := fieldHeightConst_nonneg F
  have hgg : G g ≤ G' g := growth_le_forward_growth hOcticSplit g
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hGNonneg : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  rcases hDichotomy F σ r 𝓛 c₀ g x V A ρ ha' hρ hsize hApprox with hrel | ⟨γ, _, 𝒮, c, ϑ, hCard22, hc, hValEq14, hreg, hRecon,
    hq, hCoordAux7, hlast⟩
  · refine Or.inr (Or.inl (has_small_aux_polynomial_mono4 hgg ?_ hrel))
    exact (hBAux a G G' hOcticSplit g (card σ) r 𝓛.s (height2 c₀) _ 0 hs ha hHeight he₀ le_rfl
      (mul_nonneg hGNonneg (mul_nonneg hGNonneg (by linarith)))).2.2
  set t : Fin 𝓛.s → F := fun i => x (.inl (𝓛.e i))
  have h1 : G g ≤ G (G g) := by have := add_two_le_growth hOcticSplit.1 (G g); omega
  obtain ⟨ι, κ, _, _, Y, hι, hInj, hY⟩ := hScale γ σ 𝓛.s r (G (G g)) (G (G g)) 𝒮 ρ hs ha le_rfl
    (size_mono25 𝒮 ρ h1 hCard22)
  rcases hSE hT a G G' hOcticSplit hGinW hSumAux F γ σ ι κ 𝓛.s r g 𝓛.e 𝒮 ρ c ϑ x Y ha' hCard22 hValEq14 hreg hRecon hι hInj
      (fun S _ _ c z q t₀ hRatePos hw => (hY S c).1 z q t₀ hRatePos hw) with hRel18 | hSolution
  · exact Or.inl hRel18
  obtain ⟨E, _, _, _, hWittVars, z, q, t₀, hRatePos, hw, hHomog, hcard, hBound, hzy, hRest⟩ :=
    hSLe hSBasic F γ σ ι κ 𝓛.s r (G (G g)) (G (G (G g))) 𝒮 ρ c Y hι hInj (fun S _ _ c y hy => (hY S c).2 y hy) hSolution
  set S : ℝ := ∑ j, ht (c j)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => ht_nonneg (c j)
  have hSLe2 : S ≤ G g * (G g * height2 c₀) := by
    calc S ≤ ∑ _j : γ, (G g * height2 c₀) := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * (G g * height2 c₀) := by simp
      _ ≤ G g * (G g * height2 c₀) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hCard22.1) (mul_nonneg hGNonneg (by linarith))
  obtain ⟨auxWitness, hWitnessSpec7, hBound2⟩ := hBAux a G G' hOcticSplit g (card σ) r 𝓛.s (height2 c₀) _ S hs ha hHeight he₀ hS0 hSLe2
  have hOneLe : 1 ≤ HeightGrowth.certificateBound (G (G (G g))) (G (G (G g))) := by
    unfold HeightGrowth.certificateBound
    exact Nat.one_le_pow _ _ (by omega)
  have hh : (1 : ℝ) ≤ (HeightGrowth.certificateBound (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 * (1 + S) := by
    have : (1 : ℝ) ≤ (HeightGrowth.certificateBound (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 :=
      one_le_pow₀ (by exact_mod_cast hOneLe)
    nlinarith
  obtain ⟨z', hzMem, hzBound, hZSpec⟩ := hApproximation F γ σ E 𝓛.s r (G (G g)) (scaledLevelDegreeBound G g (card σ) r 𝓛.s) 𝒮 ρ c _ hWittVars
    z q t₀ hRatePos hw (hHomog.trans (by unfold scaledLevelDegreeBound; omega)) (hcard.trans (by unfold scaledLevelDegreeBound; omega))
    (by unfold scaledLevelDegreeBound; omega) hh hBound hzy hRest
  have hBoundNonneg : 0 ≤ scaledLevelHeightBound G g (card σ) r 𝓛.s S (ArithmeticCore.NumberFields.fieldConstant2 F) := by
    unfold scaledLevelHeightBound
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) (by linarith)) he₀)
  rcases hlast E z' t₀ hRatePos (scaledLevelHeightBound G g (card σ) r 𝓛.s S (ArithmeticCore.NumberFields.fieldConstant2 F)) hzMem hw.2.1
      hzBound with hrel | hAdmissible51
  · exact Or.inr (Or.inl (has_small_aux_polynomial_mono4 hgg hWitnessSpec7 hrel))
  refine Or.inr (Or.inr ?_)
  exact hRefinement a G G' hOcticSplit F γ σ r g 𝓛 c₀ x V A ha hApprox ρ hρ 𝒮 c t ϑ _ _ rfl hCard22 hBoundNonneg auxWitness
    (fun k => (hc k).trans hBound2) hreg hRecon hq hCoordAux7 z' hzMem hAdmissible51 (hZSpec t ϑ hreg)

end ArithmeticCore.ExtendedVars.PointBounds2.ScaledPointBound
