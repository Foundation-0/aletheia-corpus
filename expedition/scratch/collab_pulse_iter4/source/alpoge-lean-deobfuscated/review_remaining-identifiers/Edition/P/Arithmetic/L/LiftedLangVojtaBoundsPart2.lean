/- Reading edition
Combines a growth-function lift and a Lang-type estimate to transfer two quantitative
Vojta-style bounds to the lifted growth function, and bundles both transfer theorems into
a single conjunction.
-/

module
public import P.Arithmetic.U.UnitStepAndHeightInequalities
public import P.Arithmetic.L.LangVojtaBoundsFromPairHeightsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open StatementData NumberField Height Module MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.PolynomialBoundProperties ArithmeticCore.EffectiveHeights
  ArithmeticCore.EffectiveHeights.LangVojtaReduction

namespace LiftedLangVojtaBounds

theorem imported_lang_vojta_of_lift {G G' : ℕ → ℕ} (hL : Lift G G') (hS : Lang2.PolynomialSectionHeightBound G)
    (hV : ImportedPairHeightWith G) : ImportedLangVojtaWith G' := by
  intro g P T m f hParams23 hPGood2 hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := exists_polynomials_with_height_bound hS hParams23 hind
  obtain ⟨g', hg', hgg', hGrowthBound9⟩ := exists_growth_predecessor_bounds hL.1 g
  have hmLeG3 : m ≤ g := by have := hParams23.2.1; omega
  obtain ⟨e1, e2, -, -, hFinalLower2, hFinalUpper2⟩ := lift_growth_bounds4 (d := finrank ℚ F) hL hmLeG3 hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (exceptional_mono e1 hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (forms_bounded_mono hgg' hParams23) hPGood2
      (fun i => polynomial_bound_mono hGrowthBound9 (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl (exceptional_mono e2 hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := four_mul_sq_add_four_le_growth hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (le_of_absorbing_half (G' g) hA (truncCount_nonneg P y) hX hY (by exact_mod_cast hFinalLower2)).trans ?_
  have hFBound := log_abs_discr_nonneg35 F
  have hGrowthBound6 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast hFinalUpper2
  have h7 := mul_le_mul_of_nonneg_right hGrowthBound6 (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have hLogNonneg : (0 : ℝ) ≤ G (2 * g) * Real.log |(discr F : ℝ)| := mul_nonneg hA.le hFBound
  nlinarith

theorem imported_companion_of_lift {G G' : ℕ → ℕ} (hL : Lift G G') (hS : Lang2.PolynomialSectionHeightBound G)
    (hV : chartBoundsStatement G) : ImportedSharpLangVojtaWith G' := by
  intro g P T m f hParams23 hPGood2 hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := exists_polynomials_with_height_bound hS hParams23 hind
  obtain ⟨g', hg', hgg', hGrowthBound9⟩ := exists_growth_predecessor_bounds hL.1 g
  have hmLeG3 : m ≤ g := by have := hParams23.2.1; omega
  obtain ⟨-, -, hGrowthLeLifted, hProjection, hFinalLower2, hFinalUpper2⟩ := lift_growth_bounds4 (d := finrank ℚ F) hL hmLeG3 hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (exceptional_mono (show G (2 * g) ≤ growthValue G' g (finrank ℚ F) from hGrowthLeLifted) hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (forms_bounded_mono hgg' hParams23) hPGood2
      (fun i => polynomial_bound_mono hGrowthBound9 (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl
      (exceptional_mono (show growthValue G g' (finrank ℚ F) ≤ growthValue G' g (finrank ℚ F) from hProjection) hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := four_mul_sq_add_four_le_growth hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (le_of_absorbing_half (G' g) hA (truncCount_nonneg P y) hX hY (by exact_mod_cast hFinalLower2)).trans ?_
  have hd : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| / finrank ℚ F :=
    div_nonneg (log_abs_discr_nonneg35 F) (Nat.cast_nonneg _)
  have hMBound : (2 * G (2 * g) * m : ℝ) ≤ G' g := by exact_mod_cast hFinalLower2
  have hGrowthBound6 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast hFinalUpper2
  have h7 := mul_le_mul_of_nonneg_right hMBound hd
  nlinarith

end LiftedLangVojtaBounds

theorem lifted_lang_vojta_bounds : LiftedLangVojtaBounds := fun _ _ hL hS => ⟨LiftedLangVojtaBounds.imported_lang_vojta_of_lift hL hS, LiftedLangVojtaBounds.imported_companion_of_lift hL hS⟩

end ArithmeticCore.ProofSteps
