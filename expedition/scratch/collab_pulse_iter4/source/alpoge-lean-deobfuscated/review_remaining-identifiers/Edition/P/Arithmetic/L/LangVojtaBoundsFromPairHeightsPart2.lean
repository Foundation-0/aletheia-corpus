/- Reading edition
Combines polynomial representations of independent ratios with pair height estimates to
derive ordinary and sharp Lang–Vojta bounds under a growth lift.
-/

module
public import P.Arithmetic.L.LogJacobianOfIndependentCoordinates
public import P.Arithmetic.L.LangVojtaSizeAndGrowthEstimatesPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights
open StatementData NumberField Height Module MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.PolynomialBoundProperties

namespace LangVojtaReduction

theorem le_of_absorbing_half {X Y A t m R : ℝ} (E : ℝ) (hA : 0 < A) (ht : 0 ≤ t) (h1 : X ≤ A * (1 + Y))
    (h2 : Y ≤ m * t + 1 / (2 * A) * X + R) (hE : 2 * A * m ≤ E) : X ≤ E * t + 2 * A * (1 + R) := by
  have h3 : A * Y ≤ A * (m * t) + X / 2 + A * R := by
    have := mul_le_mul_of_nonneg_left h2 hA.le
    have e : A * (m * t + 1 / (2 * A) * X + R) = A * (m * t) + X / 2 + A * R := by field_simp
    linarith
  have h4 : 2 * A * m * t ≤ E * t := mul_le_mul_of_nonneg_right hE ht
  nlinarith

theorem truncCount_nonneg (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.truncCount2 y := by
  unfold Pair.truncCount2
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

theorem log_abs_discr_nonneg35 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem exists_polynomials_with_height_bound {G : ℕ → ℕ} (hS : Lang2.PolynomialSectionHeightBound G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {m : ℕ} {f : Fin (P.n + 1) → P.K} (hf : FormsBounded2 g P T m 0 f)
    (hind : AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) :
    ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
      (∀ i, Bounded2 (G (2 * g)) (p i) ∧ q * f i = aeval P.x (p i)) ∧
      ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises2 P.x y →
        Exceptional2 (G (2 * g)) (y ∘ T) ∨
          logHeight y / finrank ℚ F ≤
            G (2 * g) * (1 + (logHeight fun i => aeval y (p i)) / finrank ℚ F) := by
  obtain ⟨p, q, hpq, hy⟩ := hS (2 * g) P T f (pair_bounded_mono (by omega) hf.1) hind
    (fun i => quot_of_size_div_of_common_denominator (log_jacobian_ne_zero_of_pair_bounded hf.1) hf.2.2 i 0)
  refine ⟨p, q, hpq, ?_⟩
  intro F _ _ y hy'
  refine (hy F y hy').imp id fun h => ?_
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hd]
  calc logHeight y ≤ (G (2 * g) : ℝ) * ((finrank ℚ F : ℝ) + logHeight fun i => aeval y (p i)) := h
    _ = (G (2 * g) : ℝ) * (1 + (logHeight fun i => aeval y (p i)) / finrank ℚ F) * finrank ℚ F := by
      field_simp

theorem exists_growth_predecessor_bounds {G : ℕ → ℕ} (hG : Good G) (g : ℕ) :
    ∃ g', g' + 1 = 2 * G (2 * g) ∧ g ≤ g' ∧ G (2 * g) ≤ g' := by
  have h1 := four_mul_sq_add_four_le_growth hG (2 * g)
  have h2 := three_mul_le_growth hG (2 * g)
  exact ⟨2 * G (2 * g) - 1, by omega, by omega, by omega⟩

theorem imported_lang_vojta_of_lift {G G' : ℕ → ℕ} (hL : Lift G G') (hS : Lang2.PolynomialSectionHeightBound G)
    (hV : ImportedPairHeightWith G) : ImportedLangVojtaWith G' := by
  intro g P T m f hParams23 hPGood2 hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := exists_polynomials_with_height_bound hS hParams23 hind
  obtain ⟨g', hg', hgg', hGrowthBound9⟩ := exists_growth_predecessor_bounds hL.1 g
  have hmLeG3 : m ≤ g := by have := hParams23.2.1; omega
  obtain ⟨e1, e2, -, -, hFinalLower2, hFinalUpper2⟩ := lift_growth_bounds4 (d := finrank ℚ F) hL hmLeG3 hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (exceptional_mono e1 hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (forms_bounded_mono hgg' hParams23) (has_bounded_gaussian_witness_mono hgg' hPGood2)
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
  obtain ⟨-, -, hGDoubleLeGrowth, hGrowthLeGrowthPrime, hFinalLower2, hFinalUpper2⟩ := lift_growth_bounds4 (d := finrank ℚ F) hL hmLeG3 hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (exceptional_mono (show G (2 * g) ≤ growthValue G' g (finrank ℚ F) from hGDoubleLeGrowth) hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (forms_bounded_mono hgg' hParams23) (has_bounded_gaussian_witness_mono hgg' hPGood2)
      (fun i => polynomial_bound_mono hGrowthBound9 (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl
      (exceptional_mono (show growthValue G g' (finrank ℚ F) ≤ growthValue G' g (finrank ℚ F) from hGrowthLeGrowthPrime) hE)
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

end LangVojtaReduction

open LangVojtaReduction

theorem lifted_lang_vojta_bounds2 : LiftedLangVojtaBounds := fun _ _ hL hS => ⟨imported_lang_vojta_of_lift hL hS, imported_companion_of_lift hL hS⟩

end ArithmeticCore.EffectiveHeights
