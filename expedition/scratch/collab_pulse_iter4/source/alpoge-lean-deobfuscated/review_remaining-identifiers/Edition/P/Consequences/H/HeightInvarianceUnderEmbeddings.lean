/- Reading edition
Shows the logarithmic height of a number field element is unchanged by any field
embedding, via the weighted mass formula at the curve with coefficients one and t² and an
imported height axiom.
-/

module
public import P.Consequences.I.IntegralPointAndThueBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial ArithmeticCore.V StatementData ArithmeticResults.Curves2

private lemma weightedMass_one_sq_zero {F : Type} [Field F] [NumberField F] (t : F) :
    weightedPointHeight2 1 (t ^ 2) 0 = ht t / 3 := by
  have hVectorPowers : ![(0 : F) ^ 6, 1 ^ 3, (t ^ 2) ^ 2] = ![0, 1, t ^ 4] := by
    ext i; fin_cases i <;> simp; ring
  unfold weightedPointHeight2 ht
  rw [hVectorPowers, logHeight_cons_zero, logHeight_swap, ← logHeight₁_eq_logHeight, logHeight₁_pow]
  push_cast
  field_simp
  ring

private lemma ht_map_of_disc_ne_zero (hMassHeight : WeightedMassHeightProperties) {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] (f : F →+* E) (t : F) (hDiscNe9 : 4 + 27 * t ^ 4 ≠ 0) : ht (f t) = ht t := by
  obtain ⟨C, -, h⟩ := hMassHeight
  have hd : 4 * (1 : F) ^ 3 + 27 * (t ^ 2) ^ 2 ≠ 0 := by
    convert hDiscNe9 using 1; ring
  have h1 := (h F 1 (t ^ 2) 0 t (by ring) hd).2.2.2.2 E f
  rw [map_one, map_pow, map_zero, weightedMass_one_sq_zero, weightedMass_one_sq_zero] at h1
  linarith

theorem ht_map_eq (hMassHeight : WeightedMassHeightProperties) {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] (f : F →+* E) (z : F) : ht (f z) = ht z := by
  by_cases h0 : 4 + 27 * z ^ 4 = 0
  · have hz : z ≠ 0 := by
      rintro rfl; norm_num at h0
    have hi : 4 + 27 * z⁻¹ ^ 4 ≠ 0 := by
      intro h'
      have h'' : 4 * z ^ 4 + 27 = 0 := by
        have hZFourthNeZero : z ^ 4 ≠ 0 := pow_ne_zero 4 hz
        field_simp at h'
        linear_combination h'
      have hChar713 : (713 : F) = 0 := by linear_combination 27 * h'' - 4 * h0
      norm_num at hChar713
    have key := ht_map_of_disc_ne_zero hMassHeight f z⁻¹ hi
    rw [map_inv₀] at key
    unfold ht at key ⊢
    rwa [logHeight₁_inv, logHeight₁_inv] at key
  · exact ht_map_of_disc_ne_zero hMassHeight f z h0

end ArithmeticResults.Integral
