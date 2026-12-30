module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.SymbolNaturality
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.SymbolDegrees
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.SymbolIntegrality

@[expose] public section

noncomputable section
namespace AbcNumberFields.TorusTowers
namespace SymbolSizes
open Polynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.BoundedLaws SymbolIntegers

theorem scaledSmall_ofCoeff (D d : ℕ) (i : ℕ) :
    ScaledSmall D 0 (3 * d + 2) ((ofCoeff (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).coeff i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ :=
    MvPolynomial.X none ^ d + ∑ j : Fin d, MvPolynomial.X (some j) * MvPolynomial.X none ^ (j : ℕ)
  have hQ : AbcNumberFields.V.EffectiveHeightInequalities.Bounded (3 * d + 2) Q := by
    refine bounded_mono (g := 2 * d + 1) (by omega) (bounded_add (g := 2 * d)
      (bounded_mono (g := d * 1) (by omega) ?_)
      (bounded_mono (g := d + (Finset.univ : Finset (Fin d)).card) (by simp; omega)
        (bounded_sum _ _ fun j _ => ?_)))
    · exact bounded_pow (bounded_X (σ := Option (Fin d)) none) d
    · exact bounded_mono (g := 1 + (j : ℕ) * 1) (by have := j.2; omega)
        (bounded_mul (bounded_X _) (bounded_pow (bounded_X _) _))
  have hmap : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map (MvPolynomial.map (Int.castRingHom ℚ)) =
      ofCoeff (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) := by
    simp [Q, ofCoeff, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some, Polynomial.map_sum]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_, (boundedPoly_optionEquivLeft hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← hmap, coeff_map]

theorem scaledSmall_reflected (D d : ℕ) (i : ℕ) :
    ScaledSmall D 0 (3 * d + 2) (((-1) ^ d * (ofCoeff (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
      (1 - X)).coeff i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ := MvPolynomial.C ((-1 : ℤ) ^ d) *
    ((1 - MvPolynomial.X none) ^ d + ∑ j : Fin d, MvPolynomial.X (some j) * (1 - MvPolynomial.X none) ^ (j : ℕ))
  have h1 : AbcNumberFields.V.EffectiveHeightInequalities.Bounded 2 (1 - MvPolynomial.X none : MvPolynomial (Option (Fin d)) ℤ) := by
    rw [sub_eq_add_neg, ← MvPolynomial.C_1]
    exact bounded_add (bounded_C (by norm_num)) (bounded_neg (bounded_X _))
  have hQ : AbcNumberFields.V.EffectiveHeightInequalities.Bounded (3 * d + 2) Q := by
    refine bounded_mono (g := 0 + (3 * d + 2)) (by omega) (bounded_mul (g := 0) (bounded_C (by simp)) ?_)
    refine bounded_add (g := 3 * d + 1) (bounded_mono (g := d * 2) (by omega) ?_)
      (bounded_mono (g := 2 * d + 1 + (Finset.univ : Finset (Fin d)).card) (by simp; omega)
        (bounded_sum _ _ fun j _ => ?_))
    · exact bounded_pow h1 d
    · exact bounded_mono (g := 1 + (j : ℕ) * 2) (by have := j.2; omega)
        (bounded_mul (bounded_X _) (bounded_pow h1 _))
  have hmap : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map (MvPolynomial.map (Int.castRingHom ℚ)) =
      (-1) ^ d * (ofCoeff (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X) := by
    simp [Q, ofCoeff, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
      Polynomial.map_sum, Polynomial.sum_comp]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_, (boundedPoly_optionEquivLeft hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← hmap, coeff_map]

theorem small_of_bounded {σ : Type} {b : ℕ} {F : MvPolynomial σ ℤ} (h : AbcNumberFields.V.EffectiveHeightInequalities.Bounded b F) :
    AbcNumberFields.SharpDiscriminant.StateDescentLemmas.Small 2 b F := h

theorem thirteen_pow_le (d : ℕ) : 13 ^ d ≤ (d + 3).factorial ^ 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 3) + 1 by ring, Nat.factorial_succ, mul_pow, pow_succ, mul_comm]
    exact Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ d + 3 + 1 by omega) 2)) ih

theorem size_le_symbolSize (d x' : ℕ) :
    d.factorial * ((d + 1).factorial ^ 2 - x') + 13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial) ≤
      symbolSize d := by
  set G := (d + 3).factorial
  have h1 : d.factorial ≤ G := Nat.factorial_le (by omega)
  have h2 : (d + 1).factorial ≤ G := Nat.factorial_le (by omega)
  have h6 : 6 ≤ G := by
    have h := Nat.factorial_le (show 3 ≤ d + 3 by omega)
    have h3 : Nat.factorial 3 = 6 := rfl
    omega
  have h3 : 3 * d + 2 ≤ G := by
    have hf : d + 2 ≤ (d + 2).factorial := Nat.self_le_factorial _
    have hG : G = (d + 3) * (d + 2).factorial := Nat.factorial_succ (d + 2)
    nlinarith
  have hA : d.factorial * ((d + 1).factorial ^ 2 - x') ≤ G * G ^ 2 :=
    Nat.mul_le_mul h1 ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left h2 2))
  have hB : 13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial) ≤ G ^ 2 * G ^ 2 * (G + G) :=
    Nat.mul_le_mul (Nat.mul_le_mul (thirteen_pow_le d) (Nat.pow_le_pow_left h1 2)) (Nat.add_le_add h3 h1)
  have hG : G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) ≤ G ^ 6 := by
    have h5 : G ^ 3 ≤ G ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    calc G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) = G ^ 3 + 2 * G ^ 5 := by ring
      _ ≤ 3 * G ^ 5 := by omega
      _ ≤ G * G ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = G ^ 6 := by ring
  exact (Nat.add_le_add hA hB).trans hG

end SymbolSizes

open SymbolSizes SymbolIntegers AbcNumberFields.V.EffectiveHeightInequalities.BoundedLaws in
theorem symbolSizes : SymbolSizes := by
  refine ⟨fun R S _ _ _ _ φ d t => SymbolNaturality.rootSymbols_map φ t, fun d => ?_⟩
  intro 𝒮
  refine ⟨SymbolNaturality.length_rootSymbols_le _, fun f hf =>
    ⟨SymbolDegrees.totalDegree_rootSymbols_le d f hf, ?_⟩⟩
  have hD0 : 0 < d.factorial := Nat.factorial_pos d
  have key : ∃ x', x' + 1 ≤ d.factorial ^ 2 * (0 + 1) ∧
      ScaledSmall d.factorial x' (13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial)) f := by
    simp only [𝒮, rootSymbols, List.mem_append] at hf
    rcases hf with hf | hf
    · exact scaledSmall_symbols hD0 d 0 _ _ dvd_rfl (SymbolDegrees.ofCoeff_bounds d).1 (by simp)
        (scaledSmall_ofCoeff _ d) f hf
    · exact scaledSmall_symbols hD0 d 0 _ _ dvd_rfl (SymbolDegrees.reflected_bounds d).1 (by simp)
        (scaledSmall_reflected _ d) f hf
  obtain ⟨x', hx', hs⟩ := key
  have hE : x' ≤ (d + 1).factorial ^ 2 := by
    have := Nat.pow_le_pow_left (Nat.factorial_le (show d ≤ d + 1 by omega)) 2
    omega
  obtain ⟨F, hF, hb⟩ := hs.raise ((d + 1).factorial ^ 2 - x')
  rw [Nat.add_sub_cancel' hE] at hF
  refine ⟨F, small_of_bounded (bounded_mono (size_le_symbolSize d x') hb), ?_⟩
  rw [hF, MvPolynomial.smul_eq_C_mul]

end AbcNumberFields.TorusTowers
