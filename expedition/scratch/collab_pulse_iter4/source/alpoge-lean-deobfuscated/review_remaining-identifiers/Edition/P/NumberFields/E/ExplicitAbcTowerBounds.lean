/- Reading edition
Specializes a projective inequality to the cubic XY(X − Y) and bounds the resulting height
constants by explicit powers and towers.
-/

import P.NumberFields.L.LengthBoundFromSuperadditivity
import P.Arithmetic.N.NumberFieldVanishingBoundTransfers
import P.NumberFields.C.ConstraintWeightsForBinaryFormRadicals
import P.NumberFields.D.DiscriminantDegreeAndSquarefreeCubic
import P.NumberFields.F.FractionalIdealLatticeApproximation
import P.Arithmetic.C.ComparisonConstantTowerEstimates
import P.PrimeSelection.F.FrobeniusScalesAndCutoffBounds

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.ExplicitAbc
open NumberField Module MvPolynomial Poly3 Poly3.params5

private lemma cubic_eq_sub_monomials (R : Type) [CommRing R] :
    (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) R) =
      monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 -
        monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
  have e1 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 0 1 =
      Finsupp.single 0 2 + Finsupp.single 1 1 := by
    ext j; fin_cases j <;> simp
  have e2 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 1 1 =
      Finsupp.single 0 1 + Finsupp.single 1 2 := by
    ext j; fin_cases j <;> simp
  simp only [X, monomial_mul_monomial, one_mul, mul_sub, e1, e2]

private lemma cubic_coeff_house_le_one {F : Type} [Field F] [NumberField F] (i : Fin 2 →₀ ℕ) :
    house (((X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).coeff i : 𝓞 F) : F) ≤
        Real.exp 0 := by
  have h1 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  have hn : house (-1 : F) = 1 := by simpa using house_intCast (K := F) (-1)
  rw [cubic_eq_sub_monomials, coeff_sub, coeff_monomial, coeff_monomial, Real.exp_zero]
  split_ifs <;> simp [h0, h1, hn]

theorem abc_of_cubic_projective_bound {e₀ n B : ℕ} (hScaledEq2 : binaryFormRadicalBound 3 (1 / ((n + 1 : ℕ) + 1)) e₀ B) :
    heightRadicalBound (1 / (n + 1)) e₀ B := by
  intro F _ _ x hx0 hx1
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  simp only [← RingOfIntegers.coe_eq_algebraMap] at hx0 hx1 ⊢
  have hbNeZero : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hbNeZero
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx0
  have hab : a ≠ b := by rintro rfl; exact hx1 (div_self hbF)
  have hT := (imported_projective_level_bound_properties e₀ F).2.2.2.2 B
  have hN := logarithmic_radical_nonneg ((a : F) / b)
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  by_cases hlt : StatementData.ht ((a : F) / b) < fieldErrorTerm e₀ B F
  · nlinarith
  push Not at hlt
  have hhom : (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).IsHomogeneous 3 :=
    ((isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)).mul
        ((isHomogeneous_X _ 0).sub (isHomogeneous_X _ 1))
  have hsq : Squarefree (map (algebraMap (𝓞 F) F)
      (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F))) := by
    simpa only [map_mul, map_sub, map_X] using squarefree_binary_cubic F
  have hEvalProductNeZero : eval ![a, b] (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)) ≠ 0 := by
    simp [ha0, hbNeZero, sub_eq_zero, hab]
  have key := hScaledEq2 F _ 0 hhom hsq le_rfl cubic_coeff_house_le_one a b hbNeZero hEvalProductNeZero (by simpa using hlt)
  have hEvalAux := cubic_radical_le_log_radical a b ha0 hbNeZero hab
  push_cast at key
  have e : (1 + 1 / ((n : ℝ) + 1)) * ((3 : ℝ) - 2 - 1 / ((n : ℝ) + 1 + 1)) = 1 := by
    field_simp; ring
  have hRatioHeightBound : StatementData.ht ((a : F) / b) ≤ (1 + 1 / ((n : ℝ) + 1)) * StatementData.logarithmicRadical2 ((a : F) / b) := calc
    StatementData.ht ((a : F) / b) = (1 + 1 / ((n : ℝ) + 1)) * (((3 : ℝ) - 2 - 1 / ((n : ℝ) + 1 + 1)) *
        StatementData.ht ((a : F) / b)) := by rw [← mul_assoc, e, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (key.trans hEvalAux) (by positivity)
  linarith

private lemma log_pow_le_factorial_mul_exp (B : ℕ) {d : ℝ} (hd : 1 ≤ d) :
    (1 + Real.log d) ^ B ≤ B.factorial * (Real.exp 1 * d) := by
  have hy : 0 ≤ 1 + Real.log d := by linarith [Real.log_nonneg hd]
  have h := Real.pow_div_factorial_le_exp _ hy B
  rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by positivity)] at h
  linarith

theorem projective_bound_le_discr_factor (e₀ B : ℕ) (F : Type) [Field F] [NumberField F] :
    fieldErrorTerm e₀ B F ≤ (9 * B * e₀.factorial : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  set d : ℝ := (finrank ℚ F : ℝ) with hdDef
  set L : ℝ := Real.log |(discr F : ℝ)| with hLDef3
  have hOneLeD : (1 : ℝ) ≤ d := by
    rw [hdDef]; exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    have h0 : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
    have : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (by exact_mod_cast h0)
    exact this
  have hDLeTwiceOneAddL : d ≤ 2 * (1 + L) := degree_le_twice_one_add_log_discr F
  have hExpAux := log_pow_le_factorial_mul_exp e₀ hOneLeD
  have he := Real.exp_one_lt_d9
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hf : (0 : ℝ) ≤ e₀.factorial := Nat.cast_nonneg _
  have hr : 0 ≤ 1 + L / d := by positivity
  have key : (1 + L / d) * d = d + L := by field_simp
  unfold fieldErrorTerm logRootDiscriminant
  rw [← hdDef, ← hLDef3]
  push_cast
  have one : 1 ≤ (1 + Real.log d) ^ e₀ := one_le_pow₀ (by linarith [Real.log_nonneg hOneLeD])
  have hq : 0 ≤ L / d := by positivity
  calc (B : ℝ) * ((1 + Real.log d) ^ e₀ + L / d) ≤ B * (1 + Real.log d) ^ e₀ * (1 + L / d) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hB
    _ ≤ B * (e₀.factorial * (Real.exp 1 * d)) * (1 + L / d) := by gcongr
    _ = B * e₀.factorial * Real.exp 1 * (d + L) := by rw [← key]; ring
    _ ≤ B * e₀.factorial * 3 * (3 * (1 + L)) := by
        have hBf : 0 ≤ (B : ℝ) * e₀.factorial := mul_nonneg hB hf
        gcongr
        · linarith
        · linarith
    _ = 9 * B * e₀.factorial * (1 + L) := by ring

theorem projective_exponent_pos {n : ℕ} (hn : 0 < n) : 1 ≤ projectiveExponent n :=
  Nat.mul_pos (by omega) (pow_pos (by unfold E.Lifting6.levelParameter2; omega) 2)

variable (slope : LatticeRealizationOfStageHypotheses)
include slope

theorem projective_estimate_of_slope {n a : ℕ} (hn : 0 < n) (hna : n ≤ a) :
    projectiveBoundHolds (fun F _ _ ι κ _ _ => nonzeroWittVanishing F ι κ) (projectiveExponent n) n a (nonzeroVanishingCoefficient n a) :=
  have sq : ∀ {b c : ℕ}, n ≤ b → n ≤ (c + 1) * b ^ 2 := fun h =>
    h.trans ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have h₃ : n ≤ 3 * a := by omega
  nonzero_vanishing_of_balanced (projective_exponent_pos hn) small_ideal_element_of_approximation hn hna
    (balanced_vanishing_of_remainder (projective_exponent_pos hn) principal_ideal_approximation hn h₃
      (ConstantTuple2.CoordinateVanishing.Over.uniform_bound_of_length_bound hn (sq h₃) (length_bound_holds_of_le slope (sq (sq h₃)))))

theorem projective_bound_of_slope {q : ℕ} (hq : 3 ≤ q) (t : ℕ) :
    binaryFormRadicalBound q (1 / (t + 1)) (projectiveExponent (certificateLevel2 q t)) (binaryFormCoefficient q t) :=
  binary_form_bound_of_witt_vanishing (projective_exponent_pos (Nat.succ_pos _))
      (CoordDual.Data2.graph_data_of_place_and_remainder small_ideal_element_of_approximation principal_ideal_approximation)
    _ _ _ _ q t hq (root_auxiliary_family_exists q)
    (projective_estimate_of_slope slope (Nat.succ_pos _) (le_max_right _ _))

theorem abc_bound_of_slope (t : ℕ) : heightRadicalBound (1 / (t + 1)) (abcExponent t) (abcCoefficient t) :=
  abc_of_cubic_projective_bound (projective_bound_of_slope slope le_rfl (t + 1))

theorem has_abc_bound_of_slope : uniformHeightConductorFamily abcDiscriminantCoefficient :=
  fun t _ F _ _ _ x h0 h1 =>
  (abc_bound_of_slope slope t F x h0 h1).trans (add_le_add le_rfl (projective_bound_le_discr_factor _ _ F))

end ArithmeticCore.NumberFields.ExplicitAbc

end

end

namespace ArithmeticCore.NumberFields.ExplicitAbc
open E E.TowerArith HeightElimination Poly3 Poly3.params5 NumberField
open StatementData (expTower)

open HasUniformCoordinateApproximation (below_absorb_offset imported_below_of_le_two_pow_of_le)
open TowerConstants2 (imported_below_pow_of_le_two_pow)

theorem projective_exponent_le_pow {x n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 ^ x) : projectiveExponent n ≤ 2 ^ (3 * x + 56) :=
  calc projectiveExponent n ≤ 2 ^ 14 * 2 ^ x * (2 ^ 21 * 2 ^ x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn)
          (Nat.pow_le_pow_left ((PrimeBounds.growthExponent_le_linear h₀).trans
              (Nat.mul_le_mul_left _ hn)) 2)
    _ = _ := by ring

theorem projective_constant_growth {x n a k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x)
    (ha : a ≤ 2 ^ x)
    (hk : ImportedBelow 0 (2 * x + 100) 0 k) : ImportedBelow 0 (36 * x + 460) 0 (nonzeroVanishingCoefficient n a k) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 (2 * x + 100) (by omega)
  have one : ∀ i, 1 ≤ 2 ^ i := fun _ => Nat.one_le_two_pow
  have a₁ : 6 * (3 * a) ^ 2 ≤ 2 ^ (2 * x + 6) :=
    calc _ = 54 * a ^ 2 := by ring
      _ ≤ 2 ^ 6 * (2 ^ x) ^ 2 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left ha 2)
      _ = _ := by ring
  unfold nonzeroVanishingCoefficient rescaledRuleBound TowerConstants2.squareEnvelope amplifiedCoefficient comparisonCoefficient stageCoefficient
  generalize 6 * (3 * a) ^ 2 = b at a₁
  have a₂ : (5 * b ^ 2) ^ 2 ≤ 2 ^ (8 * x + 30) :=
    calc _ = 25 * b ^ 4 := by ring
      _ ≤ 2 ^ 6 * (2 ^ (2 * x + 6)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
      _ = _ := by ring
  have e : (4 * b + 14) * ((2 * b + 3) * b * n) + 10 * (b + 2) ≤ 2 ^ (7 * x + 25) := by
    have h₁ := one (2 * x + 6)
    have h₂ : 2 ^ (2 * x + 6) ≤ 2 ^ (7 * x + 18) := Nat.pow_le_pow_right two_pos (by omega)
    have h₃ : (4 * b + 14) * ((2 * b + 3) * b * n) ≤ 90 * 2 ^ (7 * x + 18) :=
      calc _ ≤ 18 * 2 ^ (2 * x + 6) * (5 * 2 ^ (2 * x + 6) * 2 ^ (2 * x + 6) * 2 ^ x) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) a₁) hn)
        _ = _ := by ring
    rw [show 2 ^ (7 * x + 25) = 128 * 2 ^ (7 * x + 18) by ring]
    omega
  have k' : ImportedBelow 0 (2 * x + 100) 4 (8 * k ^ 2) := (c 8).mul (hk.pow 2)
  have T : ImportedBelow 0 (9 * x + 145) 0 (AbcCriteria.amplificationFactor b b n (1000 * (8 * k ^ 2) ^ 8)) :=
    below_absorb_offset (imported_below_pow_of_le_two_pow
      ((((c 2).mul ((c 1000).mul (k'.pow 8))).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize AbcCriteria.amplificationFactor b b n (1000 * (8 * k ^ 2) ^ 8) = R at T
  have c₁ := @tower_bound_of_le_two_pow_twenty 0 (9 * x + 145) (by omega)
  have h2 : ImportedBelow 0 (x + 4) 0 (2 * (5 * b ^ 2) ^ 2) := by
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega)
        (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := HasUniformCoordinateApproximation.comparison_constant_below (y := 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (below_absorb_offset (imported_below_pow_of_le_two_pow h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).absorb_shift
  have m := ((below_absorb_offset (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono
      (c' := 2) (by decide)
  have Q := ((below_absorb_offset (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := below_absorb_offset (imported_below_pow_of_le_two_pow Q (projective_exponent_le_pow h₀ hn))
      (show _ ≤ 36 * x + 420 by omega)
  have u := @tower_bound_of_le_two_pow_twenty 0 (36 * x + 420) (by omega) 1
  have A := below_absorb_offset (((c (10 ^ 4)).mul (k'.pow 8)).mono (c' := 14) (by decide))
      (show _ ≤ 36 * x + 420 by omega)
  have A' := below_absorb_offset (((c 100).mul (hk.pow 2)).mono (c' := 4) (by decide))
      (show _ ≤ 36 * x + 420 by omega)
  exact below_absorb_offset ((A'.mul (((A.mul (((M.add u).mul (below_absorb_offset T (by omega))).add u)).pow 2).add
      u)).mono
    (c' := 20) (by decide)) (by omega)

theorem abc_parameter_bounds {t l : ℕ} (hl : 1488 * (t + 2) = l) :
    abcExponent t ≤ 2 ^ (3 * l + 83) ∧ ImportedBelow 0 (36 * l + 784) 10 (abcCoefficient t) := by
  have hValueAtThree : rootAuxiliaryOffset 3 = 61 := rfl
  have el : auxiliaryLength 61 3 (t + 1) = l := by rw [auxiliaryLength, ← hl]; ring
  have hr₂ : 2 * exponentR2 3 (t + 1) ≤ l := by rw [exponentR2]; omega
  have hy : 20 ≤ l := by omega
  rw [abcExponent, abcCoefficient, binaryFormCoefficient, constraintSizeBound, certificateLevel2, CoordDual.explicitRadicalBoundParameter, CoordDual.radicalBoundParameter,
      CoordDual.radicalInstanceSize, requiredInstanceSize, hValueAtThree, el]
  clear hl el
  generalize exponentR2 3 (t + 1) = r at hr₂
  have hr : r ≤ l := by omega
  have n₀ := @tower_bound_of_le_two_pow_twenty 0 l hy
  have n₁ := @tower_bound_of_le_two_pow_twenty 0 (2 * l + 60) (by omega)
  have up : ∀ {c x : ℕ}, ImportedBelow 0 l c x → c ≤ 60 → ImportedBelow 0 (2 * l + 60) 0 x :=
      fun h hc => below_absorb_offset h (by omega)
  have one : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have L : ImportedBelow 0 l 0 l := tower_bound_of_le_two_pow Nat.lt_two_pow_self.le
  have R : ImportedBelow 0 l 0 r := L.of_le2 hr
  have m0 : 2 * certificateDepth 3 l ≤ 2 ^ (l + 9) := by
    have : 4 ^ ((l + (3 + 4) + 1) / 2) ≤ 2 ^ (l + 8) := by
      rw [show (4 : ℕ) ^ ((l + (3 + 4) + 1) / 2) = (2 ^ 2) ^ ((l + (3 + 4) + 1) / 2) from rfl,
          ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [certificateDepth, firstPowerExponent, pow_succ]
    omega
  have M : ImportedBelow 0 l 11 (certificateDepth 3 l + 1) := (tower_bound_of_le_two_pow (c := 9) (by omega)).add (n₀ 1)
  have T := (n₀ 8).mul (M.pow 2)
  have S : 4 * certificateDepth 3 l + 2 ≤ 2 ^ (l + 11) := by
    rw [pow_add] at m0 ⊢
    omega
  have κ : ImportedBelow 0 (2 * l + 60) 0 (parameterEliminationBound2 3 l) := below_absorb_offset (imported_below_pow_of_le_two_pow
    ((((n₀ 2).mul (T.mul (L.add (n₀ (matrixAuxiliaryOffset 3 + 2) (by decide))))).add (n₀ 1)).mono (c' := 30)
        (by decide)) S)
    (by omega)
  have P : ImportedBelow 0 l 13 (numeratorPower 3 (certificateDepth 3 l)) := (n₀ (4 * 3)).mul M
  have A : ImportedBelow 0 l 20 (initialNumeratorDegree 3 61 l (certificateDepth 3 l)) :=
      (P.mul (T.mul (L.of_le2 (Nat.sub_le _ _)))).mono (by decide)
  have C : ImportedBelow 0 l 22 (depthScaledWeightBound 61 l (certificateDepth 3 l)) :=
      (M.mul (((n₀ 2).mul T).mul (L.add (n₀ 61)))).mono (by decide)
  have Z : ImportedBelow 0 (2 * l + 60) 20 (annihilatingPolynomialDegreeBound 1 3 r 61 l (certificateDepth 3 l) (parameterEliminationBound2 3 l)) :=
    ((up ((n₀ (100 * 1 * 3)).mul (R.pow 4)) (by decide)).mul ((up ((P.add C).add A) (by decide)).add
      ((n₁ ((8 * 1) ^ (1 + 1))).mul (((up A (by decide)).add κ).add (n₁ 1))))).mono (by decide)
  have order : certificateDepth 3 l + 1 ≤ 2 ^ (l + 9) := by
    rw [pow_add] at m0 ⊢
    omega
  have shape : max (r ^ 2 + 11) (certificateDepth 3 l + 1) ≤ 2 ^ (l + 9) := by
    have : r ^ 2 ≤ 2 ^ l := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    exact max_le (by rw [pow_add]; omega) order
  have lift : ∀ {c x : ℕ}, ImportedBelow 0 l c x → c ≤ 60 → ImportedBelow 0 (36 * l + 784) 0 x :=
      fun h hc => below_absorb_offset h (by omega)
  have B := below_absorb_offset (projective_constant_growth (x := l + 9) (by omega) (Nat.succ_pos _) order shape
    (below_absorb_offset Z (by omega))) (show _ ≤ 36 * l + 784 by omega)
  exact ⟨(projective_exponent_le_pow (Nat.succ_pos _) order).trans (Nat.pow_le_pow_right two_pos (by omega)),
    (((lift ((n₀ 100).mul (((n₀ 3).add R).pow 5)) (by decide)).mul
      ((lift (((n₀ 3).mul A).add (n₀ 9)) (by decide)).add B)).add B).mono (by decide)⟩

theorem abc_exponent_le_pow (t : ℕ) : abcExponent t ≤ 2 ^ (2 ^ 13 * (t + 2)) :=
  le_trans (abc_parameter_bounds rfl).1 (Nat.pow_le_pow_right two_pos (by omega))

theorem abc_constant_le_tower (t : ℕ) : abcCoefficient t ≤ expTower 2 (2 ^ 16 * (t + 2)) :=
  le_trans (abc_parameter_bounds rfl).2 (tower_mono6 2 (by omega))

theorem abc_discr_factor_le_tower (t : ℕ) : abcDiscriminantCoefficient t ≤ expTower 2 (2 ^ 16 * (t + 2)) := by
  obtain ⟨E, C⟩ := abc_parameter_bounds (t := t) rfl
  have E' : ImportedBelow 0 (36 * (1488 * (t + 2)) + 784) 0 (abcExponent t).factorial := below_absorb_offset
    ((imported_below_pow_of_le_two_pow (imported_below_of_le_two_pow_of_le E le_rfl) E).of_le2 (Nat.factorial_le_pow _))
        (by omega)
  exact le_trans ((((tower_bound_of_le_two_pow_twenty (by omega) 9).mul C).mul E').mono (c' := 20) (by decide))
      (tower_mono6 2 (by omega))

theorem explicit_abc_of_slope (slope : LatticeRealizationOfStageHypotheses) (t : ℕ) :
    heightRadicalBound (1 / (t + 1)) (2 ^ (2 ^ 13 * (t + 2))) (expTower 2 (2 ^ 16 * (t + 2))) := by
  intro F _ _ x h0 h1
  refine (abc_bound_of_slope slope t F x h0 h1).trans (add_le_add le_rfl
    (((imported_projective_level_bound_properties _ F).2.1 _ _ (abc_constant_le_tower t)).trans ?_))
  exact (imported_projective_level_bound_properties _ F).2.2.2.1 _ _ (abc_exponent_le_pow t)

theorem tower_abc_bound_of_slope (slope : LatticeRealizationOfStageHypotheses) :
    uniformHeightConductorFamily fun t => expTower 2 (2 ^ 16 * (t + 2)) := fun t d F _ _ hd x h0 h1 =>
  (has_abc_bound_of_slope slope t d F hd x h0 h1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (abc_discr_factor_le_tower t)) (add_nonneg zero_le_one (Real.log_nonneg (by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))))))

end ArithmeticCore.NumberFields.ExplicitAbc
