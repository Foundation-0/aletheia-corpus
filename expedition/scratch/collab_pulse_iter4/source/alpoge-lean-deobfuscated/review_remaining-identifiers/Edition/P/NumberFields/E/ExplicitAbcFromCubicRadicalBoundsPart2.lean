/- Reading edition
Specializes the binary form bound to XY(X−Y) and estimates the projective threshold by the
discriminant to derive explicit abc bounds under the slope hypothesis.
-/

import P.NumberFields.L.LengthBoundFromSuperadditivityPart4
import P.Arithmetic.U.UniformNumberFieldBoundFromLengthPart2
import P.NumberFields.B.BalancedWittVanishingByRemainderBoundsPart2
import P.NumberFields.N.NonzeroWittVanishingFromBalancedInputsPart2
import P.NumberFields.B.BinaryFormRadicalFromWittVanishingPart2
import P.NumberFields.N.NumberFieldDegreeDiscriminantBound
import P.NumberFields.B.BinaryCubicRadicalComparison
import P.NumberFields.S.SquarefreeProductOfThreeLinearForms
import P.NumberFields.T.TwoSidedFractionalIdealPlaceBounds
import P.NumberFields.P.PrincipalIdealRemainderBound

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.ExplicitAbc
open NumberField Module MvPolynomial Gadget Gadget.LocalCertificateExistence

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
    house (((X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).coeff i : 𝓞 F) : F) ≤ Real.exp 0 := by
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
    ((isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)).mul ((isHomogeneous_X _ 0).sub (isHomogeneous_X _ 1))
  have hsq : Squarefree (map (algebraMap (𝓞 F) F) (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F))) := by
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
  Nat.mul_pos (by omega) (pow_pos (by unfold E.PrimeLifting.levelParameter2; omega) 2)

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

theorem explicit_bound_of_three_le {q : ℕ} (hq : 3 ≤ q) (t : ℕ) :
    binaryFormRadicalBound q (1 / (t + 1)) (projectiveExponent (certificateLevel2 q t)) (binaryFormRadicalBoundParameter q t) :=
  binary_form_bound_of_witt_vanishing (projective_exponent_pos (Nat.succ_pos _)) (CoordDual.Data2.graph_data_of_place_and_remainder small_ideal_element_of_approximation principal_ideal_approximation)
    _ _ _ _ q t hq (auxiliary_polynomial_family_exists q)
    (projective_estimate_of_slope slope (Nat.succ_pos _) (le_max_right _ _))

theorem abc_bound_of_slope (t : ℕ) : heightRadicalBound (1 / (t + 1)) (abcExponent t) (ternaryBound t) :=
  abc_of_cubic_projective_bound (explicit_bound_of_three_le slope le_rfl (t + 1))

theorem has_abc_bound_of_slope : uniformHeightConductorFamily auxiliaryBound5 := fun t _ F _ _ _ x h0 h1 =>
  (abc_bound_of_slope slope t F x h0 h1).trans (add_le_add le_rfl (projective_bound_le_discr_factor _ _ F))

end ArithmeticCore.NumberFields.ExplicitAbc
