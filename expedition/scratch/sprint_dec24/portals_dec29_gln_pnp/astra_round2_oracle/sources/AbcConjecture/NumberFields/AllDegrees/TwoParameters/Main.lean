import AbcConjecture.NumberFields.AllDegrees.TwoParameters.WittPointRules
import AbcConjecture.NumberFields.AllDegrees.TwoParameters.AdicCalculus
import AbcConjecture.NumberFields.AllDegrees.TwoParameters.Homogenisation
import AbcConjecture.NumberFields.AllDegrees.TwoParameters.BalancedPlaces
import AbcConjecture.NumberFields.AllDegrees.TwoParameters.BinaryForms
import AbcConjecture.NumberFields.AllDegrees.ElementaryBounds.DegreeDiscriminantBound
import AbcConjecture.NumberFields.AllDegrees.ElementaryBounds.Radical
import AbcConjecture.NumberFields.AllDegrees.ElementaryBounds.Squarefree
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.BalancedElement
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.SmallRemainder

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Two
open NumberField Module MvPolynomial BinaryForm BinaryForm.Cert

private lemma form_eq_monomial (R : Type) [CommRing R] :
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

private lemma house_coeff_form_le {F : Type} [Field F] [NumberField F] (i : Fin 2 →₀ ℕ) :
    house (((X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).coeff i : 𝓞 F) : F) ≤ Real.exp 0 := by
  have h1 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  have hn : house (-1 : F) = 1 := by simpa using house_intCast (K := F) (-1)
  rw [form_eq_monomial, coeff_sub, coeff_monomial, coeff_monomial, Real.exp_zero]
  split_ifs <;> simp [h0, h1, hn]

theorem polylogAt_of_form {e₀ n B : ℕ} (hform : FormPolylogAt 3 (1 / ((n + 1 : ℕ) + 1)) e₀ B) :
    PolylogAt (1 / (n + 1)) e₀ B := by
  intro F _ _ x hx0 hx1
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  simp only [← RingOfIntegers.coe_eq_algebraMap] at hx0 hx1 ⊢
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb0
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx0
  have hab : a ≠ b := by rintro rfl; exact hx1 (div_self hbF)
  have hT := (levelLaws e₀ F).2.2.2.2 B
  have hN := normalizedLogRadical_nonneg ((a : F) / b)
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  by_cases hlt : AbcVojtaHyperbolicity.ht ((a : F) / b) < level e₀ B F
  · nlinarith
  push Not at hlt
  have hhom : (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).IsHomogeneous 3 :=
    ((isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)).mul ((isHomogeneous_X _ 0).sub (isHomogeneous_X _ 1))
  have hsq : Squarefree (map (algebraMap (𝓞 F) F) (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F))) := by
    simpa only [map_mul, map_sub, map_X] using squarefree_X_mul_X_mul_X_sub_X F
  have hev : eval ![a, b] (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)) ≠ 0 := by
    simp [ha0, hb0, sub_eq_zero, hab]
  have key := hform F _ 0 hhom hsq le_rfl house_coeff_form_le a b hb0 hev (by simpa using hlt)
  have hrad := formRadical_le_normalizedLogRadical a b ha0 hb0 hab
  push_cast at key
  have e : (1 + 1 / ((n : ℝ) + 1)) * ((3 : ℝ) - 2 - 1 / ((n : ℝ) + 1 + 1)) = 1 := by
    field_simp; ring
  have hmain : AbcVojtaHyperbolicity.ht ((a : F) / b) ≤ (1 + 1 / ((n : ℝ) + 1)) * AbcVojtaHyperbolicity.normalizedLogRadical ((a : F) / b) := calc
    AbcVojtaHyperbolicity.ht ((a : F) / b) = (1 + 1 / ((n : ℝ) + 1)) * (((3 : ℝ) - 2 - 1 / ((n : ℝ) + 1 + 1)) *
        AbcVojtaHyperbolicity.ht ((a : F) / b)) := by rw [← mul_assoc, e, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (key.trans hrad) (by positivity)
  linarith

private lemma one_add_log_pow_le (B : ℕ) {d : ℝ} (hd : 1 ≤ d) :
    (1 + Real.log d) ^ B ≤ B.factorial * (Real.exp 1 * d) := by
  have hy : 0 ≤ 1 + Real.log d := by linarith [Real.log_nonneg hd]
  have h := Real.pow_div_factorial_le_exp _ hy B
  rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by positivity)] at h
  linarith

theorem level_le (e₀ B : ℕ) (F : Type) [Field F] [NumberField F] :
    level e₀ B F ≤ (9 * B * e₀.factorial : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  set d : ℝ := (finrank ℚ F : ℝ) with hd_def
  set L : ℝ := Real.log |(discr F : ℝ)| with hL_def
  have hd1 : (1 : ℝ) ≤ d := by
    rw [hd_def]; exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    have h0 : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
    have : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (by exact_mod_cast h0)
    exact this
  have hdL : d ≤ 2 * (1 + L) := finrank_le_two_mul_one_add_log_discr F
  have hpow := one_add_log_pow_le e₀ hd1
  have he := Real.exp_one_lt_d9
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hf : (0 : ℝ) ≤ e₀.factorial := Nat.cast_nonneg _
  have hr : 0 ≤ 1 + L / d := by positivity
  have key : (1 + L / d) * d = d + L := by field_simp
  unfold level logRootDisc
  rw [← hd_def, ← hL_def]
  push_cast
  have one : 1 ≤ (1 + Real.log d) ^ e₀ := one_le_pow₀ (by linarith [Real.log_nonneg hd1])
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

theorem one_le_slopeExp {n : ℕ} (hn : 0 < n) : 1 ≤ slopeExp n :=
  Nat.mul_pos (by omega) (pow_pos (by unfold E.LiftsS.linearOrder; omega) 2)

variable (slope : SlopeLaws)
include slope

theorem calcOneBelow_calculusFactor {n a : ℕ} (hn : 0 < n) (hna : n ≤ a) :
    HoldsBelow (fun F _ _ ι κ _ _ => CalcOne F ι κ) (slopeExp n) n a (calculusFactor n a) :=
  have sq : ∀ {b c : ℕ}, n ≤ b → n ≤ (c + 1) * b ^ 2 := fun h =>
    h.trans ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have h₃ : n ≤ 3 * a := by omega
  calcOneBelow (one_le_slopeExp hn) balancedElement hn hna
    (calcBalancedBelow (one_le_slopeExp hn) smallRemainder hn h₃
      (BlockC.Gridded.Over.calcAdicBelow hn (sq h₃) (machineBelow slope (sq (sq h₃)))))

theorem formPolylogAt_formFactor {q : ℕ} (hq : 3 ≤ q) (t : ℕ) :
    FormPolylogAt q (1 / (t + 1)) (slopeExp (formOrder q t)) (formFactor q t) :=
  formPolylogAt (one_le_slopeExp (Nat.succ_pos _)) (Form.Data.formDataExists balancedElement smallRemainder)
    _ _ _ _ q t hq (rootCertificateWith_holds q)
    (calcOneBelow_calculusFactor slope (Nat.succ_pos _) (le_max_right _ _))

theorem polylogAt_abcFactor (t : ℕ) : PolylogAt (1 / (t + 1)) (abcExp t) (abcFactor t) :=
  polylogAt_of_form (formPolylogAt_formFactor slope le_rfl (t + 1))

theorem allDegreesWith_allDegreesConst : AllDegreesWith allDegreesConst := fun t _ F _ _ _ x h0 h1 =>
  (polylogAt_abcFactor slope t F x h0 h1).trans (add_le_add le_rfl (level_le _ _ F))

end AbcNumberFields.DegreeFree.Two
