/- Reading edition
Bounds sums of coefficient houses for the defining relations using matrix entries and
integer heights, and compares the resulting constants with the global weight budget.
-/

import P.ExplicitBounds.A.ArithmeticAuxiliaryDataRequirements
import P.ExplicitBounds.P.PolynomialCoefficientHouseBounds

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField ArithmeticCore MvPolynomial WeightBudget

section Field
variable {F : Type} [Field F] [NumberField F]

namespace WeightBudget
variable {σ : Type}

theorem coeff_house_sum_mul_le {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : coeffHouseSum p ≤ a)
    (hq : coeffHouseSum q ≤ b) : coeffHouseSum (p * q) ≤ a * b :=
  (coeffHouseSum_mul_le p q).trans (mul_le_mul hp hq (coeffHouseSum_nonneg q)
      ((coeffHouseSum_nonneg p).trans hp))

theorem coeff_house_sum_add_le {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : coeffHouseSum p ≤ a)
    (hq : coeffHouseSum q ≤ b) : coeffHouseSum (p + q) ≤ a + b :=
  (coeffHouseSum_add_le p q).trans (add_le_add hp hq)

theorem coeff_house_sum_sub_le {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : coeffHouseSum p ≤ a)
    (hq : coeffHouseSum q ≤ b) : coeffHouseSum (p - q) ≤ a + b :=
  (coeffHouseSum_sub_le p q).trans (add_le_add hp hq)

theorem coeff_house_sum_pow_le {p : MvPolynomial σ (𝓞 F)} {a : ℝ} (hp : coeffHouseSum p ≤ a) (n : ℕ) :
    coeffHouseSum (p ^ n) ≤ a ^ n :=
  (coeffHouseSum_pow_le p n).trans (pow_le_pow_left₀ (coeffHouseSum_nonneg p) hp n)

theorem coeff_house_sum_X_pow_le_one (v : σ) (n : ℕ) : coeffHouseSum ((X v : MvPolynomial σ (𝓞 F)) ^ n) ≤ 1 :=
  (coeff_house_sum_pow_le (coeffHouseSum_X_le v) n).trans (by rw [one_pow])

theorem coeff_house_sum_int_le_exp_height (M : ℤ) : coeffHouseSum (C (M : 𝓞 F) : MvPolynomial σ (𝓞 F)) ≤
    Real.exp (ArithmeticCore.integerLogHeight M) := by
  rw [coeffHouseSum_C]
  exact house_intCast_le_exp_integerLogHeight M

end WeightBudget

theorem entry_house_le_matrix_house {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i j : Fin N) :
    house ((B f i j : 𝓞 F) : F) ≤ matrixFamilyHouse B := by
  unfold matrixFamilyHouse
  refine le_max_of_le_right ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove f
    (le_ciSup_of_le (Set.finite_range _).bddAbove i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Set.finite_range _).bddAbove j))

theorem one_le_matrix_house {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : 1 ≤ matrixFamilyHouse B :=
  le_max_left _ _

variable {N q d : ℕ}

private theorem row_presentation_house_sum_le (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i : Fin N) (b : Fin (N - 1)) :
    coeffHouseSum (matrixRowLinearForm (𝓞 F) B f i b : MvPolynomial (PresentationVariable N q d) (𝓞 F)) ≤ N * matrixFamilyHouse B := by
  unfold matrixRowLinearForm
  refine (coeffHouseSum_sum_le _ _).trans ?_
  calc ∑ j : Fin N, coeffHouseSum (C (B f i j) * X (PresentationVariable.y b j) : MvPolynomial (PresentationVariable N q d) (𝓞 F))
      ≤ ∑ _j : Fin N, matrixFamilyHouse B * 1 := Finset.sum_le_sum fun j _ =>
        WeightBudget.coeff_house_sum_mul_le
            (by rw [coeffHouseSum_C]; exact entry_house_le_matrix_house B f i j)
          (coeffHouseSum_X_le _)
    _ = N * matrixFamilyHouse B := by simp

private theorem signed_minor_house_sum_le (j : Fin N) :
    coeffHouseSum (signedMaximalMinor2 (𝓞 F) j : MvPolynomial (PresentationVariable N q d) (𝓞 F)) ≤ (N - 1).factorial := by
  unfold signedMaximalMinor2
  have h1 : coeffHouseSum ((-1 : MvPolynomial (PresentationVariable N q d) (𝓞 F)) ^ (j : ℕ)) ≤ 1 :=
    (WeightBudget.coeff_house_sum_pow_le (a := 1)
        (by rw [coeffHouseSum_neg]; exact coeffHouseSum_one_le) _).trans
      (by rw [one_pow])
  have h2 := coeffHouseSum_det_le (Matrix.of fun b i : Fin (N - 1) =>
    (X (PresentationVariable.y b (skipColumn j i)) : MvPolynomial (PresentationVariable N q d) (𝓞 F))) (B := 1)
    (fun b i => by rw [Matrix.of_apply]; exact coeffHouseSum_X_le _)
  rw [one_pow, mul_one, Fintype.card_fin] at h2
  calc _ ≤ 1 * ((N - 1).factorial : ℝ) := WeightBudget.coeff_house_sum_mul_le h1 h2
    _ = _ := one_mul _

private theorem factor_product_house_sum_le_one (G : ℕ) (s : Finset (Fin q)) :
    coeffHouseSum (∏ f ∈ s, poweredRowProduct (𝓞 F) G f : MvPolynomial (PresentationVariable N q d) (𝓞 F)) ≤ 1 :=
  (coeffHouseSum_prod_le _ _).trans <| Finset.prod_le_one₀ (fun _ _ => coeffHouseSum_nonneg _) fun _ _ =>
    (coeffHouseSum_prod_le _ _).trans <| Finset.prod_le_one₀ (fun _ _ => coeffHouseSum_nonneg _) fun _ _ =>
      WeightBudget.coeff_house_sum_X_pow_le_one _ _

private theorem weighted_factor_house_sum_le_one (G : ℕ) (g : Fin q) :
    coeffHouseSum (X (PresentationVariable.A g) * poweredProductExcept (𝓞 F) G g : MvPolynomial (PresentationVariable N q d) (𝓞 F)) ≤ 1 :=
  (WeightBudget.coeff_house_sum_mul_le (coeffHouseSum_X_le _) (factor_product_house_sum_le_one G _)).trans_eq
      (one_mul 1)

def relationHouseBound (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℝ :=
  (N.factorial : ℝ) * ((d : ℝ) + 1) ^ (weightDenominator N q d t + 1) * ((typeCount N q t : ℝ) + 1) * matrixFamilyHouse B *
    Real.exp (ArithmeticCore.integerLogHeight M) ^ (substitutionPower N q t + scalarExponent N q t) *
        Real.exp (ArithmeticCore.integerLogHeight M₀)

theorem relation_coeff_house_sum_le {t : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (matrixIndex : Fin d → Fin q)
    (M M₀ : ℤ) (shiftCoeff2 : ℕ) (hDegLe15 : shiftCoeff2 ≤ d) (j₁ j₂ : Fin N) (x : PresentationEquation N q d) :
    coeffHouseSum (auxiliaryRelations N q d t (𝓞 F) B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x) ≤ 2 * relationHouseBound N q d t B M M₀ := by
  have hH : 1 ≤ matrixFamilyHouse B := one_le_matrix_house B
  have hOneLeExpHeightM : 1 ≤ Real.exp (ArithmeticCore.integerLogHeight M) :=
      Real.one_le_exp (SubspaceTheorem2.WeightBudget.integer_log_height_nonneg2 M)
  have hOneLeExpHeightMZero : 1 ≤ Real.exp (ArithmeticCore.integerLogHeight M₀) :=
      Real.one_le_exp (SubspaceTheorem2.WeightBudget.integer_log_height_nonneg2 M₀)
  have hOneLeFactorial : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have hNLeFactorial : (N : ℝ) ≤ N.factorial := by exact_mod_cast Nat.self_le_factorial N
  have hTwoLeFactorial : (2 : ℝ) ≤ N.factorial := le_trans (by exact_mod_cast hN) hNLeFactorial
  have hPredFactorialLe : ((N - 1).factorial : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hD1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ (weightDenominator N q d t + 1) := one_le_pow₀ (by linarith)
  have hdPowLeSuccPow : (d : ℝ) ^ (weightDenominator N q d t) ≤ ((d : ℝ) + 1) ^ (weightDenominator N q d t + 1) :=
    (pow_le_pow_left₀ hdNonneg (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
  have hSuccLeSuccPow : (shiftCoeff2 : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ (weightDenominator N q d t + 1) :=
    (by have : (shiftCoeff2 : ℝ) ≤ d := by exact_mod_cast hDegLe15
        linarith : (shiftCoeff2 : ℝ) + 1 ≤ d + 1).trans (le_self_pow₀ (by linarith) (by omega))
  have hqLeKappa : q ≤ typeCount N q t := Nat.le_mul_of_pos_right q (by omega)
  have hKappaNonneg : (0 : ℝ) ≤ typeCount N q t := Nat.cast_nonneg _
  have hOneLeKappaSucc : (1 : ℝ) ≤ (typeCount N q t : ℝ) + 1 := by linarith
  have hMr : Real.exp (ArithmeticCore.integerLogHeight M) ^ (substitutionPower N q t) ≤ Real.exp
      (ArithmeticCore.integerLogHeight M) ^ (substitutionPower N q t + scalarExponent N q t) :=
    pow_le_pow_right₀ hOneLeExpHeightM (Nat.le_add_right _ _)
  have hMg : Real.exp (ArithmeticCore.integerLogHeight M) ^ (scalarExponent N q t) ≤ Real.exp
      (ArithmeticCore.integerLogHeight M) ^ (substitutionPower N q t + scalarExponent N q t) :=
    pow_le_pow_right₀ hOneLeExpHeightM (Nat.le_add_left _ _)
  have hM1 : 1 ≤ Real.exp (ArithmeticCore.integerLogHeight M) ^ (substitutionPower N q t + scalarExponent N q t) :=
      one_le_pow₀ hOneLeExpHeightM
  have hP : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ a₄ → 0 ≤ a₅ → 0 ≤ a₆ →
      a₁ ≤ N.factorial → a₂ ≤ ((d : ℝ) + 1) ^ (weightDenominator N q d t + 1) → a₃ ≤ (typeCount N q t : ℝ) + 1 →
      a₄ ≤ matrixFamilyHouse B → a₅ ≤ Real.exp (ArithmeticCore.integerLogHeight M) ^ (substitutionPower N q t +
          scalarExponent N q t) → a₆ ≤
          Real.exp (ArithmeticCore.integerLogHeight M₀) →
      a₁ * a₂ * a₃ * a₄ * a₅ * a₆ ≤ relationHouseBound N q d t B M M₀ := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ h₁ h₂ h₃ h₄ h₅ h₆ k₁ k₂ k₃ k₄ kFive kSix
    unfold relationHouseBound
    gcongr
  have hP1 : 1 ≤ relationHouseBound N q d t B M M₀ := by
    simpa using hP 1 1 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one
        zero_le_one
      hOneLeFactorial hD1 hOneLeKappaSucc hH hM1 hOneLeExpHeightMZero
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · show coeffHouseSum (X (PresentationVariable.n ρ i b) - X (PresentationVariable.scalarMultiplierVar ρ) *
      matrixRowLinearForm (𝓞 F) B (matrixIndex ρ) i b :
        MvPolynomial (PresentationVariable N q d) (𝓞 F)) ≤ _
    have hb := WeightBudget.coeff_house_sum_sub_le (coeffHouseSum_X_le (F := F) (PresentationVariable.n ρ i b :
        PresentationVariable N q d))
      (WeightBudget.coeff_house_sum_mul_le (coeffHouseSum_X_le (F := F) (PresentationVariable.scalarMultiplierVar ρ : PresentationVariable N q d))
        (row_presentation_house_sum_le (d := d) B (matrixIndex ρ) i b))
    have := hP N 1 1 (matrixFamilyHouse B) 1 1 (Nat.cast_nonneg _) zero_le_one zero_le_one
        (by linarith) zero_le_one
      zero_le_one hNLeFactorial hD1 hOneLeKappaSucc le_rfl hM1 hOneLeExpHeightMZero
    exact hb.trans (by nlinarith)
  · show coeffHouseSum (X (PresentationVariable.n' ρ) - X (PresentationVariable.scalarMultiplierVar ρ) *
      X PresentationVariable.firstSingleton : MvPolynomial (PresentationVariable N q d) (𝓞 F)) ≤ _
    have hb := WeightBudget.coeff_house_sum_sub_le (coeffHouseSum_X_le (F := F) (PresentationVariable.n' ρ : PresentationVariable N q d))
      (WeightBudget.coeff_house_sum_mul_le (coeffHouseSum_X_le (F := F) (PresentationVariable.scalarMultiplierVar ρ : PresentationVariable N q d))
        (coeffHouseSum_X_le (F := F) (PresentationVariable.firstSingleton : PresentationVariable N q d)))
    exact hb.trans (by nlinarith)
  · fin_cases k
    · show coeffHouseSum (X PresentationVariable.energy - (∑ ρ : Fin d,
        X (PresentationVariable.scalarMultiplierVar ρ)) ^ weightDenominator N q d t * X PresentationVariable.firstSingleton :
          MvPolynomial (PresentationVariable N q d) (𝓞 F)) ≤ _
      have hs : coeffHouseSum (∑ ρ : Fin d, X (PresentationVariable.scalarMultiplierVar ρ) : MvPolynomial (PresentationVariable N q d) (𝓞 F)) ≤ d :=
        (coeffHouseSum_sum_le _ _).trans ((Finset.sum_le_sum fun ρ _ => coeffHouseSum_X_le _).trans
            (by simp))
      have hb := WeightBudget.coeff_house_sum_sub_le (coeffHouseSum_X_le (F := F) (PresentationVariable.energy :
          PresentationVariable N q d))
        (WeightBudget.coeff_house_sum_mul_le (WeightBudget.coeff_house_sum_pow_le hs (weightDenominator N q d t))
          (coeffHouseSum_X_le (F := F) (PresentationVariable.firstSingleton : PresentationVariable N q d)))
      have := hP 1 ((d : ℝ) ^ weightDenominator N q d t) 1 1 1 1 zero_le_one
          (pow_nonneg hdNonneg _) zero_le_one zero_le_one
        zero_le_one zero_le_one hOneLeFactorial hdPowLeSuccPow hOneLeKappaSucc hH hM1 hOneLeExpHeightMZero
      exact hb.trans (by nlinarith)
    · show coeffHouseSum (X PresentationVariable.squareInterp - X PresentationVariable.energy * ∏ f : Fin q,
        poweredRowProduct (𝓞 F) (complementProductExponent N q t) f :
        MvPolynomial (PresentationVariable N q d) (𝓞 F)) ≤ _
      have hp := factor_product_house_sum_le_one (F := F) (N := N) (q := q) (d := d) (complementProductExponent N q t) Finset.univ
      have hb := WeightBudget.coeff_house_sum_sub_le (coeffHouseSum_X_le (F := F) (PresentationVariable.squareInterp :
          PresentationVariable N q d))
        (WeightBudget.coeff_house_sum_mul_le (coeffHouseSum_X_le (F := F) (PresentationVariable.energy : PresentationVariable N q d)) hp)
      exact hb.trans (by nlinarith)
  · show coeffHouseSum (C (M : 𝓞 F) ^ substitutionPower N q t * matrixRowLinearForm (𝓞 F) B g i b -
      X (PresentationVariable.u g i) ^ substitutionPower N q t * X (PresentationVariable.y' g i b) :
          MvPolynomial (PresentationVariable N q d) (𝓞 F)) ≤ _
    have hb := WeightBudget.coeff_house_sum_sub_le
      (WeightBudget.coeff_house_sum_mul_le (WeightBudget.coeff_house_sum_pow_le
        (WeightBudget.coeff_house_sum_int_le_exp_height (σ := PresentationVariable N q d) M) (substitutionPower N q t))
        (row_presentation_house_sum_le (d := d) B g i b))
      (WeightBudget.coeff_house_sum_mul_le
        (WeightBudget.coeff_house_sum_X_pow_le_one (F := F) (PresentationVariable.u g i : PresentationVariable N q d)
            (substitutionPower N q t))
        (coeffHouseSum_X_le (F := F) (PresentationVariable.y' g i b : PresentationVariable N q d)))
    have := hP N 1 1 (matrixFamilyHouse B) (Real.exp (ArithmeticCore.integerLogHeight M) ^ substitutionPower N q t) 1
        (Nat.cast_nonneg _) zero_le_one zero_le_one
      (by linarith) (pow_nonneg (Real.exp_pos _).le _) zero_le_one hNLeFactorial hD1 hOneLeKappaSucc le_rfl hMr hOneLeExpHeightMZero
    have e : Real.exp (ArithmeticCore.integerLogHeight M) ^ substitutionPower N q t * (N * matrixFamilyHouse B) =
        (N : ℝ) * 1 * 1 * matrixFamilyHouse B * Real.exp (ArithmeticCore.integerLogHeight M) ^ substitutionPower N q t * 1 := by ring
    exact hb.trans (by rw [e]; nlinarith)
  · fin_cases k
    · show coeffHouseSum ((∑ g : Fin q, X (PresentationVariable.A g) * poweredProductExcept (𝓞 F) (complementProductExponent N q t) g) -
        C (M : 𝓞 F) ^ scalarExponent N q t : MvPolynomial (PresentationVariable N q d) (𝓞 F)) ≤ _
      have hs : coeffHouseSum (∑ g : Fin q, X (PresentationVariable.A g) * poweredProductExcept (𝓞 F) (complementProductExponent N q t) g :
          MvPolynomial (PresentationVariable N q d) (𝓞 F)) ≤ typeCount N q t :=
        (coeffHouseSum_sum_le _ _).trans ((Finset.sum_le_sum fun g _ =>
            weighted_factor_house_sum_le_one _ _).trans
          (by simpa using hqLeKappa))
      have hb := WeightBudget.coeff_house_sum_sub_le hs (WeightBudget.coeff_house_sum_pow_le
        (WeightBudget.coeff_house_sum_int_le_exp_height (σ := PresentationVariable N q d) M) (scalarExponent N q t))
      have h1 := hP 1 1 (typeCount N q t) 1 1 1 zero_le_one zero_le_one hKappaNonneg zero_le_one zero_le_one
          zero_le_one
        hOneLeFactorial hD1 (by linarith) hH hM1 hOneLeExpHeightMZero
      have h2 := hP 1 1 1 1 (Real.exp (ArithmeticCore.integerLogHeight M) ^ scalarExponent N q t) 1 zero_le_one zero_le_one zero_le_one
          zero_le_one
        (pow_nonneg (Real.exp_pos _).le _) zero_le_one hOneLeFactorial hD1 hOneLeKappaSucc hH hMg hOneLeExpHeightMZero
      exact hb.trans (by nlinarith)
    · show coeffHouseSum (C (M₀ : 𝓞 F) * signedMaximalMinor2 (𝓞 F) j₁ - X PresentationVariable.g * X PresentationVariable.a :
          MvPolynomial (PresentationVariable N q d) (𝓞 F)) ≤ _
      have hb := WeightBudget.coeff_house_sum_sub_le
        (WeightBudget.coeff_house_sum_mul_le (WeightBudget.coeff_house_sum_int_le_exp_height (σ := PresentationVariable N q d) M₀)
          (signed_minor_house_sum_le (F := F) (q := q) (d := d) j₁))
        (WeightBudget.coeff_house_sum_mul_le (coeffHouseSum_X_le (F := F) (PresentationVariable.g : PresentationVariable N q d))
          (coeffHouseSum_X_le (F := F) (PresentationVariable.a : PresentationVariable N q d)))
      have := hP ((N - 1).factorial) 1 1 1 1 (Real.exp (ArithmeticCore.integerLogHeight M₀))
          (Nat.cast_nonneg _) zero_le_one zero_le_one
        zero_le_one zero_le_one (Real.exp_pos _).le hPredFactorialLe hD1 hOneLeKappaSucc hH hM1 le_rfl
      exact hb.trans (by nlinarith)
    · show coeffHouseSum (C (M₀ : 𝓞 F) * (signedMaximalMinor2 (𝓞 F) j₂ + C (shiftCoeff2 : 𝓞 F) * signedMaximalMinor2 (𝓞 F) j₁) -
        X PresentationVariable.g * X PresentationVariable.fifthSingleton : MvPolynomial (PresentationVariable N q d) (𝓞 F)) ≤ _
      have hx := WeightBudget.coeff_house_sum_add_le (signed_minor_house_sum_le (F := F) (q := q) (d := d)
          j₂)
        (WeightBudget.coeff_house_sum_mul_le (p := (C (shiftCoeff2 : 𝓞 F) : MvPolynomial (PresentationVariable N q d) (𝓞 F)))
            (a := (shiftCoeff2 : ℝ))
          (by rw [coeffHouseSum_C]; exact house_nat_cast_le (F := F) shiftCoeff2)
          (signed_minor_house_sum_le (F := F) (q := q) (d := d) j₁))
      have hb := WeightBudget.coeff_house_sum_sub_le
        (WeightBudget.coeff_house_sum_mul_le (WeightBudget.coeff_house_sum_int_le_exp_height (σ := PresentationVariable N q d) M₀) hx)
        (WeightBudget.coeff_house_sum_mul_le (coeffHouseSum_X_le (F := F) (PresentationVariable.g : PresentationVariable N q d))
          (coeffHouseSum_X_le (F := F) (PresentationVariable.fifthSingleton : PresentationVariable N q d)))
      have := hP ((N - 1).factorial) ((shiftCoeff2 : ℝ) + 1) 1 1 1 (Real.exp (ArithmeticCore.integerLogHeight M₀))
          (Nat.cast_nonneg _)
        (by positivity) zero_le_one zero_le_one zero_le_one
              (Real.exp_pos _).le hPredFactorialLe hSuccLeSuccPow hOneLeKappaSucc hH hM1 le_rfl
      have e : Real.exp (ArithmeticCore.integerLogHeight M₀) * (((N - 1).factorial : ℝ) + (shiftCoeff2 : ℝ) * (N - 1).factorial) =
          ((N - 1).factorial : ℝ) * ((shiftCoeff2 : ℝ) + 1) * 1 * 1 * 1 * Real.exp (ArithmeticCore.integerLogHeight M₀) := by ring
      exact hb.trans (by rw [e]; nlinarith)
    · show coeffHouseSum (X PresentationVariable.seventhSingleton * X PresentationVariable.a +
        X PresentationVariable.eighthSingleton * X PresentationVariable.fifthSingleton - C (M₀ : 𝓞 F) :
          MvPolynomial (PresentationVariable N q d) (𝓞 F)) ≤ _
      have hb := WeightBudget.coeff_house_sum_sub_le (WeightBudget.coeff_house_sum_add_le
          (WeightBudget.coeff_house_sum_mul_le (coeffHouseSum_X_le (F := F) (PresentationVariable.seventhSingleton :
              PresentationVariable N q d))
            (coeffHouseSum_X_le (F := F) (PresentationVariable.a : PresentationVariable N q d)))
          (WeightBudget.coeff_house_sum_mul_le (coeffHouseSum_X_le (F := F) (PresentationVariable.eighthSingleton :
              PresentationVariable N q d))
            (coeffHouseSum_X_le (F := F) (PresentationVariable.fifthSingleton : PresentationVariable N q d))))
        (WeightBudget.coeff_house_sum_int_le_exp_height (σ := PresentationVariable N q d) M₀)
      have := hP 2 1 1 1 1 (Real.exp (ArithmeticCore.integerLogHeight M₀)) zero_le_two zero_le_one zero_le_one zero_le_one
          zero_le_one
        (Real.exp_pos _).le hTwoLeFactorial hD1 hOneLeKappaSucc hH hM1 le_rfl
      exact hb.trans (by nlinarith)

theorem twice_relation_house_bound_le_exp {t : ℕ} (hN : 1 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) :
    2 * relationHouseBound N q d t B M M₀ ≤ Real.exp (1 + (N : ℝ) * N + ((weightDenominator N q d t + 1 : ℕ) : ℝ) * d +
      (((importedKappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * substitutionPower N q t) + Real.log (matrixFamilyHouse B) +
      ((substitutionPower N q t + scalarExponent N q t : ℕ) : ℝ) * ArithmeticCore.integerLogHeight M +
          ArithmeticCore.integerLogHeight M₀) := by
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  have hFactorialLeExpSq : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
      _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm
  have hD : ((d : ℝ) + 1) ^ (weightDenominator N q d t + 1) ≤ Real.exp (((weightDenominator N q d t + 1 : ℕ) : ℝ) * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (d : ℝ)]) _
  have hT : (typeCount N q t : ℝ) + 1 ≤ Real.exp (((importedKappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * substitutionPower N q t) := by
    have hq : typeCount N q t + 1 ≤ 2 ^ importedKappa6 N q :=
      lt_of_le_of_lt (Nat.mul_le_mul_right N (by omega)) (Nat.lt_pow_succ_log_self (by norm_num) _)
    refine le_trans ?_ (Real.exp_le_exp.2 (le_add_of_nonneg_right (by positivity)))
    rw [Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast hq) (pow_le_pow_left₀ (by norm_num) e2 _)
  have hH : matrixFamilyHouse B ≤ Real.exp (Real.log (matrixFamilyHouse B)) :=
    (Real.exp_log (lt_of_lt_of_le one_pos (one_le_matrix_house B))).ge
  have hBValueNonneg : 0 ≤ matrixFamilyHouse B := le_trans zero_le_one (one_le_matrix_house B)
  have hMk : Real.exp (ArithmeticCore.integerLogHeight M) ^ (substitutionPower N q t + scalarExponent N q t) =
      Real.exp (((substitutionPower N q t + scalarExponent N q t : ℕ) : ℝ) * ArithmeticCore.integerLogHeight M) :=
          (Real.exp_nat_mul _ _).symm
  unfold relationHouseBound
  rw [hMk]
  calc 2 * ((N.factorial : ℝ) * ((d : ℝ) + 1) ^ (weightDenominator N q d t + 1) * ((typeCount N q t : ℝ) +
        1) * matrixFamilyHouse B *
        Real.exp (((substitutionPower N q t + scalarExponent N q t : ℕ) : ℝ) * ArithmeticCore.integerLogHeight M) *
            Real.exp (ArithmeticCore.integerLogHeight M₀))
      ≤ Real.exp 1 * (Real.exp ((N : ℝ) * N) * Real.exp (((weightDenominator N q d t + 1 : ℕ) : ℝ) * d) *
        Real.exp (((importedKappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * substitutionPower N q t) * Real.exp
            (Real.log (matrixFamilyHouse B)) *
        Real.exp (((substitutionPower N q t + scalarExponent N q t : ℕ) : ℝ) * ArithmeticCore.integerLogHeight M) *
            Real.exp (ArithmeticCore.integerLogHeight M₀)) := by
        gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

def weightBudgetBase (N q d t u : ℕ) : ℕ :=
  N + q + d + t + u + wittOrder N q t + substitutionPower N q t + importedKappa11 N q d t + initialExponent N q d t +
      weightDenominator N q d t + scalarExponent N q t +
    baseWeightBound N q d t + stageIncrement N q d t + stageOverhead N q d t u + stageCost2 N q d t u (d +
        1) + stageExponent3 N q d t u (d + 1) +
    defaultVariableWeight N q d t + typeCount N q t + 10

theorem weight_budget_eq_base_pow_eight (N q d t u : ℕ) : complexityBound N q d t u = weightBudgetBase N q d t u ^ 8 := rfl

theorem weight_budget_base_bounds (N q d t u : ℕ) :
    N ≤ weightBudgetBase N q d t u ∧ q ≤ weightBudgetBase N q d t u ∧ d ≤ weightBudgetBase N q d t u ∧ importedKappa11 N q d t ≤
        weightBudgetBase N q d t u ∧
      weightDenominator N q d t ≤ weightBudgetBase N q d t u ∧ defaultVariableWeight N q d t ≤ weightBudgetBase N q d t u ∧
          10 ≤ weightBudgetBase N q d t u := by
  unfold weightBudgetBase
  omega

theorem twenty_base_pow_four_le_budget (N q d t u : ℕ) : 20 * weightBudgetBase N q d t u ^ 4 ≤ complexityBound N q d t u := by
  rw [weight_budget_eq_base_pow_eight]
  have h := (weight_budget_base_bounds N q d t u).2.2.2.2.2.2
  have h4 : 10 ^ 4 ≤ weightBudgetBase N q d t u ^ 4 := Nat.pow_le_pow_left h 4
  calc 20 * weightBudgetBase N q d t u ^ 4 ≤ weightBudgetBase N q d t u ^ 4 * weightBudgetBase N q d t u ^ 4 :=
        Nat.mul_le_mul_right _ (by omega)
    _ = weightBudgetBase N q d t u ^ 8 := by ring

end Field
end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
