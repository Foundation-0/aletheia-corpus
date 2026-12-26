/- Reading edition
Bounds coefficient houses of products of powered linear factors and their multiplication
matrices, then derives a score comparison for generated expansion spaces.
-/

module
public import P.AuxiliaryBounds.E.ExpansionHeightCostEstimates
public import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension
public import P.AuxiliaryBounds.T.TraceDualBasisCoordinateBounds
public import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts
public import P.Auxiliary.S.SectionFiltrationFromData
public import P.Auxiliary.G.GradedShiftSpanSaturation
public import P.Auxiliary.G.GradedProductCompatibility

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field.ReductionErrorBounds.ExpansionHeightCosts
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

namespace IntegralRowProducts

variable {L : Type} [Field L] [NumberField L]

theorem house_zero : NumberField.house (0 : L) = 0 := by
  simpa using NumberField.house_intCast (K := L) (0 : ℤ)

theorem house_coeff_mul_linear_le (p : (𝓞 L)[X]) (a b : 𝓞 L) {B H : ℝ}
    (hB : ∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) (ha : NumberField.house ((a : 𝓞 L) : L) ≤ H)
    (hb : NumberField.house ((b : 𝓞 L) : L) ≤ H) (i : ℕ) :
    NumberField.house (((p * (C a * X + C b)).coeff i : 𝓞 L) : L) ≤ 2 * H * B := by
  have hB0 : 0 ≤ B := le_trans (NumberField.house_nonneg _) (hB 0)
  have hHNonneg : 0 ≤ H := le_trans (NumberField.house_nonneg _) ha
  have hsplit : p * (C a * X + C b) = C a * (p * X) + C b * p := by ring
  rw [hsplit, coeff_add, coeff_C_mul, coeff_C_mul]
  have hHouseMulCoeffLe : NumberField.house (((b * p.coeff i : 𝓞 L)) : L) ≤ H * B := by
    push_cast
    exact (NumberField.house_mul_le _ _).trans (mul_le_mul hb (hB i) (NumberField.house_nonneg _) hHNonneg)
  cases i with
  | zero =>
    rw [coeff_mul_X_zero, mul_zero, zero_add]
    nlinarith
  | succ n =>
    rw [coeff_mul_X]
    have hap : NumberField.house (((a * p.coeff n : 𝓞 L)) : L) ≤ H * B := by
      push_cast
      exact (NumberField.house_mul_le _ _).trans (mul_le_mul ha (hB n) (NumberField.house_nonneg _) hHNonneg)
    have : NumberField.house (((a * p.coeff n + b * p.coeff (n + 1) : 𝓞 L)) : L) ≤
        NumberField.house (((a * p.coeff n : 𝓞 L)) : L) + NumberField.house (((b * p.coeff (n + 1) : 𝓞 L)) : L) := by
      push_cast
      exact NumberField.house_add_le _ _
    linarith

theorem house_coeff_mul_linear_pow_le (a b : 𝓞 L) {H : ℝ} (ha : NumberField.house ((a : 𝓞 L) : L) ≤ H)
    (hb : NumberField.house ((b : 𝓞 L) : L) ≤ H) (m : ℕ) :
    ∀ (p : (𝓞 L)[X]) {B : ℝ}, (∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) →
      ∀ i, NumberField.house (((p * (C a * X + C b) ^ m).coeff i : 𝓞 L) : L) ≤ (2 * H) ^ m * B := by
  induction m with
  | zero => intro p B hB i; simpa using hB i
  | succ m ih =>
    intro p B hB i
    rw [pow_succ, ← mul_assoc]
    have := house_coeff_mul_linear_le (p * (C a * X + C b) ^ m) a b (ih p hB) ha hb i
    calc _ ≤ 2 * H * ((2 * H) ^ m * B) := this
      _ = (2 * H) ^ (m + 1) * B := by ring

theorem house_coeff_mul_prod_linear_pow_le {ι : Type} [DecidableEq ι] (a b : ι → 𝓞 L) (m : ι → ℕ) {H : ℝ}
    (ha : ∀ v, NumberField.house ((a v : 𝓞 L) : L) ≤ H) (hb : ∀ v, NumberField.house ((b v : 𝓞 L) : L) ≤ H)
    (s : Finset ι) :
    ∀ (p : (𝓞 L)[X]) {B : ℝ}, (∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) →
      ∀ i, NumberField.house (((p * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v).coeff i : 𝓞 L) : L) ≤
        (2 * H) ^ (∑ v ∈ s, m v) * B := by
  induction s using Finset.induction_on with
  | empty => intro p B hB i; simpa using hB i
  | insert w s hw ih =>
    intro p B hB i
    rw [Finset.prod_insert hw, Finset.sum_insert hw]
    have hMulProductEq : p * ((C (a w) * X + C (b w)) ^ m w * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v) =
        (p * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v) * (C (a w) * X + C (b w)) ^ m w := by ring
    rw [hMulProductEq]
    have := house_coeff_mul_linear_pow_le (a w) (b w) (ha w) (hb w) (m w) _ (ih p hB) i
    calc _ ≤ (2 * H) ^ m w * ((2 * H) ^ (∑ v ∈ s, m v) * B) := this
      _ = (2 * H) ^ (m w + ∑ v ∈ s, m v) * B := by ring

def integralRowProduct {k : ℕ} (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) : (𝓞 L)[X] :=
  ∏ v, LocalModels.linearForm (mappedLift v) 0 ^ (2 * R v)

theorem house_coeff_integral_row_product_le {k : ℕ} (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) {H : ℝ}
    (hg : ∀ v i j, NumberField.house ((mappedLift v i j : 𝓞 L) : L) ≤ H) (i : ℕ) :
    NumberField.house (((integralRowProduct mappedLift R).coeff i : 𝓞 L) : L) ≤ (2 * H) ^ (2 * ∑ v, R v) := by
  have h1 : ∀ j, NumberField.house ((((1 : (𝓞 L)[X]).coeff j : 𝓞 L)) : L) ≤ 1 := by
    intro j
    rw [coeff_one]
    split_ifs
    · simpa using (NumberField.house_intCast (K := L) (1 : ℤ)).le
    · simp [house_zero]
  have := house_coeff_mul_prod_linear_pow_le (fun v => mappedLift v 0 0) (fun v => mappedLift v 0 1) (fun v => 2 * R v)
    (fun v => hg v 0 0) (fun v => hg v 0 1) Finset.univ 1 h1 i
  rw [one_mul, mul_one, ← Finset.mul_sum] at this
  simpa [integralRowProduct, LocalModels.linearForm] using this

theorem house_row_product_mult_matrix_le {k : ℕ} (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) {H : ℝ}
    (hH : 1 ≤ H) (hg : ∀ v i j, NumberField.house ((mappedLift v i j : 𝓞 L) : L) ≤ H) (e e' : ℕ) (r : Fin e')
    (j : Fin e) :
    NumberField.house (((LocalModels.multMatrix (integralRowProduct mappedLift R) e e' r j : 𝓞 L)) : L) ≤ (2 * H) ^ (2 * ∑ v, R v) := by
  simp only [LocalModels.multMatrix, coeff_mul_X_pow']
  split_ifs
  · exact house_coeff_integral_row_product_le mappedLift R hg _
  · have : (0 : ℝ) ≤ (2 * H) ^ (2 * ∑ v, R v) := by positivity
    simpa [house_zero] using this

end IntegralRowProducts

namespace IntegralRowProducts

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem generated_sections6 {k : ℕ} (E : h.ExpansionData k) (e : ℕ) : h.W.Generated (E.sectionSubmodule e) := by
  unfold LocalModels.Data2.sectionSubmodule
  exact LocalModels.Determinant2.generated_iInf fun v =>
    SubmoduleModel.Generated.map _ (LocalModels.FiltrationTheory2.generated_sigma_tensor2 fun _ => (E.fin v).2 _)

theorem generated_shift_span {k : ℕ} (E : h.ExpansionData k) (e e' : ℕ) : h.W.Generated (E.shiftSpan e e') := by
  unfold LocalModels.Data2.shiftSpan
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.sup_induction (SubmoduleModel.Generated.bot _) (fun _ h1 _ h2 => SubmoduleModel.Generated.sup h1 h2) ?_
  intro i _
  exact SubmoduleModel.Generated.map _ (generated_sections6 h E e)

theorem mult_matrix_eq_to_f_mult_matrix {k : ℕ} (E : h.ExpansionData k) (e e' : ℕ) :
    LocalModels.multMatrix E.productPolynomial_mul e e' = toF (LocalModels.multMatrix (integralRowProduct E.mappedLift E.R) e e') := by
  show _ = (LocalModels.multMatrix (integralRowProduct E.mappedLift E.R) e e').map (algebraMap (𝓞 L) L)
  rw [LocalModels.map_multMatrix]
  congr 1
  simp only [LocalModels.Data2.productPolynomial_mul, integralRowProduct, Polynomial.map_prod, Polynomial.map_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [E.cast v]
  simp [LocalModels.linearForm, toF, Matrix.map_apply]

end IntegralRowProducts

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

open IntegralRowProducts in
theorem exists_score_bound_by_shift_span : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ExpansionData k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.degree2 →
    -h.normalizedDegreeScore (E.shiftPreimageFamily e e) ≤ -h.normalizedDegreeScore (E.shiftSpan e (e + 2 * E.degree2)) + scaledExpansionCost h c E 1 := by
  obtain ⟨regConstant, hOneLeRegConstant, hreg⟩ := TraceBounds2.exists_coord_matrix_entry_bound h
  have hLogConstNonneg : 0 ≤ Real.log regConstant := Real.log_nonneg hOneLeRegConstant
  have hLogCardNonneg : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨4 * Real.log regConstant + 158 + 30 * Real.log (Fintype.card h.D), by positivity, ?_⟩
  intro k E e he1 hEUpper
  have hF : E.shiftPreimageFamily e e =
      (E.shiftSpan e (e + 2 * E.degree2)).comap2 (toF (LocalModels.multMatrix (integralRowProduct E.mappedLift E.R) e (e + 2 * E.degree2))) := by
    rw [← mult_matrix_eq_to_f_mult_matrix h E]
    simp only [LocalModels.Data2.shiftPreimageFamily, min_eq_left (by omega : e ≤ 2 * E.degree2 + 1)]
  have hOneLeH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hTotalRadiusEq : E.degree2 = ∑ v, E.R v := rfl
  have hEntryHouseBound : ∀ i j, NumberField.house
      (((LocalModels.multMatrix (integralRowProduct E.mappedLift E.R) e (e + 2 * E.degree2)) i j : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ (2 * E.degree2) := by
    intro i j
    have := house_row_product_mult_matrix_le E.mappedLift E.R hOneLeH (fun v a b => E.bound v a b) e _ i j
    rwa [← hTotalRadiusEq] at this
  have hOneLeHouseBound : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (2 * E.degree2) := one_le_pow₀ (by linarith)
  have hN : 1 ≤ regConstant * (2 * (E.H : ℝ)) ^ (2 * E.degree2) := by nlinarith
  have key := h.toExt.score_comap_lower_bound (E.shiftSpan e (e + 2 * E.degree2)) (generated_shift_span h E e _)
    (LocalModels.multMatrix (integralRowProduct E.mappedLift E.R) e (e + 2 * E.degree2)) hN (hreg _ _ hEntryHouseBound)
  rw [← hF] at key
  simp only [Fintype.card_fin] at key
  push_cast at key
  have hM : ((e : ℝ) + 2 * (E.degree2 : ℝ)) * Real.log (regConstant * (2 * (E.H : ℝ)) ^ (2 * E.degree2)) +
      3 * sizeLogCost (e + 2 * (e + 2 * E.degree2)) +
      3 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * (E.degree2 : ℝ))) * Real.log (Fintype.card h.D) ≤
      scaledExpansionCost h (4 * Real.log regConstant + 158 + 30 * Real.log (Fintype.card h.D)) E 1 := by
    have hLogConstantNonneg : 0 ≤ 4 * Real.log regConstant + 158 + 30 * Real.log (Fintype.card h.D) := by positivity
    have hR1 : (1 : ℝ) ≤ E.degree2 := by exact_mod_cast (by omega : 1 ≤ E.degree2)
    have hOneLeECast : (1 : ℝ) ≤ e := by exact_mod_cast he1
    have hELeRadius : (e : ℝ) ≤ 2 * E.degree2 := by exact_mod_cast hEUpper
    set x : ℝ := (E.degree2 : ℝ) + 1 with hx
    set ℓ := Real.log (2 * (E.H : ℝ) * x) with hℓ
    have hx2 : 2 ≤ x := by linarith
    have hFourLeTwoHX : 4 ≤ 2 * (E.H : ℝ) * x := by nlinarith
    have hOneLeEll : 1 ≤ ℓ := by
      have h4 : Real.log 4 ≤ ℓ := Real.log_le_log (by norm_num) hFourLeTwoHX
      have h42 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_gt_d9
      linarith
    have hLogTwoHNonneg : 0 ≤ Real.log (2 * (E.H : ℝ)) := Real.log_nonneg (by linarith)
    have hLogTwoHLeEll : Real.log (2 * (E.H : ℝ)) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
    have hLogProductEq : Real.log (regConstant * (2 * (E.H : ℝ)) ^ (2 * E.degree2)) =
        Real.log regConstant + 2 * (E.degree2 : ℝ) * Real.log (2 * (E.H : ℝ)) := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; push_cast; ring
    have hn1 : (1 : ℝ) ≤ (e : ℝ) + 2 * ((e : ℝ) + 2 * E.degree2) := by linarith
    have hn2 : (e : ℝ) + 2 * ((e : ℝ) + 2 * E.degree2) ≤ 10 * x := by linarith
    have hDegreeTermBound : sizeLogCost (e + 2 * (e + 2 * E.degree2)) ≤ 10 * x * (5 * ℓ) := by
      unfold sizeLogCost
      push_cast
      have hLogDegreeLeFiveEll : Real.log (2 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * E.degree2))) ≤ 5 * ℓ := by
        have hFiveEllEqLogPow : 5 * ℓ = Real.log ((2 * (E.H : ℝ) * x) ^ 5) := by
          rw [Real.log_pow]; push_cast; ring
        rw [hFiveEllEqLogPow]
        apply Real.log_le_log (by linarith)
        have hFourthPowLe : (4 : ℝ) ^ 4 ≤ (2 * (E.H : ℝ) * x) ^ 4 := pow_le_pow_left₀ (by norm_num) hFourLeTwoHX 4
        have h5 : (4 : ℝ) ^ 4 * (2 * (E.H : ℝ) * x) ≤ (2 * (E.H : ℝ) * x) ^ 5 := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right hFourthPowLe (by linarith)
        nlinarith
      have hLogDegreeNonneg : 0 ≤ Real.log (2 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * E.degree2))) := Real.log_nonneg (by linarith)
      exact mul_le_mul hn2 hLogDegreeLeFiveEll hLogDegreeNonneg (by linarith)
    have hOneLeXSqEll : 1 ≤ x ^ 2 * ℓ := by nlinarith
    have hP1 : x ≤ x ^ 3 * ℓ := by
      have := mul_le_mul_of_nonneg_left hOneLeXSqEll (by linarith : (0 : ℝ) ≤ x)
      nlinarith
    have hP2 : x ^ 2 * ℓ ≤ x ^ 3 * ℓ := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ x) (by positivity : (0 : ℝ) ≤ x ^ 2 * ℓ)
      nlinarith
    have hXEllLeXCubeEll : x * ℓ ≤ x ^ 3 * ℓ := by
      have hx1 : (1 : ℝ) ≤ x ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right hx1 (by positivity : (0 : ℝ) ≤ x * ℓ)
      nlinarith
    have hA : (e : ℝ) + 2 * (E.degree2 : ℝ) ≤ 4 * x := by linarith
    have hDegreeSumNonneg : 0 ≤ (e : ℝ) + 2 * (E.degree2 : ℝ) := by linarith
    have hDegreeLogConstantBound : ((e : ℝ) + 2 * (E.degree2 : ℝ)) * Real.log regConstant ≤ 4 * Real.log regConstant * (x ^ 3 * ℓ) := by
      have := mul_le_mul_of_nonneg_right hA hLogConstNonneg
      have := mul_le_mul_of_nonneg_left hP1 hLogConstNonneg
      linarith
    have hRadiusLogTermBound : ((e : ℝ) + 2 * (E.degree2 : ℝ)) * (2 * (E.degree2 : ℝ) * Real.log (2 * (E.H : ℝ))) ≤ 8 * (x ^ 3 * ℓ) := by
      have hb : 2 * (E.degree2 : ℝ) * Real.log (2 * (E.H : ℝ)) ≤ 2 * x * ℓ :=
        mul_le_mul (by linarith) hLogTwoHLeEll hLogTwoHNonneg (by linarith)
      have := mul_le_mul hA hb (mul_nonneg (by linarith) hLogTwoHNonneg) (by linarith)
      linarith
    have hTripleDegreeTermBound : 3 * sizeLogCost (e + 2 * (e + 2 * E.degree2)) ≤ 150 * (x ^ 3 * ℓ) := by linarith
    have hDegreeLogCardBound : 3 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * (E.degree2 : ℝ))) * Real.log (Fintype.card h.D) ≤
        30 * Real.log (Fintype.card h.D) * (x ^ 3 * ℓ) := by
      have := mul_le_mul_of_nonneg_right hn2 hLogCardNonneg
      have := mul_le_mul_of_nonneg_left hP1 hLogCardNonneg
      linarith
    have hS := sum_expansion_heights_nonneg h E
    have hBoundAtOneEq : scaledExpansionCost h (4 * Real.log regConstant + 158 + 30 * Real.log (Fintype.card h.D)) E 1 =
        (4 * Real.log regConstant + 158 + 30 * Real.log (Fintype.card h.D)) * x * (∑ v, h.negativeDegreeIntegral (E.z v)) +
          (4 * Real.log regConstant + 158 + 30 * Real.log (Fintype.card h.D)) * (x ^ 3 * ℓ) := by
      simp only [scaledExpansionCost, hx, hℓ, Nat.cast_one, Real.log_one]; ring
    have hCS : 0 ≤ (4 * Real.log regConstant + 158 + 30 * Real.log (Fintype.card h.D)) * x * (∑ v, h.negativeDegreeIntegral (E.z v)) := by
      have : 0 ≤ x := by linarith
      positivity
    rw [hLogProductEq, mul_add, hBoundAtOneEq]
    linarith
  linarith

end ZeroEstimates.Field.ReductionErrorBounds.ExpansionHeightCosts
