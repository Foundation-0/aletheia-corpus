/- Reading edition
Uses the infinite place formula for logarithmic norms to bound the norm of a nonzero
sheared numerator from below in terms of the original ratio height.
-/

import P.Arithmetic.S.ShearedRelationDataSpecifications

noncomputable section
namespace ArithmeticCore.Gadget
open NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.F
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

namespace LeadNormBoundFromIntegralSize

variable {F : Type} [Field F] [NumberField F]

theorem one_le_lD2 (F : Type) [Field F] [NumberField F] : 1 ≤ onePlusLogAbsDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold onePlusLogAbsDiscriminant
  linarith

theorem linear_bound_le_factorization_constant (d q r : ℕ) : 3 * d + 2 * q + 2 ≤ factorizationConstant d q r := by
  unfold factorizationConstant
  have h1 : 1 ≤ (q + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h2 : d + q + 2 ≤ (d + q + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h3 : d + q + 2 ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := by nlinarith
  have h4 : 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 = 100 * ((q + 1) ^ 3 * (d + q + 2) ^ 2) := by ring
  omega

theorem log_error_lt_heightThreshold_mul (d q r : ℕ) (L B : ℝ) (hL : 1 ≤ L) (hB : 0 ≤ B) :
    (d : ℝ) * L + Real.log (2 * ((d : ℝ) + q + 1)) < factorizationConstant d q r * (L + B) ∧
      L ≤ factorizationConstant d q r * (L + B) := by
  have hn : Real.log (2 * ((d : ℝ) + q + 1)) ≤ 2 * ((d : ℝ) + q + 1) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hc : (3 * d + 2 * q + 2 : ℝ) ≤ factorizationConstant d q r := by exact_mod_cast linear_bound_le_factorization_constant d q r
  have hThresholdLe : (3 * d + 2 * q + 2 : ℝ) * L ≤ factorizationConstant d q r * L :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have hThresholdMono : (factorizationConstant d q r : ℝ) * L ≤ factorizationConstant d q r * (L + B) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hL' : 0 ≤ ((d : ℝ) + q + 1) * (L - 1) := mul_nonneg (by positivity) (by linarith)
  constructor <;> nlinarith

theorem log_norm_eq_sum_mult_log (x : 𝓞 F) (hx : x ≠ 0) :
    logNorm2 x = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have e : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  unfold logNorm2
  rw [e, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx').ne')]
  exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]

theorem logNorm_le_integerLogHeight_norm (x : 𝓞 F) : logNorm2 x ≤ ArithmeticCore.integerLogHeight (Algebra.norm ℤ x) := by
  unfold logNorm2 ArithmeticCore.integerLogHeight
  rcases eq_or_ne (Algebra.norm ℤ x) 0 with h | h
  · simp [h]
  · exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast h)) (le_max_right _ _)

theorem logNorm_pow (x : 𝓞 F) (k : ℕ) : logNorm2 (x ^ k) = k * logNorm2 x := by
  unfold logNorm2
  rw [map_pow, Int.cast_pow, abs_pow, Real.log_pow]

variable {q r : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} {a b : 𝓞 F} {R : ShearedFormData F r}

theorem split_factor_ne_zero (hR : R.Good q G a b B) : R.reducedPartPowerProduct ≠ 0 := by
  have hProductSqBound : (∏ j, R.part j ^ ex r j) ≠ 0 := by
    intro hp
    have hs := hR.split
    rw [hp, zero_mul] at hs
    exact mul_ne_zero (by exact_mod_cast hR.nonzero3.2.1) hR.ySpec hs
  intro h0
  unfold ShearedFormData.reducedPartPowerProduct at h0
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h0
  have hex : ex r j - 1 ≠ 0 := by
    intro he
    rw [he, pow_zero] at hj
    exact one_ne_zero hj
  have hPartZero : R.part j = 0 := pow_eq_zero_iff hex |>.mp hj
  exact hProductSqBound (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hPartZero, zero_pow (by omega)]))

theorem height_sub_error_le_logNorm_num (hR : R.Good q G a b B) (hnum : R.num ≠ 0) :
    finrank ℚ F * (StatementData.ht ((a : F) / b) - finrank ℚ F * onePlusLogAbsDiscriminant F - Real.log (2 * (finrank ℚ F + q + 1))) ≤
      logNorm2 R.num := by
  have hSumMultEqFinrank : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hs := Finset.sum_le_sum fun (w : InfinitePlace F) (_ : w ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hR.placeBound2 w) (Nat.cast_nonneg (α := ℝ) w.mult)
  rw [← Finset.sum_mul, hSumMultEqFinrank] at hs
  rw [log_norm_eq_sum_mult_log _ hnum]
  exact hs

end LeadNormBoundFromIntegralSize

open LeadNormBoundFromIntegralSize in
theorem sheared_norm_bound_of_integral_size : LeadNormBoundFromIntegralSize := by
  intro hc F _ _ q r K' G B a b R _ _ hB hR hh
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlt, hUpper⟩ := log_error_lt_heightThreshold_mul (finrank ℚ F) q r (onePlusLogAbsDiscriminant F) B (one_le_lD2 F) hB
  have hnum : R.num ≠ 0 := by
    intro h0
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hw := hR.placeBound2 w
    rw [h0] at hw
    simp only [map_zero, Real.log_zero] at hw
    linarith
  have hRFact := split_factor_ne_zero hR
  have hX := height_sub_error_le_logNorm_num hR hnum
  have hProductSqBound : logNorm2 (R.num ^ K' * R.reducedPartPowerProduct) = K' * logNorm2 R.num + logNorm2 R.reducedPartPowerProduct := by
    rw [(hc F _ _).2.2.2.2.2.2.1 (pow_ne_zero _ hnum) hRFact, logNorm_pow]
  have hNumBound := logNorm_le_integerLogHeight_norm (R.num ^ K' * R.reducedPartPowerProduct)
  have hg := hR.radicalLower
  have hRadical := hR.radical
  have hgcd := hR.gcdLogLe
  set o : ℝ := (factorizationConstant (finrank ℚ F) q r : ℝ) * (onePlusLogAbsDiscriminant F + B)
  set h := StatementData.ht ((a : F) / b)
  have hLogNormGe : (finrank ℚ F : ℝ) * (h - o) ≤ logNorm2 R.num := by nlinarith
  have hScaledLogNorm : (K' : ℝ) * ((finrank ℚ F : ℝ) * (h - o)) ≤ K' * logNorm2 R.num :=
    mul_le_mul_of_nonneg_left hLogNormGe (Nat.cast_nonneg _)
  have hlDLe : (finrank ℚ F : ℝ) * onePlusLogAbsDiscriminant F ≤ finrank ℚ F * o := mul_le_mul_of_nonneg_left hUpper hd.le
  have e : (finrank ℚ F : ℝ) * ((1 - 2 / (r : ℝ)) * (logNorm2 (R.value2 G) / finrank ℚ F)) =
      (1 - 2 / (r : ℝ)) * logNorm2 (R.value2 G) := by
    field_simp
  nlinarith

end ArithmeticCore.Gadget
