/- Reading edition
Groups prime ideals by multiplicity to construct a product of powers dividing a given
nonzero ideal and bounds its weighted logarithmic norms using the ideal radical.
-/

import P.Arithmetic.A.AbcHeightStatementsAndReductionsPart2

noncomputable section
namespace ArithmeticCore.F
open NumberField UniqueFactorizationMonoid
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex weightLevelSet innerExponent)

namespace MainTheorem4

theorem ex_and_multiplicity_of_le_sq {r v : ℕ} (hWitness : 0 < v) (h : v ≤ r ^ 2) : ex r (weightLevelSet r v) = v ∧ innerExponent r v = 1 := by
  have : (⟨v, Nat.lt_succ_of_le h⟩ : Fin (r ^ 2 + 1)) ≠ 0 := fun e => hWitness.ne' (congrArg Fin.val e)
  simp only [ex, weightLevelSet, innerExponent, h, ↓reduceDIte, ↓reduceIte, this, and_self]

theorem ex_and_multiplicity_of_sq_lt {r v : ℕ} (h : r ^ 2 < v) : ex r (weightLevelSet r v) = r ∧ innerExponent r v = v / r := by
  simp only [ex, weightLevelSet, innerExponent, h.not_ge, ↓reduceDIte, ↓reduceIte, and_self]

theorem ex_mul_multiplicity_le2 {r v : ℕ} (hWitness : 0 < v) : ex r (weightLevelSet r v) * innerExponent r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(ex_and_multiplicity_of_le_sq hWitness h).2, (ex_and_multiplicity_of_le_sq hWitness h).1, mul_one]
  · rw [(ex_and_multiplicity_of_sq_lt h).2, (ex_and_multiplicity_of_sq_lt h).1]
    exact Nat.mul_div_le v r

theorem ex_sub_one_mul_multiplicity_lower_bound {r : ℕ} (hr : 1 ≤ r) {v : ℕ} (hWitness : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (weightLevelSet r v) : ℝ) - 1) * innerExponent r v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(ex_and_multiplicity_of_le_sq hWitness h).2, (ex_and_multiplicity_of_le_sq hWitness h).1, Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · rw [(ex_and_multiplicity_of_sq_lt h).2, (ex_and_multiplicity_of_sq_lt h).1]
    have h₁ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₂ : ((v / r : ℕ) : ℝ) ≤ v / r := Nat.cast_div_le
    have h₃ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast h.le
    have h₄ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Ideal (𝓞 F))]

def multiplicityClassPart (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) : Ideal (𝓞 F) :=
  ∏ P ∈ (normalizedFactors I).toFinset with weightLevelSet r ((normalizedFactors I).count P) = j,
    P ^ innerExponent r ((normalizedFactors I).count P)

theorem count_pos_of_mem_factors {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    0 < (normalizedFactors I).count P :=
  Multiset.count_pos.2 (Multiset.mem_toFinset.1 hP)

theorem absNorm_prime_ne_zero {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    (Ideal.absNorm P : ℝ) ≠ 0 := by
  have h0 : P ≠ ⊥ := (prime_of_normalized_factor P (Multiset.mem_toFinset.1 hP)).ne_zero
  exact Nat.cast_ne_zero.2 fun e => h0 (Ideal.absNorm_eq_zero_iff.1 e)

theorem log_absNorm_prod_pow (t : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ)
    (ht : ∀ P ∈ t, (Ideal.absNorm P : ℝ) ≠ 0) :
    Real.log (Ideal.absNorm (∏ P ∈ t, P ^ e P) : ℝ) =
      ∑ P ∈ t, (e P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [map_prod, Nat.cast_prod, Real.log_prod fun P hP => ?_]
  · refine Finset.sum_congr rfl fun P _ => ?_
    rw [map_pow, Nat.cast_pow, Real.log_pow]
  · rw [map_pow, Nat.cast_pow]
    exact pow_ne_zero _ (ht P hP)

theorem prod_factors_pow_count {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    ∏ P ∈ (normalizedFactors I).toFinset, P ^ (normalizedFactors I).count P = I := by
  rw [← Finset.prod_multiset_count]
  exact associated_iff_eq.1 (prod_normalizedFactors hI)

theorem prod_class_parts_pow_eq (r : ℕ) (I : Ideal (𝓞 F)) :
    ∏ j, multiplicityClassPart r I j ^ ex r j = ∏ P ∈ (normalizedFactors I).toFinset,
      P ^ (ex r (weightLevelSet r ((normalizedFactors I).count P)) * innerExponent r ((normalizedFactors I).count P)) := by
  rw [← Finset.prod_fiberwise (normalizedFactors I).toFinset
    (fun P => weightLevelSet r ((normalizedFactors I).count P))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [multiplicityClassPart, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun P hP => ?_
  rw [(Finset.mem_filter.1 hP).2, ← pow_mul, mul_comm]

theorem log_absNorm_class_part (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) :
    Real.log (Ideal.absNorm (multiplicityClassPart r I j) : ℝ) =
      ∑ P ∈ (normalizedFactors I).toFinset with weightLevelSet r ((normalizedFactors I).count P) = j,
        (innerExponent r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [multiplicityClassPart]
  exact log_absNorm_prod_pow _ _ fun P hP => absNorm_prime_ne_zero (Finset.mem_filter.1 hP).1

end MainTheorem4

open MainTheorem4 in
theorem power_factorization_log_bound : PowerFactorizationLogBound := by
  intro F _ _ r hr I hI
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  refine ⟨multiplicityClassPart r I, ?_, ?_⟩
  · rw [prod_class_parts_pow_eq]
    conv_rhs => rw [← prod_factors_pow_count hI]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun P hP => pow_dvd_pow _ (ex_mul_multiplicity_le2 (count_pos_of_mem_factors hP))
  · have hLogNorm : Real.log (Ideal.absNorm I : ℝ) = ∑ P ∈ (normalizedFactors I).toFinset,
        ((normalizedFactors I).count P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
      conv_lhs => rw [← prod_factors_pow_count hI]
      exact log_absNorm_prod_pow _ _ fun P hP => absNorm_prime_ne_zero hP
    have hR : ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (multiplicityClassPart r I j) : ℝ) =
        ∑ P ∈ (normalizedFactors I).toFinset, ((ex r (weightLevelSet r ((normalizedFactors I).count P)) : ℝ) - 1) *
          ((innerExponent r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ)) := by
      simp_rw [log_absNorm_class_part, Finset.mul_sum]
      rw [← Finset.sum_fiberwise (normalizedFactors I).toFinset
        (fun P => weightLevelSet r ((normalizedFactors I).count P))]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P hP => ?_
      rw [(Finset.mem_filter.1 hP).2]
    rw [hR, hLogNorm, logRadical, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    have h1 := ex_sub_one_mul_multiplicity_lower_bound hr1 (count_pos_of_mem_factors hP)
    have h2 : 0 ≤ Real.log (Ideal.absNorm P : ℝ) := Real.log_natCast_nonneg _
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    calc (1 - 2 / (r : ℝ)) * (((normalizedFactors I).count P : ℝ) * Real.log (Ideal.absNorm P : ℝ)) -
          Real.log (Ideal.absNorm P : ℝ)
        = (((normalizedFactors I).count P : ℝ) - 1 - 2 / r * ((normalizedFactors I).count P : ℝ)) *
            Real.log (Ideal.absNorm P : ℝ) := by ring
      _ ≤ _ := h3
      _ = _ := by ring

end ArithmeticCore.F
