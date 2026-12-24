/- Reading edition
Shows that the cone metric of a product of linear factors X − bⱼ at center c and radius ρ
equals ∏ max(ρ, β(c − bⱼ)), then assembles a bound from imported estimates.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val.LinearFactorMetric

open ArithmeticCore.BogomolovMiyaokaYauTheory ArithmeticCore.BogomolovMiyaokaYauTheory.Val Module ValuedFunctionFields IntermediateField Polynomial
open scoped NNReal

variable {k : Type} [Field k]

theorem coneMetric_prod_linear_factors {β : Valuation k ℝ≥0} {c : k} {ρ : ℝ} (h : GaussNormProperties β c ρ) {s : ℕ}
    (b : Fin s → k) :
    taylorGaussNorm (valuationReal β) (∏ j, (Polynomial.X - C (b j))) c ρ = ∏ j, max ρ (valuationReal β (c - b j)) := by
  induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
  | empty => simpa using h.const 1
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, h.mul, h.lin, ih]

theorem rescale_unit_mul_sub_of_sum_eq_zero {s : ℕ} (b r : Fin s → k) (c : k) (h : ∑ i, r i = 0) :
    partialFractionNumerator b (fun i => r i * (b i - c)) = (Polynomial.X - C c) * partialFractionNumerator b r := by
  have key : ∀ i, (Polynomial.X - C c) *
      (C (r i) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (b j))) =
      C (r i) * ∏ j, (Polynomial.X - C (b j)) +
        C (r i * (b i - c)) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (b j)) := by
    intro i
    rw [← Finset.mul_prod_erase Finset.univ (fun j => Polynomial.X - C (b j)) (Finset.mem_univ i)]
    simp only [map_mul, map_sub]
    ring
  rw [partialFractionNumerator, partialFractionNumerator, Finset.mul_sum]
  simp_rw [key]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,
    show ∑ i, C (r i) = C (∑ i, r i) from (map_sum C _ _).symm,
    h, map_zero, zero_mul, zero_add]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val.LinearFactorMetric

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open LinearFactorMetric Module ValuedFunctionFields IntermediateField Polynomial
open scoped NNReal

open scoped Classical in
theorem linear_factor_bound_holds : ResidueNormBoundStep := by
  intro hPL hParam hRS hReduce mul_shift_bound k K _ _ _ _ X s b hb β η hη c ρ hρ
  have hPLRes := hPL k β c ρ hρ
  obtain ⟨-, -, hParamRes, -⟩ := hParam k K X s b hb
  obtain ⟨hsum, -⟩ := hRS k K X s b hb η hη
  obtain ⟨-, -, hRedRes, -⟩ := hReduce k K X s b hb η hη
  set r : Fin s → k := fun i => fiberResidueSum X (b i) η with hr
  set P : ℝ := ∏ j, max ρ (valuationReal β (c - b j)) with hPEq
  set G : ℝ := taylorGaussNorm (valuationReal β) (partialFractionNumerator b r) c ρ with hG
  have hP : 0 < P := Finset.prod_pos fun j _ => lt_max_of_lt_left hρ
  have h0 : G * P ≤ ⨆ i : Fin (indexWeight X), taylorGaussNorm (valuationReal β) (translateWitt X ((η * exists_conjugating X b ^ 2) ^ (i.1 + 1))) c ρ ^
      (1 / (i.1 + 1 : ℝ)) := by
    have := le_ciSup (f := fun i : Fin (indexWeight X) =>
      taylorGaussNorm (valuationReal β) (translateWitt X ((η * exists_conjugating X b ^ 2) ^ (i.1 + 1))) c ρ ^
      (1 / (i.1 + 1 : ℝ))) (Set.finite_range _).bddAbove ⟨0, hParamRes⟩
    simp only [Nat.cast_zero, zero_add, div_one, Real.rpow_one, pow_one] at this
    rwa [hRedRes, hPLRes.mul, coneMetric_prod_linear_factors hPLRes] at this
  have hgs : G * ρ ^ 2 / P ≤ auxiliaryImage (valuationReal β) X b 2 η c ρ := by
    have e : G * ρ ^ 2 / P = G * P * (ρ / P) ^ 2 := by field_simp
    rw [e, auxiliaryImage]
    exact mul_le_mul_of_nonneg_right h0 (sq_nonneg _)
  have hM := mul_shift_bound k β s b r c ρ hρ
  constructor
  · calc (β (∑ i with β (b i - c) < ρ, r i) : ℝ) * ρ
        = (β (∑ i with β (b i - c) < ρ, r i) * P) * ρ / P := by field_simp
      _ ≤ (ρ * G) * ρ / P := by
        rw [div_le_div_iff_of_pos_right hP]
        exact mul_le_mul_of_nonneg_right hM hρ.le
      _ = G * ρ ^ 2 / P := by ring
      _ ≤ _ := hgs
  · have hM' := mul_shift_bound k β s b (fun i => r i * (b i - c)) c ρ hρ
    rw [rescale_unit_mul_sub_of_sum_eq_zero b r c hsum, hPLRes.mul, hPLRes.lin, sub_self, map_zero, NNReal.coe_zero,
      max_eq_left hρ.le] at hM'
    calc (β (∑ i with β (b i - c) < ρ, r i * (b i - c)) : ℝ)
        = (β (∑ i with β (b i - c) < ρ, r i * (b i - c)) * P) / P := by field_simp
      _ ≤ (ρ * (ρ * G)) / P := by
        rw [div_le_div_iff_of_pos_right hP]
        exact hM'
      _ = G * ρ ^ 2 / P := by ring
      _ ≤ _ := hgs

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
