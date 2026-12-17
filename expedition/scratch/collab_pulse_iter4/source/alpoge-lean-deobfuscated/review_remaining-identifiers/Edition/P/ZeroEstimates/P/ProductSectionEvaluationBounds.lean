/- Reading edition
Combines logarithmic inequalities with a lower bound on the adjusted degree of product
sections to establish the evaluation degree bound for C ≥ 920.
-/

module

public import P.Auxiliary.D.DisjointPrimeEvaluationEstimatesPart2
public import P.Auxiliary.J.JointJetDegreeLowerBounds
public import P.ZeroEstimates.D.DisjointPrimeEvaluationConstantBound

@[expose] public section

noncomputable section
namespace ZeroEstimates.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone

variable {A : ArithmeticModel} (d : DegreeTheory A)

theorem log_two_mul_nat_nonneg2 (n : ℕ) : 0 ≤ Real.log (2 * (n : ℝ)) := by
  have h : (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem height_nonneg27 (p : ℤ × ℤ) : 0 ≤ ht p := Real.log_natCast_nonneg _

theorem log_double_product_le_twice_log {H m : ℝ} (hH : 1 ≤ H) (hm : 1 ≤ m) :
    Real.log (2 * H * (2 * m)) ≤ 2 * Real.log (2 * H * m) := by
  have h2 : 2 ≤ 2 * H * m := by nlinarith
  rw [← Real.log_rpow (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  nlinarith

theorem log_le_log_mul_height {H m : ℝ} (hH : 1 ≤ H) (hm : 1 ≤ m) : Real.log (2 * m) ≤ Real.log (2 * H * m) := by
  apply Real.log_le_log (by positivity)
  nlinarith

theorem product_section_adjusted_degree_ge {k : ℕ} (E : IntegralSupportData A k) (ν : LocalPointData A) :
    ∑ v, -d.adjustedD ν (E.z v) - 360 * E.degree2 ^ 2 * (2 * Real.log (2 * E.H * E.degree2)) ≤
      d.adjustedDegree2 ν (E.sectionSubmodule (2 * E.degree2)) := by
  have h := SupportReduction.adjustedDegree_sections_large_degree E d ν (le_refl (2 * E.degree2))
  rcases Nat.eq_zero_or_pos E.degree2 with h0 | hR
  · simp only [h0, Nat.cast_zero, mul_zero] at h ⊢
    simpa using h
  · have hR1 : (1 : ℝ) ≤ E.degree2 := by exact_mod_cast hR
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast SupportReduction.one_le_height_of_totalRadius_pos E hR
    have hl := log_double_product_le_twice_log hH hR1
    push_cast at h
    nlinarith

theorem evaluationDegreeBound_of_le {C : ℝ} (hC : 920 ≤ C) : d.EvaluationDegreeBound C := by
  intro k E p hc hp
  have hpe := (disjointPrimeEvaluationBound_of_ge d (le_refl 200) E p (LocalPointData.triv A) (fun _ => ∅) hc hp
    (fun _ _ _ => Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)).1
  simp only [primeLogWeight, Finset.sum_empty, mul_zero, Finset.sum_const_zero, add_zero, zero_sub,
    d.adjustedDegree_triv, d.adjustedD_triv] at hpe
  have hg := product_section_adjusted_degree_ge d E (LocalPointData.triv A)
  simp only [d.adjustedDegree_triv, d.adjustedD_triv, Finset.sum_neg_distrib] at hg
  have hHeightNonneg := height_nonneg27 p
  have hn : 0 ≤ ht p * norm2 (E.eval2 (intPairToRat p)) ^ 2 := mul_nonneg hHeightNonneg (sq_nonneg _)
  rcases Nat.eq_zero_or_pos E.degree2 with h0 | hR
  · simp only [h0, Nat.cast_zero] at hpe hg ⊢
    nlinarith
  · have hR1 : (1 : ℝ) ≤ E.degree2 := by exact_mod_cast hR
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast SupportReduction.one_le_height_of_totalRadius_pos E hR
    have hl := log_le_log_mul_height hH hR1
    have hLogHeightRadiusNonneg : 0 ≤ Real.log (2 * E.H  * E.degree2) := Real.log_nonneg (by nlinarith)
    have hsq : (1 : ℝ) ≤ (E.degree2 : ℝ) ^ 2 := by nlinarith
    have h1 : 200 * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.degree2) ≤ 200 * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2) := by
      have := mul_le_mul_of_nonneg_left   hl (by positivity : (0 : ℝ) ≤ 200 * E.degree2 ^ 2)
      linarith
    have h2 : 920 * ((E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2)) ≤ C * ((E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2)) :=
      mul_le_mul_of_nonneg_right hC (by   positivity)
    nlinarith

end ZeroEstimates.BoxEstimates
