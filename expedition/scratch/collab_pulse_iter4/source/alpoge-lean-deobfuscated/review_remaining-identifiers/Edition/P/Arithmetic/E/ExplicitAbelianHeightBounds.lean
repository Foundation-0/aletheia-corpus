/- Reading edition
Combines counting prerequisites, covering estimates and height comparisons to derive
explicit Ackermann bounds and a discriminant dependent height estimate under a density
hypothesis.
-/

import P.Arithmetic.S.SemistableValuationAndCountingInputs
import P.AbelianHeights.C.CountingPrerequisiteStatements
import P.Periods.G.GeneralPipelineStatements
import P.Periods.T.ThetaDiscriminantBoundConsequences
import P.AdditionalResults.M.MultiplierDegreesAndFaltingsHeights

namespace ArithmeticCore.Effective.LocalIntegralityHeightBound
open ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.Neron2 ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm ArithmeticCore.V.Vojta ArithmeticCore.Effective.TranscendenceBasisAlgSize ArithmeticCore.Effective.EffectiveHeightBounds3 ArithmeticCore.Effective.TwoPoleHeights
open PeriodLatticeRealization PeriodLatticeRealization.UniformExplicitBoundsForm NumberField Module
open scoped Nat

open SemistableCounting in
theorem counting_prerequisites : UniformExplicitBoundsForm.CountingPrerequisites := ⟨normalized_model_identities, linear_independent_of_base_change, exists_universal_field_compositum, exists_independent_valuation_extension, model_metric_properties, metric_consequence_of_model,
  model_property_of_period_coordinates, translation_invariance, model_comparison_consequence, normalized_model_counting_input, chart_of_gauss_valuation, equivariant_lift_exists, _, _, DualAssembly.projective_level_ack_bound⟩

private theorem log_abs_discr_nonneg41 (K : Type) [Field K] [NumberField K] : 0 ≤ Real.log |(discr K : ℝ)| := by
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg _

theorem counting_bound_of_factorial_dvd (G M : ℕ) (M₀ : M ≠ 0) (hM : (ack 9 (G + 5))! ∣ M) : ThetaHeightBound2 G M fun d => ack 23 (G + M + d + 5) := by
  intro L _ _ z
  obtain ⟨y, hy, e⟩ := z.exists_theta_constants_same_height M₀
  have h := (theta_height_bound_factorial_level G 0).2 M (Nat.pos_of_ne_zero M₀) hM z.Ω z.siegelProof L z.i y hy
  have le : ((G + 2 : ℕ) : ℝ) ≤ ack 23 (G + M + finrank ℚ L + 5) :=
    Nat.cast_le.2 (le_trans (by omega) (lt_ack_right _ _).le)
  have D₀ := log_abs_discr_nonneg41 L
  simp only [add_zero, Nat.cast_zero, zero_add, div_one, e] at h
  push_cast at le
  nlinarith [mul_le_mul_of_nonneg_right le D₀, Height.logHeight_nonneg z.y, mul_nonneg G.cast_nonneg D₀]

private theorem finalHeightConstant_bound {H M₀ C : ℕ → ℕ} (h : Good H) (hM : ∀ t, M₀ t ≤ H t) (hC : ∀ t, C t ≤ H t) (g d : ℕ) :
    g * ((finalHeightConstant (fun G => (M₀ G)!) C g d + 7) * finalHeightConstant (fun G => (M₀ G)!) C g d) ≤ H^[200] (g + d) := by
  have hg : g ≤ H^[0] (g + d) := show g ≤ g + d by omega
  have hd : d ≤ H^[0] (g + d) := show d ≤ g + d by omega
  have hδ : relationDegree2 (8 * g) 4 ≤ H^[20] (g + d) := by
    unfold relationDegree2
    repeat' with_reducible first
      | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add
      | apply h.twice_pow_le
  have hc : finalHeightConstant (fun G => (M₀ G)!) C g d ≤ H^[190] (g + d) := by
    have hL : scaledLevel (fun G => (M₀ G)!) (8 * g) ≤ H^[40] (g + d) := by
      unfold scaledLevel
      repeat' with_reducible first
        | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply unary_iterate_bound_of_le h hM
        | apply h.val_prod_le_add | apply h.factorial_le_growth
    unfold finalHeightConstant
    generalize scaledLevel _ _ = M at hL
    have hD : d * fixedClassDegreeFactorial (8 * g) 1 M ≤ H^[80] (g + d) := by
      unfold fixedClassDegreeFactorial
      repeat' with_reducible first
        | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_prod_le_add | apply h.twice_pow_le
        | apply h.factorial_le_growth
    unfold denominatorExponentBound FieldOfDefinitionBounds.ramificationConst
    generalize d * fixedClassDegreeFactorial (8 * g) 1 M = D at hD
    generalize relationDegree2 (8 * g) 4 = δ at hδ
    dsimp only
    repeat' with_reducible first
      | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply unary_iterate_bound_of_le h hC
      | apply h.val_add_le | apply h.val_prod_le_add | apply h.twice_pow_le | apply h.factorial_le_growth
  generalize finalHeightConstant _ C g d = c at hc
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add

theorem height_below_mono {K : Type} [Field K] [NumberField K] {A : AbelianHeights2.AbelianVariety2 K} {m H H'}
    (h : HeightBelow2 K A m H) (le : H ≤ H') : HeightBelow2 K A m H' :=
  ⟨h.1.imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans le⟩, fun 𝒩 n => (h.2 𝒩 n).imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans le⟩⟩

theorem height_bound_of_covering (controlled_approx_of_same_point : CountingFromDescent) (cover : MainTheorem) : descentFromEventualBound fun g d => ack 26 (g + d + 5) := by
  intro K _ A S good m hm H hHSpec
  refine height_below_mono (controlled_approx_of_same_point _ (cover counting_prerequisites.model_metric_properties _ (fun t => ack 23 (t + 5))
    (fun _ _ k => ack_mono_right 23 (Nat.add_le_add_right k 5)) (fun _ => Nat.factorial_ne_zero _) counting_bound_of_factorial_dvd)
      K A S good m hm H hHSpec) (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) ?_))
  · exact ((iterate_le_ack_succ_fivefold (m := 24) (by omega) (finalHeightConstant_bound (M₀ := fun G => ack 9 (G + 5)) (isGrowthFunction_ack_iterate (by omega))
      (fun t => (ack_mono_left _ (by omega)).trans (ack_add_five_le_iterate_ack_succ (m := 23) (by omega) t))
      (ack_add_five_le_iterate_ack_succ (m := 23) (by omega)) _ _) (by omega)).trans (iterate_ack_le_ack_succ 25 5 _)).trans_eq
        (congrArg _ (add_comm _ _))
  · exact add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _))
      (log_abs_discr_nonneg41 K)

theorem height_comparison_of_ack_bound (controlled_approx_of_same_point : descentFromEventualBound fun g d => ack 26 (g + d + 5)) :
    uniformNeronDegreeBound fun g d => 3 * ack 28 (g + d + 5) := by
  intro K _ A S good m hm
  refine height_below_mono (controlled_approx_of_same_point K A S good m hm _ (DualAssembly.ack_bound_explicit 0 K A S good m hm)) ?_
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (log_abs_discr_nonneg41 K)
  have d₁ : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have le := div_le_self s₀ d₁
  have low := div_nonneg s₀ (zero_le_one.trans d₁)
  have c₁ : ((A.dim + 2 : ℕ) : ℝ) ≤ ack 28 (A.dim + finrank ℚ K + 5) :=
    Nat.cast_le.2 (le_trans (by omega) (lt_ack_right _ _).le)
  have c₂ : (ack 26 (A.dim + finrank ℚ K + 5) : ℝ) ≤ ack 28 (A.dim + finrank ℚ K + 5) :=
    Nat.cast_le.2 (ack_mono_left _ (by omega))
  simp only [add_zero, Nat.cast_zero, zero_add, div_one, add_assoc (1 : ℝ)]
  push_cast at c₁ ⊢
  generalize (_ + Real.log _) / (finrank ℚ K : ℝ) = t at le low
  generalize _ + Real.log _ = s at s₀ le
  nlinarith [mul_le_mul c₁ le low (by positivity), mul_le_mul_of_nonneg_right c₂ s₀, Nat.cast_nonneg (α := ℝ) A.dim,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) A.dim) low]

end ArithmeticCore.Effective.LocalIntegralityHeightBound

namespace NumberFieldHeights4
open NumberField Module AbelianVariety2 ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm ArithmeticCore.Effective.LocalIntegralityHeightBound

def DensePointHeightBound (c : ℕ → ℕ → ℕ) : Prop := forallGroupLevels c fun {K _ A} P q C => A.dim2 ≠ 0 → IsDense (maps2 P) →
  1 ≤ C * q ∧ ∀ m, m.Regular2 → HeightBelow2 K A.toHeightModel2 m (C * (1 + Real.log |(discr K : ℝ)|) * q)

theorem dense_point_height_bound_of_comparison {c C : ℕ → ℕ → ℕ} (badLocus : BadReductionHeightBound c) (h : uniformNeronDegreeBound C) :
    DensePointHeightBound fun g d => (C g d + 1) * c g d := by
  intro K _ A m X P q hq g₀ dense
  obtain ⟨S, good, sum⟩ := badLocus K A m X P q hq g₀ dense
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have D₀ : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have C₀ := Nat.cast_nonneg (α := ℝ) (C A.dim2 (finrank ℚ K))
  refine ⟨?_, fun f hf => height_below_mono (h K A.toHeightModel2 S (fun w hw => (good w hw).toHeightModel2) f hf) ?_⟩
  · push_cast
    nlinarith
  · change (C A.dim2 _ : ℝ) * _ ≤ _
    push_cast
    generalize ∑ w ∈ S, Real.log _ = s at s₀ sum
    generalize Real.log _ = D at D₀
    have key : 1 + s + D ≤ (1 + D) * (c A.dim2 (finrank ℚ K) * q) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left key C₀]

end NumberFieldHeights4
