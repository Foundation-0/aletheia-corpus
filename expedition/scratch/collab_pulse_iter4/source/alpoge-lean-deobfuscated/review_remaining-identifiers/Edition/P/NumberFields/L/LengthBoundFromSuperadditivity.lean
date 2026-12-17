/- Reading edition
For n ≤ a, derive the length bound from the lattice realization hypothesis. Choose a scaling
for the mass comparison and use the stage parameter estimates to control the resulting length.
-/

import P.NumberFields.S.ScaleToLengthReductionPart3
import P.NumberFields.U.UniformScalingForWittRelativeMassPart3
import P.NumberFields.E.ExplicitAlmostSuperadditivityHypothesis

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.ExplicitAbc
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels NumberField ArithmeticCore.E ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

theorem length_bound_holds_of_le (hBase20 : LatticeRealizationOfStageHypotheses) {n a : ℕ} (hna : n ≤ a) :
    lengthBoundHolds (projectiveExponent n) n a (comparisonCoefficient n a) := by
  rintro F _ _ T J hScale h1 hτ rfl hι hJBound
  have hk : 1 ≤ T.k := hScale.card.2.2
  have hkSuccLe : T.k + 1 ≤ 20 * T.k ^ 4 := (comparison_stage_parameter_bounds T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, hsSpec, hsN, hsDeg, hs⟩ := exists_scaling_for_mass_comparison T.dep T.n a (20 * T.k ^ 4) hScale.ne hScale.dep hι hna (by omega)
  obtain ⟨-, hmA, hmB, hmN⟩ :=
    comparison_stage_parameter_bounds T.k (UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN hsDeg
  have hH : satisfiesStageHypotheses T s (2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) := ⟨hScale, hτ, hmA, hmB, hsSpec, hsN, hmN⟩
  intro M hM hMBound
  have hJNonneg : 0 ≤ J := by
    by_contra h
    have h := not_le.mp h
    have hkPos : (0 : ℝ) < T.k := by exact_mod_cast hk
    have := mul_neg_of_pos_of_neg hkPos h
    linarith [log_norm_nonneg M]
  have hLogNormLe : logNorm2 M ≤ ((2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    hMBound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmA) hJNonneg)
  obtain ⟨q, hq, hqSpec, hy⟩ := hBase20 F T s (2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) J hH h1 hJBound M hM hLogNormLe
  have hJPos : 0 < J := scale_pos_of_prime_le q J hq hJNonneg hqSpec
  refine ⟨q, hq, hqSpec, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, hp0, W, ζ, ξ, σ, l, τ, A, hA, hA', Z, w, hpq, hTau, hFoundation, hU, hFApplied, hProdNonneg, hSigmaMem, hR⟩ :=
    hy y e hV
  obtain ⟨hkLe, hNCubeLe, hkp, hDiff⟩ :=
    comparison_scale_and_prime_bounds T.k (UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl hsDeg hsN hProdNonneg hSigmaMem
  refine ⟨p, hp, inverseFrobeniusTwist p T.n τ, s.N * σ, hpq, is_unit_inverse_frobenius_twist hTau, hkp, hkLe, hNCubeLe, fun y' hy' => ?_⟩
  have hFrobEq : ∀ v l', (q : ResidueClosureWittVectors p) ^ e v l' * (WittVector.frobenius)^[T.dep l' - 1] (y' v l') = τ (y v l') :=
    fun v l' => recover_value_from_twist (hScale.dep l').1 (hScale.dep l').2 τ q (e v l') (y v l') (y' v l')
      (hy' v l')
  have hFrobZero : (fun v l' => (WittVector.frobenius)^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := hFrobEq T.o l'
    rw [hV.zero, hV.small T.o hScale.zero] at h
    simpa using h
  have hTransport := approximate_rules_of_valuation_control L hH (normalized_logNorm_mem_Icc hτ hJPos hV) ξ Z w σ _ hFrobZero (hR _ hFrobEq)
  obtain ⟨hsBound, hsCond⟩ := hs p W ζ ξ σ l Z w y' hFoundation hU hFApplied hDiff hSigmaMem
  intro r hr
  obtain ⟨hS, hK, hWindow, hGamma, hGammaBound, hlen, hLabelBound⟩ := isWindowWeight.rule_component_bounds_of_wellFormed T hScale (20 * T.k ^ 4) (by omega) r hr
  have hVSpec := normalized_logNorm_mem_Icc hτ hJPos hV r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ logNorm2 (y r.z f.ϖ) / J * f.g ∧ logNorm2 (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have hfBound := hVSpec f hf
    have h2' := hLabelBound f hf
    refine ⟨mul_nonneg hfBound.1 h2'.1, ?_⟩
    have := mul_le_mul hfBound.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨hAvgBound, hC⟩ := list_sum_bounds_of_length_le r.pl (fun f => logNorm2 (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have hMainIneq := comparison_rule_error_le_inv_k T.k (UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl hsBound hAvgBound hC hGamma hGammaBound
  have hPos : 0 < scaledRelativeMass ξ Z w σ s := by
    by_contra h
    have h := not_lt.mp h
    have : (UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℝ) * scaledRelativeMass ξ Z w σ s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hSUnit : atomCount r.S = 1 := rfl
  have ht := isWindowWeight.weighted_ratio_error_bound r.pl (fun f => logNorm2 (y r.z f.ϖ) / J * f.g)
    (fun f => ValuedLattice.rel (evalScaledStage ξ Z w σ s _ r.S) (evalScaledStage ξ Z w σ s _ f.P))
    (fun f => ValuedLattice.rel (evalScaledStage ξ Z w σ s _ r.S) (evalScaledStage ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => normalizedDimensionGain p T.dep (s.N * σ) y' r.S f.P)
    (fun f => normalizedDimensionGain p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (ValuedLattice.rel (evalScaledStage ξ Z w σ s _ r.S) (evalScaledStage ξ Z w σ s _ (r.K T.o)))
    (normalizedDimensionGain p T.dep (s.N * σ) y' r.S (r.K T.o)) (scaledRelativeMass ξ Z w σ s) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) hPos (by positivity) (fun f hf => (hc f hf).1)
    (hsCond _ _ hS hK (by rw [hSUnit]; omega))
    (fun f hf => ⟨hsCond _ _ hS (hLabelBound f hf).2.2.1 (by have := (hLabelBound f hf).2.2.2.1; rw [hSUnit]; omega),
      hsCond _ _ hS (hLabelBound f hf).2.2.2.2 (by rw [hSUnit]; show 1 + 1 ≤ _; omega)⟩)
    (hTransport r hr)
  exact ht.trans (add_le_add le_rfl hMainIneq)

end ArithmeticCore.NumberFields.ExplicitAbc
