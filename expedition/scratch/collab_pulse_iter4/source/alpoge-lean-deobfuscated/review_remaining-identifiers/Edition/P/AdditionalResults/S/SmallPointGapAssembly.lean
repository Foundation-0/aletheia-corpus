/- Reading edition
Combines complex degree closure rules, the counting input, theta moderate growth and
analyticity of the Siegel action to deduce the small point gap and counting statement.
-/

import P.AdditionalResults.W.WeierstrassDivisionInstantiation
import P.AdditionalResults.P.PolynomialEntryDegreeBounds
import P.AdditionalResults.B.BranchWitnessToRelation
import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.Siegel.T.ThetaDefinabilityImpliesCounting
import P.Siegel.S.SymmetricCoordinatesAndMatrixCalculus
import P.AdditionalResults.D.DifferentialAlgebraOfFunctionSpans

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.C
open Siegel2 Siegel2.AnalyticUniformization Siegel2.Count2 Siegel2.Count2.flagWeightsSatisfy Matrix MvPolynomial Filter Topology
variable {g : ℕ}

theorem assembly_of_inputs (hAuxData5 : ComplexDegreeClosureRules) (netParams : EffectiveModularRelations.existsCountingInput) (hCommonInput : ThetaModerateGrowth) (hStep53 : hJCube) : SmallPointGapAndCounting := by
  classical
  rintro g M b - hb ⟨I, _, _, L, K, τ, s, c1, c2, hFinitenessBranch, slotLabels, widthFactor, hPowerLower, hLowerBound, hC8Le⟩ δ e V he ⟨𝒢, hFiniteForms, rfl⟩ T S v hT hS hc
  have al := PfaffianCounting.A.function_span_algebra
  obtain ⟨F, f1, f2⟩ := exists_finset_same_zero_locus 𝒢
  obtain ⟨c, hC, hCAux⟩ := exists_quartic_equations_for_closure (g := g)
  obtain ⟨X, x1, hScaledCLe, hCubicBound, hDeltaLe, hNPos⟩ := exists_slotDegree_shift_bound al δ e (slotDegree_eq_head_add _ _ ▸ hb)
  have hSymFixed : ∀ t, sym (upperTriangularCoords (τ t)) = τ t := fun t => sym_unsym_of_transpose_eq (widthFactor t).1.1
  have hs : ∀ t, upperTriangularCoords (τ t) ∈ heightSubmodule g := fun t => show sym _ ∈ siegelProof g from (hSymFixed t).symm ▸ (widthFactor t).1
  have cd : Fintype.card (TensorIndex2 g) = 16 * g ^ 4 := by simp; ring
  choose k hLower8 hPowEq19 using fun n : F => (hFiniteForms n.1 (f1 n.2)).1
  choose! tt ht using fun p hp => hPowerLower p (hS p hp).2.1
  obtain ⟨_, a1, _, a2, a3⟩ := count2 (φ := fun (n : F) z => eval (thetaConstantAtLevel M (sym z)) n.1) (cf := fun l a z => eval z (c l a))
    weierstrass_division_holds al netParams K (y := fun t => upperTriangularCoords (τ t)) (continuous_pi fun p => hFinitenessBranch.matrix_elem _ _)
    (fun t t' h => slotLabels ((hSymFixed t).symm.trans ((congrArg sym h).trans (hSymFixed t'))))
    (fun n t => (AnalyticOnNhd.eval_mvPolynomial n.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
      (hCommonInput g fun j => ((i j : ℕ) : ℚ) / M).1.1 _ (hs t))) (fun l a t => AnalyticOnNhd.eval_mvPolynomial _ _ trivial)
    (u := ∑ n : F, fun t => ‖eval (fun i => s t * thetaConstantAtLevel M (τ t) i) n.1‖ ^ 2) (sum_mem fun n _ => (al.1 I L 0 _).1 X hScaledCLe
      ((hAuxData5 I L _ 0 _ 0).2.2.1 ((hAuxData5 I L b δ 0 0).2.2.2.1 _ _ n.1 hC8Le ((hPowEq19 n).totalDegree_le.trans (hLower8 n)))).2.2.2.1)
    (fun t => by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun t => by
      rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
      refine forall_congr' fun n => ?_
      rw [toFiltration_smul2 (hPowEq19 n), hSymFixed]
      simp [(widthFactor t).2])
    (fun l a => (hAuxData5 I L b 4 0 0).2.2.2.1 _ (fun (p : archimedeanSum g) t => τ t p.1.1 p.1.2) (c l a) (fun p => hLowerBound _ _) (hC l a)) hCubicBound
    (c2 _ .inr X (by omega) (by rw [Fintype.card_sum, cd]; omega)) hT (S.image tt) (fun t a => v (τ t) a.1 a.2)
    (Finset.forall_mem_image.2 fun p hp => by
      rw [hCAux, hSymFixed, ht p hp]
      exact ⟨fun n => (hS p hp).1.2 _ (f1 n.2), (cancelsOnSteps_intCast_iff _ _).1 (hS p hp).2.2.1, fun a => (hS p hp).2.2.2 _ _⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans ((congrArg τ h).trans (ht q hq)), cd, hNPos,
        ← slotDegree_eq_head_add]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 hDeltaLe))) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a1
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 a2
  have := discriminant_condition_of_analytic_arc (Q := fun d σ => (∀ P ∈ 𝒢, eval (thetaConstantAtLevel M σ) P = 0) ∧ PrimeFieldClosure2 (tensorApply2 d) (periodMatrix3 σ))
    (fun d z h => ⟨f2 _ h.1, (hCAux d z).1 h.2⟩) ((hStep53 g).1.mem_nhds (hs _)) a3
  rw [hSymFixed, ht p hp, ht q hq] at this
  exact ⟨p, hp, q, hq, local_model_of_matrix_germ _ _ _ this⟩

end GrowthBounds.C
