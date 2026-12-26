/- Reading edition
Identifies a translated constraint with the join of the cutoff and the intersection of the
base with a translated stage at an explicit threshold.
-/

import P.NumberFields.W.WittComparisonReductionStatementsPart4
import P.Arithmetic.S.ScaleEvaluationAndResidueReductionPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure ResidueClosureModel)

section Zero
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : ResidueClosureModel p} {n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem shear_zero_eq {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (E : G.IsPlaneNorm dep → M) :
    G.survives dep (0 : ι → A) E = E := by
  funext ⟨β, b⟩
  cases b <;> simp [G.survives]

omit [Fintype ι] [NeZero p] in
private theorem standard_frame_matrix_eq_one : Matrix.of (standardFrame dep p) = 1 := by
  ext α γ
  simp only [Matrix.of_apply, standardFrame, Pi.single_apply, Matrix.one_apply]
  by_cases h : α = γ
  · simp [h]
  · simp [h, Ne.symm h]

variable {ζ : PrimePowerCombination W n} {ξ : WittFrameCombination W n} {κ : ℝ} {E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n)}
  (hξ : WittFrameCombinationLaws ζ ξ κ) (hE : Uniform2 fun ω α => E α ω) (σ : ℝ)
include hξ hE

private theorem stage_eq_subspace_at_zero (s t : G.SignedDigitExpansion dep → ℝ≥0) (c : ℝ) :
    stageSubmodule2 ξ E (standardFrame dep p) σ ⟨0, s, t, c⟩ = G.stageSubspace ζ E σ ⟨0, s, t, c⟩ := by
  simp only [stageSubmodule2, G.stageSubspace, shear_zero_eq, standard_frame_matrix_eq_one, hξ.base E _ hE]

private theorem standard_base_eval_eq (hB : Nonempty (G.SignedDigitExpansion dep)) (s : InfiniteDepthScaling) :
    (G.InfiniteDepthScaling.M dep s (V := ι → ResidueClosureWittVectors p)).eval (stageSubmodule2 ξ E (standardFrame dep p) σ) =
      (G.InfiniteDepthScaling.M dep s (V := ι → ZMod (p ^ n))).eval (G.stageSubspace ζ E σ) := by
  refine eq_of_forall_le_iff fun S => ?_
  rw [G.ScaleEvaluation.le_M_eval_iff s _ hB S, G.ScaleEvaluation.le_M_eval_iff s _ hB S]
  simp only [G.InfiniteDepthScaling.slotCell, G.InfiniteDepthScaling.volume3, LatticeExpression.eval_inf, LatticeExpression.eval_atom, stage_eq_subspace_at_zero hξ hE]

private theorem standard_cutoff_eval_eq (hB : Nonempty (G.SignedDigitExpansion dep)) (s : InfiniteDepthScaling) :
    (G.InfiniteDepthScaling.CoordPolynomial dep s (V := ι → ResidueClosureWittVectors p)).eval (stageSubmodule2 ξ E (standardFrame dep p) σ) =
      (G.InfiniteDepthScaling.CoordPolynomial dep s (V := ι → ZMod (p ^ n))).eval (G.stageSubspace ζ E σ) := by
  rw [G.InfiniteDepthScaling.CoordPolynomial, G.InfiniteDepthScaling.CoordPolynomial, LatticeExpression.eval_inf, LatticeExpression.eval_inf, standard_base_eval_eq hξ hE σ hB s]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  simp only [LatticeExpression.supList_eval_le_iff, List.forall_mem_map, LatticeExpression.eval_atom, G.InfiniteDepthScaling.cut2, G.InfiniteDepthScaling.volume3, stage_eq_subspace_at_zero hξ hE]
end Zero

theorem translated_constraint_evaluation : translatedConstraintEvaluation := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P s σ hC hB hA hN hΔ z T θ
  have weight : (fun β : G.SignedDigitExpansion dep => if G.SignedDigitExpansion.slot β ∈ T then (1 : ℝ≥0) else 0) = ratIndicator (coordinatesOverSlots dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [ratIndicator, coordinatesOverSlots, G.SignedDigitExpansion.slot, h]
  have scale : ((G.coordinateCountOverSlots dep T : ℝ) * s.A - θ * s.N) * σ = ((coordinatesOverSlots dep T).card * P.A - θ * P.N) * 1 := by
    rw [G.ScaleEvaluation.count_eq_card_filtered_digits, hA, hN]
    ring
  simp only [G.InfiniteDepthScaling.S, LatticeExpression.eval_sup, LatticeExpression.eval_inf, LatticeExpression.eval_atom, standard_base_eval_eq hC.spanningFamily d.exists_uniform_multiplier_of_lifts σ hB s,
    standard_cutoff_eval_eq hC.spanningFamily d.exists_uniform_multiplier_of_lifts σ hB s, G.scale_eval_compat_holds.eval_M_eq_geometric_M d hB hA, G.scale_eval_compat_holds.eval_lower_eq_geometric_lower d hB hA hN hΔ]
  simp only [translatedStage, stageSubmodule2, G.InfiniteDepthScaling.slotSubsetStageDatum, weight, scale]

end ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
