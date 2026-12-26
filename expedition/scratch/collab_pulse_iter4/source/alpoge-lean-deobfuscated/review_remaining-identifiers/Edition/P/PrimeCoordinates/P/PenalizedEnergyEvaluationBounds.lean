/- Reading edition
Bounds the norms and degrees of strict minimizers of the penalized energy. It proves that
evaluation almost commutes with addition for bounded filtrations, then derives energy and
distance estimates for perturbed minimizers.
-/

module

public import P.PrimeCoordinates.F.FiniteRootMeanSquareBounds
public import P.PrimeCoordinates.E.EvaluationTransferPenalizedMinimizers
public import P.PrimeCoordinates.R.RationalApproximationAcrossGoodPrimes

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EventMeasure
open MetricCone
theorem norm_box_le_add {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (x y : X) :
    norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  have := (abs_le.1 (abs_inner_le_norm_mul_norm x y)).2
  refine (pow_le_pow_iff_left₀ (normOf_nonneg _) (by linarith [normOf_nonneg x, normOf_nonneg y])
    two_ne_zero).1 ?_
  nlinarith [normOf_box_sq x y]
theorem norm_le_dist_add_norm {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) : norm2 x ≤ dist x y + norm2 y :=
  dist_triangle x y 0

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {hM : M.mass2 = 1} {L : EvaluationTransfer M hM}
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R m ε : ℝ} {z : ι → M.F}
  {ξ ζ : Filtration2 L.S}
abbrev rmsEvalDist (L : EvaluationTransfer M hM) (ν : ι → K) (z : ι → M.F) (ξ : Filtration2 L.S) : ℝ :=
  rootMeanSquare fun i => dist (z i) (L.evalAt (ν i) ξ)
omit [Nonempty ι] in
theorem objective_eq_sq_div_two_add_penalty (z : ι → M.F) (ξ : Filtration2 L.S) :
    L.penalizedEnergy ν ϑ z ξ = rmsEvalDist L ν z ξ ^ 2 / 2 + ϑ * (L.totalDegree2 ξ).toReal := by
  rw [rmsEvalDist, root_mean_square_sq]; rfl
theorem minimizer_residual_and_height_le (h : L.IsStrictMinimizer ν ϑ z ξ) (hTheta13 : 0 ≤ ϑ) (hz : ∀ i, norm2 (z i) ≤ m) :
    rmsEvalDist L ν z ξ ≤ m ∧ ϑ * (L.totalDegree2 ξ).toReal ≤ m ^ 2 / 2 := by
  have hm := (normOf_nonneg _).trans (hz (Classical.arbitrary ι))
  have e := (objective_eq_sq_div_two_add_penalty z ξ).symm.trans_le h.energy_le_mean_norm_sq
  have := (Finset.expect_le_expect (s := .univ) fun i _ =>
    pow_le_pow_left₀ (normOf_nonneg _) (hz i) 2).trans_eq (Fintype.expect_const (m ^ 2))
  have := mul_nonneg hTheta13 (L.totalDegree2 ξ).toReal_nonneg
  exact ⟨(pow_le_pow_iff_left₀ (root_mean_square_nonneg _) hm two_ne_zero).1 (by linarith),
    by nlinarith [sq_nonneg (rmsEvalDist L ν z ξ)]⟩
theorem minimizer_norm_le (h : L.IsStrictMinimizer ν ϑ z ξ) (hTheta13 : 0 ≤ ϑ) (hz : ∀ i, norm2 (z i) ≤ m) : norm2 ξ ≤ m := by
  have e := h.correlation_eq_norm_sq
  have := (Finset.expect_le_expect (s := .univ) fun i _ => (le_abs_self _).trans
    ((abs_inner_le_norm_mul_norm (z i) (L.evalAt (ν i) ξ)).trans ((mul_le_mul_of_nonneg_right (hz i)
      (normOf_nonneg _)).trans_eq (by rw [L.norm_evalAt])))).trans_eq (Fintype.expect_const (m * norm2 ξ))
  simp only [EvaluationTransfer.penalizedCorrelation] at e
  nlinarith [mul_nonneg hTheta13 (L.totalDegree2 ξ).toReal_nonneg, normOf_nonneg ξ,
    (normOf_nonneg _).trans (hz (Classical.arbitrary ι))]
theorem rms_eval_box_error_le (hν : HasBoundedFibers ν π) (hR : 0 ≤ R) (hξ : IsBoundedBy ξ R) (hζ : IsBoundedBy ζ R)
    (h₁ : L.totalDegree2 ξ ≠ ∞) (h₂ : L.totalDegree2 ζ ≠ ∞) (hε₀ : 0 ≤ ε)
    (hε : 2 * (π * (2 * R * ((L.totalDegree2 ξ).toReal + (L.totalDegree2 ζ).toReal))) ≤ ε ^ 2) :
    rootMeanSquare (fun i => dist (L.evalAt (ν i) (ξ ⊞₂ ζ)) (L.evalAt (ν i) ξ ⊞₂ L.evalAt (ν i) ζ)) ≤ ε := by
  refine root_mean_square_le_of_mean_sq_le hε₀ ((Finset.expect_le_expect fun i _ => L.dist_evalAt_box_sq_le (ν i) ξ ζ).trans ?_)
  rw [← Finset.mul_expect]
  linarith [L.expect_gram_evalAt_defect_le hν hR hξ hζ h₁ h₂]
theorem height_box_finite_and_subadditive (hξ : IsBoundedBy ξ R) (hζ : IsBoundedBy ζ R) (h₁ : L.totalDegree2 ξ ≠ ∞) (h₂ : L.totalDegree2 ζ ≠ ∞) :
    L.totalDegree2 (ξ ⊞₂ ζ) ≠ ∞ ∧ (L.totalDegree2 (ξ ⊞₂ ζ)).toReal ≤ (L.totalDegree2 ξ).toReal + (L.totalDegree2 ζ).toReal := by
  have top := ENNReal.add_ne_top.2 ⟨h₁, h₂⟩
  exact ⟨ne_top_of_le_ne_top top (L.totalDegree_box_le hξ hζ),
    (ENNReal.toReal_mono top (L.totalDegree_box_le hξ hζ)).trans_eq (ENNReal.toReal_add h₁ h₂)⟩
theorem four_point_height_bound {x : ι → M.F} {χ psi5 : Filtration2 L.S} {β : ℝ} (hν : HasBoundedFibers ν π) (hTheta13 : 0 ≤ ϑ) (hR : 0 ≤ R)
    (hβ : 0 ≤ β) (hz : ∀ i, norm2 (z i) ≤ m) (hχ : IsBoundedBy χ R) (fin : L.totalDegree2 χ ≠ ∞)
    (hx : ∀ i, dist (x i) (L.evalAt (ν i) χ) ≤ β) (h₀ : L.IsStrictMinimizer ν ϑ z psi5) (hPZeroBounded : IsBoundedBy psi5 R)
    (hε₀ : 0 ≤ ε) (hε : 2 * (π * (2 * R * ((L.totalDegree2 χ).toReal + (L.totalDegree2 psi5).toReal))) ≤ ε ^ 2) :
    L.penalizedEnergy ν ϑ (fun i => x i ⊞₂ z i) (χ ⊞₂ psi5) ≤
      L.penalizedEnergy ν ϑ z psi5 + m * (β + ε) + (β + ε) ^ 2 / 2 + ϑ * (L.totalDegree2 χ).toReal := by
  have hg : rmsEvalDist L ν (fun i => x i ⊞₂ z i) (χ ⊞₂ psi5) ≤ rmsEvalDist L ν z psi5 + (β + ε) :=
    (root_mean_square_le_with_error hβ (fun i => dist_nonneg) fun i => by
      linarith [hx i,
        dist_triangle (x i ⊞₂ z i) (L.evalAt (ν i) χ ⊞₂ L.evalAt (ν i) psi5) (L.evalAt (ν i) (χ ⊞₂ psi5)),
        dist_box_eq_of_compatible (x i) (z i) (L.evalAt (ν i) χ) (L.evalAt (ν i) psi5),
        dist_comm (L.evalAt (ν i) (χ ⊞₂ psi5)) (L.evalAt (ν i) χ ⊞₂ L.evalAt (ν i) psi5)]).trans
      (add_le_add le_rfl (add_le_add le_rfl (rms_eval_box_error_le hν hR hχ hPZeroBounded fin h₀.1 hε₀ hε)))
  have hd := mul_le_mul_of_nonneg_left (height_box_finite_and_subadditive hχ hPZeroBounded fin h₀.1).2 hTheta13
  rw [objective_eq_sq_div_two_add_penalty, objective_eq_sq_div_two_add_penalty]
  nlinarith [pow_le_pow_left₀ (root_mean_square_nonneg _) hg 2, mul_le_mul_of_nonneg_right (minimizer_residual_and_height_le h₀ hTheta13 hz).1
    (add_nonneg hβ hε₀), root_mean_square_nonneg fun i => dist (z i) (L.evalAt (ν i) psi5)]
theorem eval_box_error_sq_le_of_orthogonal {x : ι → M.F} {x₀ : M.F} {c₀ : K} {χ psi5 : Filtration2 L.S} {β : ℝ} (hν : HasBoundedFibers ν π)
    (hR : 0 ≤ R) (hχ : IsBoundedBy χ R) (fin : L.totalDegree2 χ ≠ ∞) (hPZeroBounded : IsBoundedBy psi5 R) (hDegreeFinite : L.totalDegree2 psi5 ≠ ∞)
    (hm : norm2 psi5 ≤ m) (hx : ∀ i, dist (L.evalAt (ν i) χ) (x i) ≤ β) (hx₀ : dist (L.evalAt c₀ χ) x₀ ≤ β)
    (trace_zero_on_real_span : ∀ i, pairing2 (L.evalAt (ν i) psi5) (x i) = 0) (hGramZero11 : pairing2 (L.evalAt c₀ psi5) x₀ = 0)
    (hε : 2 * (π * (2 * R * ((L.totalDegree2 χ).toReal + (L.totalDegree2 psi5).toReal))) ≤ ε ^ 2) :
    dist (L.evalAt c₀ (χ ⊞₂ psi5)) (L.evalAt c₀ χ ⊞₂ L.evalAt c₀ psi5) ^ 2 ≤ 4 * m * β + ε ^ 2 := by
  have hEvalGramImp : ∀ c y, dist (L.evalAt c χ) y ≤ β → pairing2 (L.evalAt c psi5) y = 0 →
      |pairing2 (L.evalAt c χ) (L.evalAt c psi5)| ≤ m * β := fun c y hy h => by
    have := abs_inner_sub_le_norm_mul_dist (L.evalAt c psi5) (L.evalAt c χ) y
    rw [h, sub_zero, inner_comm, L.norm_evalAt] at this
    exact this.trans (mul_le_mul hm hy dist_nonneg ((normOf_nonneg psi5).trans hm))
  have low := (Fintype.expect_const (-(m * β) - pairing2 χ psi5)).symm.trans_le (Finset.expect_le_expect
    fun i _ => sub_le_sub_right (abs_le.1 (hEvalGramImp (ν i) (x i) (hx i) (trace_zero_on_real_span i))).1 (pairing2 χ psi5))
  linarith [L.expect_gram_evalAt_defect_le hν hR hχ hPZeroBounded fin hDegreeFinite, L.dist_evalAt_box_sq_le c₀ χ psi5,
    (abs_le.1 (hEvalGramImp c₀ x₀ hx₀ hGramZero11)).2]

end AuxiliaryTheory.PrimeCoordinates.EventMeasure
