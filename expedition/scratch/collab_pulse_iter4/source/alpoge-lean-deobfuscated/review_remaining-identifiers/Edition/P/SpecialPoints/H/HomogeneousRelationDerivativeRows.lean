/- Reading edition
Relates homogeneous polynomial relations among coordinate functions to their derivative
rows, showing powers preserve height domination and that minimal relations force a
nonvanishing distinguished partial derivative somewhere.
-/

import P.SpecialPoints.T.TorsionValueReductionStatements
import P.SpecialPoints.D.DeterminantAndHomogeneousSpanLemmas
import P.PureShimura.W.WronskianCuspSmallnessAndRegularity

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds
open PureShimura2 Matrix MvPolynomial Filter Topology ModelValuationsAndHeights.K
open W (domainComplexDimension reindexRat directionalDeriv)
open scaleFactor5 (isChartAnalyticAt)
variable {D : Datum2} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (domainComplexDimension D) → Vec2 D.n ℂ} {cd : Vec2 D.n ℝ → Fin (domainComplexDimension D) → ℂ} {y : Vec2 D.n ℝ}
  {u : Vec2 D.n ℝ → σ → ℂ} {η : Vec2 D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : Vec2 D.n ℝ → ℂ}
theorem homogeneous_coefficients_eval (h : ∀ o, D.IsAutomorphicForm M w (u · o)) (p : P.IsHomogeneous j) : D.IsAutomorphicForm M (w * j) fun y => eval (u y) P :=
  homogeneous_eval_weighted (wt := 1) (fun o => (mul_one w).symm ▸ h o) p
theorem homogeneous_coefficients_sub (h : D.IsAutomorphicForm M k f) (h' : D.IsAutomorphicForm M k g) : D.IsAutomorphicForm M k fun y => f y - g y :=
  homogeneous_congr (homogeneous_sum2 Finset.univ (F := ![f, fun y => -1 * g y]) fun i _ => (Fin.forall_fin_two
    (p := fun i => D.IsAutomorphicForm M k (![f, fun y => -1 * g y] i))).2 ⟨h, homogeneous_const_mul _ h'⟩ i) fun y _ => by simp [sub_eq_add_neg]
theorem homogeneous_coefficients_coord (h : HasLocalProductExpansion.LaurentPoly D M η w) (i) : D.IsAutomorphicForm M w (η · i) := mul_one w ▸ (h.2 1 (η · i)).2 ⟨X i, isHomogeneous_X _ i, by simp⟩
theorem heightDominated_pow [Fintype κ] {v : Vec2 D.n ℝ → κ → ℂ} (h : Db D w v) (p : 0 < k) : Db D (w * k) fun y i => v y i ^ k :=
  ⟨mul_pos h.1 p, fun j f a => let ⟨C, c⟩ := h.2 (k * j) f (mul_assoc w k j ▸ a); ⟨|C|, fun y m => (c y m).trans (by
    rw [pow_mul]; exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (pow_bounds _ p) j) (by positivity) (abs_nonneg C))⟩⟩
variable (β) in
def row (f : Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) : Fin (domainComplexDimension D + 1) → ℂ := Fin.cons (f y) fun i => directionalDeriv D (β i) f y
variable (c : complementDigitSum D β cd)
include c
theorem sum_pderiv_smul_row_eq_cons [Fintype σ] (h : ∀ o, D.IsHolomorphicAtIdentity (u · o)) (p : P.IsHomogeneous d) (m : y ∈ D.X) :
    ∑ o, eval (u y) (pderiv o P) • row β (u · o) y = Fin.cons (d * eval (u y) P) fun i => directionalDeriv D (β i) (fun x => eval (u x) P) y :=
  funext (Fin.cases ((Finset.sum_apply _ _ _).trans (by simpa [row, mul_comm] using congrArg (eval (u y)) p.sum_X_mul_pderiv))
    fun i => (Finset.sum_apply _ _ _).trans (c.derivation_eval_poly h P m i).symm)
theorem vanishing_polynomial_linear_combination [Fintype σ] (h : ∀ o, D.IsHolomorphicAtIdentity (u · o)) (p : P.IsHomogeneous d) (z : ∀ x ∈ D.X, eval (u x) P = 0) (m : y ∈ D.X) :
    ∑ o, eval (u y) (pderiv o P) • row β (u · o) y = 0 := (sum_pderiv_smul_row_eq_cons c h p m).trans (funext (Fin.cases (mul_eq_zero_of_right _ (z y m))
      fun i => (c.derivation_congr (g := fun _ => 0) z m i).trans (by simp [directionalDeriv])))
theorem exists_pderiv_none_ne_zero {u : Vec2 D.n ℝ → Option (Fin (domainComplexDimension D + 1)) → ℂ} {P} (h : ∀ o, D.IsHolomorphicAtIdentity (u · o)) (p : P.IsHomogeneous d) (n : P ≠ 0)
    (z : ∀ x ∈ D.X, eval (u x) P = 0) (l : ∀ j < d, ∀ Q, Q.IsHomogeneous j → (∀ x ∈ D.X, eval (u x) Q = 0) → Q = 0) (m : y ∈ D.X)
    (w0 : W.directionalJetDet D β (fun x i => u x (some i)) y ≠ 0) : ∃ x ∈ D.X, eval (u x) (pderiv none P) ≠ 0 := by
  by_contra! b
  refine n (eq_zero_of_eval_eq_zero_of_pderiv_eq_zero p (z y m) fun d0 o => l _ (Nat.sub_one_lt d0.ne') _ p.pderiv (o.rec b fun i => ?_))
  refine (c.eq_zero_of_eventually_zero_convex (analytic_eval (RingHom.id ℂ) h _) (c.wronskian_holomorphic fun i => h (some i)) fun x q => coeff_mul_det_eq_zero_of_relation (ρ := fun i => row β (u · (some i)) x)
    (a := fun i => eval (u x) (pderiv (some i) P)) ?_ i).resolve_right fun t => w0 (t y m)
  simpa only [Fintype.sum_option, b x q, zero_smul, zero_add] using vanishing_polynomial_linear_combination c h p z q
end PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds
