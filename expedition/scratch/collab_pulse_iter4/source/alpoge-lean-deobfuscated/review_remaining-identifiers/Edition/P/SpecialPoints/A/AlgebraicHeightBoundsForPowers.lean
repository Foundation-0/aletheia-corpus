/- Reading edition
Establishes that bounded algebraic height is preserved, with a raised level, by polynomial
evaluation, derivatives, determinant powers, products of negated entries, roots and
coordinatewise powers.
-/

import P.SpecialPoints.S.SmallPointActionBoundedness
import P.SpecialPoints.S.ScaleBoundsForLieDomainOperations

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds
open PureShimura2 PureShimuraBounds2.K Matrix MvPolynomial
variable {σ κ ι β : Type} [Fintype σ] [Fintype κ] {Z j n w : ℕ} (z : ScaleAtLeast65536 Z) {P : MvPolynomial σ ℂ}
include z
theorem height_bound_eval (l : Fintype.card σ ≤ Z) (p : productCoeff Z P) {x : σ → ℂ} (s : ∀ i, flagWeightsSatisfy Z (x i)) : flagWeightsSatisfy (A 1 Z) (eval x P) := by
  classical
  have : levelPowerOperator (hFrame7 z) (Fintype.card σ) 0 := ⟨l⟩
  have : smallCols ℂ (hFrame7 z) x 0 := ⟨fun i => s i.1⟩
  have := Place2.eval_poly (s := hFrame7 z) p
  exact weight_mono4 (K.degreeBlock (K := ℂ) (hFrame7 z) 99 (b := eval x P) (by decide) ()) (double_ack_level_le_ack_six z 99)
theorem polynomial_bound_pderiv (p : productCoeff Z P) (o : σ) : productCoeff (A 1 Z) (pderiv o P) :=
  AlgebraicHeight.permutation_expansion_mono (FieldClosureComparison.bounded_derivative_coeff p (le_trans (by decide) z) o) (((hFrame7 z).intStep 0 4).trans (double_ack_level_le_ack_six z 1))
theorem bounded_prod_neg_pow (l : n ≤ Z) (l' : w ≤ Z) {b : Fin n → ℂ} (s : ∀ i, flagWeightsSatisfy Z (b i)) : flagWeightsSatisfy (A 1 Z) ((∏ i, (0 - b i)) ^ w) := by
  have : levelPowerOperator (hFrame7 z) n 0 := ⟨l⟩
  have : levelPowerOperator (hFrame7 z) w 0 := ⟨l'⟩
  have : ∀ i, smallCols ℂ (hFrame7 z) (b i) 0 := fun i => ⟨fun _ => s i⟩
  exact weight_mono4 (K.degreeBlock (K := ℂ) (hFrame7 z) 99 (b := (∏ i, (0 - b i)) ^ w) (by decide) ()) (double_ack_level_le_ack_six z 99)
theorem bounded_det_pow (l : n ≤ Z) (l' : w ≤ Z) {a : Matrix (Fin n) (Fin n) ℂ} (s : ∀ i k, flagWeightsSatisfy Z (a i k)) : flagWeightsSatisfy (A 1 Z) (a.det ^ w) := by
  have : levelPowerOperator (hFrame7 z) n 0 := ⟨l⟩
  have : levelPowerOperator (hFrame7 z) w 0 := ⟨l'⟩
  have : smallCols ℂ (hFrame7 z) a 0 := ⟨fun i => s i.1 i.2.1⟩
  exact weight_mono4 (K.degreeBlock (K := ℂ) (hFrame7 z) 99 (b := a.det ^ w) (by decide) ()) (double_ack_level_le_ack_six z 99)
theorem height_bound_of_mul_fourth_pow_eq_one (p : 0 < w) (l : w ≤ Z) {t u : ℂ} (s : flagWeightsSatisfy Z u) (e : t ^ w = u) : flagWeightsSatisfy (A 2 Z) t := by
  have : levelPowerOperator (hFrame7 z) w 0 := ⟨l⟩
  have : smallCols ℂ (hFrame7 z) u 0 := ⟨fun _ => s⟩
  have hRootSmooth : ArithmeticCompatibleForms ℂ ((hFrame7 z).affineLineGrading 99) fun p : Unit × ℂ => p.2 ^ w - u := bracket2 _ 99
  have n : ∃ t : ℂ, t ^ w - u ≠ 0 := (eq_or_ne u 0).elim (fun q => ⟨1, by simp [q]⟩) fun q => ⟨0, by simp [q, p.ne']⟩
  exact weight_mono4 (everyAtom.coordinate_height_transfer.1 Unit ℂ _ ((hFrame7 z).exists_model_with_given_periods 99) (Nat.zero_le _) (le_affineLineGrading_of_le _ _ 99) () t (·.elim) (dependent_of_nontrivial_root hRootSmooth (sub_eq_zero.2 e) n) ())
    ((ack_monotone 1 (double_ack_level_le_ack_six z 99)).trans_eq (ack_iterate_comp 1 1 Z))
omit [Fintype κ] in
theorem pow_coords_bound (l : w ≤ Z) {x : κ → ℂ} (h : HasBoundedProjectiveCoords Z x) : HasBoundedProjectiveCoords (A 1 Z) fun i => x i ^ w :=
  let ⟨s, a, b⟩ := h.2
  ⟨fun e => h.1 (funext fun i => eq_zero_of_pow_eq_zero (congrFun e i)), s ^ w, pow_ne_zero _ a, fun i => by
    have := bounded_det_pow z (n := 1) (le_trans (by decide) z) l (a := of fun _ _ => s * x i) fun _ _ => b i
    rwa [det_fin_one, of_apply, mul_pow] at this⟩
end PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds
