/- Reading edition
Establishes power estimates and monotonicity rules for bounded data, then derives bounds
for Killing matrix entries, algebraic degrees and rational denominators.
-/

import P.SpecialPoints.I.IntegralDescentBoundStatements
import P.SpecialPoints.A.AckermannBoundMonotonicity
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly
import P.SpecialPoints.P.PredicateBoundsAndQuantifierRules
import P.SpecialPoints.I.IteratedGrowthBoundConversions
import P.AdditionalResults.T.TowerAndAckermannComparisons

set_option autoImplicit false
namespace PureShimuraBounds2.Ackermann2
open PureShimura2 Setup6
variable {R R' a b j x : ℕ} {F : ℕ → ℕ} {D : Datum2}
theorem criterion_of_coordinate_denominators (h : a ≤ A j R) : a ≤ (x + 2) ^ A j R := h.trans (Nat.lt_pow_self (by omega)).le
theorem le_shifted_pow_of_exponent_le {c : ℕ} (h : a ≤ (x + 2) ^ c) (l : c ≤ b) : a ≤ (x + 2) ^ b := h.trans (Nat.pow_le_pow_right (by omega) l)
section
variable (exists_model_with_given_periods : ScaleAtLeast65536 R)
include exists_model_with_given_periods
theorem le_triple_iterate_of_tower_bound (h : a ≤ GrowthBounds.E j R) (l : j ≤ 999 := by decide) : a ≤ A 3 R :=
  h.trans ((GrowthBounds.iterate_le_ack_five (lt_ack_right 5 R).le j).trans ((ack_le_ack (Nat.le_succ 5)
    (up (Setup6.ad exists_model_with_given_periods (j := 0) le_rfl (constantLift exists_model_with_given_periods (by omega))) : _ ≤ A 2 R)).trans_eq A_succ_eq.symm))
theorem self_le_shifted_ack_pow : x ≤ (x + 2) ^ A j R := (Nat.le_add_right x 2).trans (Nat.le_self_pow (Nat.ne_of_gt (constantLift exists_model_with_given_periods (by decide))) _)
theorem auxWidth (p : a ≤ (x + 2) ^ A j R) (q : b ≤ (x + 2) ^ A j R) : a + b ≤ (x + 2) ^ A (j + 1) R :=
  le_shifted_pow_of_exponent_le (c := A j R + 1) (by rw [pow_succ, mul_add]; omega) (Setup6.ad exists_model_with_given_periods le_rfl (constantLift exists_model_with_given_periods (by decide)))
theorem mul_le_shifted_ack_pow (p : a ≤ (x + 2) ^ A j R) (q : b ≤ (x + 2) ^ A j R) : a * b ≤ (x + 2) ^ A (j + 1) R :=
  le_shifted_pow_of_exponent_le ((Nat.mul_le_mul p q).trans_eq (pow_add ..).symm) (Setup6.ad exists_model_with_given_periods le_rfl le_rfl)
theorem cartan_form_lie_y (p : a ≤ (x + 2) ^ A j R) (q : b ≤ A j R) : a ^ b ≤ (x + 2) ^ A (j + 1) R :=
  le_shifted_pow_of_exponent_le ((Nat.pow_le_pow_left p b).trans_eq (pow_mul ..).symm) (segmentProfile exists_model_with_given_periods le_rfl q)
end
theorem le_apply_of_ground_relation (g : MonotoneWithAckermannLowerBound F) (R : ℕ) : R ≤ F R := (standardProductBasis le_rfl).trans (g.le R)
theorem ground_le_iterated_scale (g : MonotoneWithAckermannLowerBound F) (i R : ℕ) : R ≤ F^[i] R := Function.id_le_iterate_of_id_le (le_apply_of_ground_relation g) i R
theorem ackIterate_le_iterate (g : MonotoneWithAckermannLowerBound F) (i R : ℕ) : A (9 * i) R ≤ F^[i] R := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [Function.iterate_succ_apply', mul_add, add_comm, ← A_comp_eq_add]; exact (g.le _).trans (g.mono h)
theorem outputMatrix (g : MonotoneWithAckermannLowerBound F) {i : ℕ} (h : a ≤ A j (F^[i] R)) (l : j ≤ 450 := by decide) (l' : i ≤ 49 := by decide) : a ≤ hxPolar F R :=
  (up h l).trans ((ackIterate_le_iterate g 50 _).trans ((Function.iterate_add_apply F 50 i R).ge.trans
    (Function.monotone_iterate_of_id_le (le_apply_of_ground_relation g) (by omega) R)))
theorem bounded_coords_mono3 {K β : Type} [Field K] [FiniteCoords K β] {z : β} (h : hasBoundedCoords K R z) (l : R ≤ R') : hasBoundedCoords K R' z := fun i => AlgebraicHeight.alg_bound_mono (h i) l
theorem matrix_height_bound_mono2 {σ τ : Type} {α : Matrix σ τ ℚ} (h : ReducedFourVertexData R α) (l : R ≤ R') : ReducedFourVertexData R' α := fun i k => AlgebraicHeight.alg_bound_mono (h i k) l
theorem bounded_datum_mono4 (h : isBoundedDatum D R) (l : R ≤ R') : isBoundedDatum D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i k m => (h.2.1.2 i k m).trans (Nat.cast_le.2 l)⟩, bounded_coords_mono3 h.2.2 l⟩
theorem size_at_most_of_bounded_datum (h : isBoundedDatum D R) : Setup6.SizeAtMost2 D R := ⟨h.2.1.1, fun i k m => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h.2.1.2 i k m))⟩
theorem size_at_most_mono (h : Setup6.SizeAtMost2 D R) (l : R ≤ R') : Setup6.SizeAtMost2 D R' := ⟨h.1.trans l, fun i k m => (h.2 i k m).trans l⟩
theorem abs_killing_matrix_entry_le3 (h : Setup6.SizeAtMost2 D R) (i k) : |killingMatrix2 D.L ℤ i k| ≤ (D.n * (D.n * (R * R)) : ℕ) := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h.2 i j k)
  have s : ∀ (f : Fin D.n → ℤ) (x : ℕ), (∀ i, |f i| ≤ x) → |∑ i, f i| ≤ (D.n * x : ℕ) := fun f x p =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp))
  exact s _ _ fun a => s _ (R * R) fun b =>
    (abs_mul _ _).trans_le ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))
theorem is_integral_rat_of_height_bound {z : ℂ} (h : flagWeightsSatisfy R z) : IsIntegral ℚ z := let ⟨P, p0, _, _, hBoxOrth⟩ := h
  IsAlgebraic.isIntegral ⟨_, (Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ) Int.cast_injective).2 p0,
    (Polynomial.aeval_map_algebraMap ℚ z P).trans hBoxOrth⟩
theorem adjoin_finrank_le_of_bounded {z : ℂ} (h : flagWeightsSatisfy R z) : Module.finrank ℚ (IntermediateField.adjoin ℚ {z}) ≤ R := by
  rw [IntermediateField.adjoin.finrank (is_integral_rat_of_height_bound h)]
  obtain ⟨P, p0, pd, -, hBoxOrth⟩ := h
  exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ z ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ)
    Int.cast_injective).2 p0) ((Polynomial.aeval_map_algebraMap ℚ z P).trans hBoxOrth))).trans (Polynomial.natDegree_map_le.trans pd)
theorem den_and_abs_num_le_of_height_bound {q : ℚ} (h : flagWeightsSatisfy R q) : q.den ≤ R ∧ |q.num| ≤ R := (K.everyAtom.algebraic_height_properties R q (K.EqualityExpansion.height_bound_map (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl
theorem exists_bounded_int_eq_factorial_mul {q : ℚ} (h : flagWeightsSatisfy R q) : ∃ m : ℤ, (m : ℚ) = R.factorial * q ∧ |m| ≤ (R.factorial * R : ℕ) := by
  obtain ⟨e, he⟩ := Nat.dvd_factorial q.den_pos (den_and_abs_num_le_of_height_bound h).1
  refine ⟨e * q.num, by rw [he]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm], ?_⟩
  rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.2 (he ▸ Nat.le_mul_of_pos_left e q.den_pos)) (den_and_abs_num_le_of_height_bound h).2 (abs_nonneg _) (Nat.cast_nonneg _)
end PureShimuraBounds2.Ackermann2
