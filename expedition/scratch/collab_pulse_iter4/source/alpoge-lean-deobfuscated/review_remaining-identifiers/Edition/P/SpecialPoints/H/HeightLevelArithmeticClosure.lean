/- Reading edition
Proves bounded-height algebraic numbers are closed under arithmetic, determinants and
polynomial evaluation at raised levels, gives monotonicity in the level, and defines
polynomial growth bounds for functions.
-/

import P.SpecialPoints.Z.ZilberPinkCoreStatementFamily
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.SpecialPoints.S.ScaleBoundsForLieDomainOperations

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.heightSubmodule
open Matrix MvPolynomial PureShimura2 PureShimura2.Datum2 Setup6 PureShimuraBounds2.K
open PureShimura2.heightSubmodule (ratMatrixToComplex)
variable {R R' j k n : ℕ} {a b : ℂ} {σ : Type}
theorem height_bound_iterate (h : flagWeightsSatisfy R a) : flagWeightsSatisfy (A j R) a := height_bound_mono6 h (standardProductBasis le_rfl)
theorem idealUnit (h : flagWeightsSatisfy (A j R) a) (e : j ≤ k := by decide) : flagWeightsSatisfy (A k R) a := height_bound_mono6 h (ack_iterate_mono_index e)
theorem mul_le_pow_add4 {P : MvPolynomial σ ℂ} (h : productCoeff (A j R) P) (e : j ≤ k := by decide) : productCoeff (A k R) P := AlgebraicHeight.permutation_expansion_mono h (ack_iterate_mono_index e)
theorem scale_le_next_iterate (B : ScaleAtLeast65536 (A j R)) (i : ℕ) (h : i ≤ 9999 := by omega) : (hFrame7 B).affineLineGrading i ≤ A (j + 1) R := (double_ack_level_le_ack_six B i h).trans_eq A_succ_eq.symm
section
variable (B : ScaleAtLeast65536 R)
include B
theorem matchesActivity_rho (p : flagWeightsSatisfy (A j R) a) (q : flagWeightsSatisfy (A j R) b) : flagWeightsSatisfy (A (j + 1) R) (a * b) :=
  height_bound_mono6 (AlgebraicHeight.bounded_mul6 p q (constantLift B (by decide))) (((hFrame7 (hundred_le_lam B (j := j))).intStep 0 4).trans (scale_le_next_iterate _ 1))
theorem weights_div (p : flagWeightsSatisfy (A j R) a) (q : flagWeightsSatisfy (A j R) b) : flagWeightsSatisfy (A (j + 1) R) (a / b) := (div_eq_mul_inv a b).symm ▸ matchesActivity_rho B p (AlgebraicHeight.bounded_inv q)
theorem bounded_sub9 (p : flagWeightsSatisfy (A j R) a) (q : flagWeightsSatisfy (A j R) b) : flagWeightsSatisfy (A (j + 1) R) (a - b) := by
  have : smallCols ℂ (hFrame7 (hundred_le_lam B (j := j))) a 0 := ⟨fun _ => p⟩
  have : smallCols ℂ (hFrame7 (hundred_le_lam B (j := j))) b 0 := ⟨fun _ => q⟩
  exact height_bound_mono6 ((PureShimuraBounds2.K.degreeBlock (K := ℂ) (hFrame7 (hundred_le_lam B (j := j))) 30 (b := a - b) :) ()) (scale_le_next_iterate _ 30)
theorem IsPadicLimit (p : flagWeightsSatisfy (A j R) a) (q : n ≤ A j R) : flagWeightsSatisfy (A (j + 1) R) (a ^ n) := by
  have := AlgebraicHeight.bounded_prod3 (s := Finset.range n) ((Finset.card_range n).trans_le q) fun _ _ => p
  rw [Finset.prod_const, Finset.card_range] at this
  exact height_bound_mono6 this (((hFrame7 (hundred_le_lam B (j := j))).intStep 0 4).trans (scale_le_next_iterate _ 1))
theorem polynomial_bound_const_mul {P : MvPolynomial σ ℂ} (p : flagWeightsSatisfy (A j R) a) (q : productCoeff (A j R) P) : productCoeff (A (j + 1) R) (C a * P) :=
  ⟨(smul_eq_C_mul P a ▸ totalDegree_smul_le a P).trans (up q.1 j.le_succ), fun m => (coeff_C_mul m a P).symm ▸ matchesActivity_rho B p (q.2 m)⟩
theorem height_bound_coord_div_coord {x : σ → ℂ} (h : ThetaCoordinateBounds.HasBoundedProjectiveCoords R x) (i i' : σ) : flagWeightsSatisfy (A 1 R) (x i / x i') :=
  let ⟨_, _, s, e⟩ := h; mul_div_mul_left _ _ s ▸ weights_div B (j := 0) (e i) (e i')
variable [Fintype σ] (c : Fintype.card σ ≤ A j R)
include c
theorem height_bound_eval2 {P : MvPolynomial σ ℂ} {v : σ → ℂ} (p : productCoeff (A j R) P) (q : ∀ i, flagWeightsSatisfy (A j R) (v i)) : flagWeightsSatisfy (A (j + 1) R) (eval v P) := by
  classical
  have : levelPowerOperator (hFrame7 (hundred_le_lam B (j := j))) (Fintype.card σ) 0 := ⟨c⟩
  have : smallCols ℂ (hFrame7 (hundred_le_lam B (j := j))) v 0 := ⟨fun i => q i.1⟩
  have := Place2.eval_poly (s := hFrame7 (hundred_le_lam B (j := j))) p
  exact height_bound_mono6 ((PureShimuraBounds2.K.degreeBlock (K := ℂ) (hFrame7 (hundred_le_lam B (j := j))) 30 (b := eval v P) :) ()) (scale_le_next_iterate _ 30)
theorem height_bound_det2 [DecidableEq σ] {M : Matrix σ σ ℂ} (q : ∀ i l, flagWeightsSatisfy (A j R) (M i l)) : flagWeightsSatisfy (A (j + 1) R) M.det := by
  have : levelPowerOperator (hFrame7 (hundred_le_lam B (j := j))) (Fintype.card σ) 0 := ⟨c⟩
  have : smallCols ℂ (hFrame7 (hundred_le_lam B (j := j))) M 0 := ⟨fun i => q i.1 i.2.1⟩
  exact height_bound_mono6 ((PureShimuraBounds2.K.degreeBlock (K := ℂ) (hFrame7 (hundred_le_lam B (j := j))) 30 (b := M.det) :) ()) (scale_le_next_iterate _ 30)
end
variable {D : Datum2} {y : Vec2 D.n ℝ}
theorem bounded_projector_entries (h : isBoundedDatum D R) (q : hasBoundedCoords ℝ R y) (i l) : flagWeightsSatisfy (A 2 R) (D.bracket2 y i l) ∧ flagWeightsSatisfy (A 2 R) (D.pm y i l) := by
  have : BoxRow (hFrame7 h.1) D.L 0 := ⟨h.2.1⟩
  have : smallCols ℝ (hFrame7 h.1) y 0 := ⟨q⟩
  exact ⟨(everyAtom.coordinate_height_transfer.2.2 _ _ (hundred_le_lam h.1 (j := 1))).2 fun x => AlgebraicHeight.alg_bound_mono ((PureShimuraBounds2.K.degreeBlock (K := ℝ) (hFrame7 h.1) 30 (b := D.bracket2 y) :) (i, l, x)) (double_ack_level_le_ack_six _ 30),
    (everyAtom.coordinate_height_transfer.2.2 _ _ (hundred_le_lam h.1 (j := 1))).2 fun x => AlgebraicHeight.alg_bound_mono ((PureShimuraBounds2.K.degreeBlock (K := ℝ) (hFrame7 h.1) 30 (b := D.pm y) :) (i, l, x)) (double_ack_level_le_ack_six _ 30)⟩
theorem bounded_det_one_add (h : isBoundedDatum D R) (q : hasBoundedCoords ℝ R y) {α : SquareMatrix D.n ℚ} (s : ReducedFourVertexData R α) : flagWeightsSatisfy (A 3 R) (1 + (ratMatrixToComplex α - 1) * D.pm y).det := by
  have B := hundred_le_lam h.1 (j := 2)
  have : levelPowerOperator (hFrame7 B) D.n 0 := ⟨standardProductBasis h.2.1.1⟩
  have : smallCols ℂ (hFrame7 B) (D.pm y) 0 := ⟨fun i => (bounded_projector_entries h q i.1 i.2.1).2⟩
  have : smallCols ℂ (hFrame7 B) (ratMatrixToComplex α) 0 := ⟨fun i => height_bound_iterate (P.height_bound_map (Rat.castHom ℂ) (s i.1 i.2.1))⟩
  exact height_bound_mono6 ((PureShimuraBounds2.K.degreeBlock (K := ℂ) (hFrame7 B) 30 (b := (1 + (ratMatrixToComplex α - 1) * D.pm y).det) :) ()) (scale_le_next_iterate _ 30)

theorem adjoin_bounded_elements_mono (e : R ≤ R') : ValuedField R ≤ ValuedField R' := IntermediateField.adjoin.mono _ _ _ fun _ h => height_bound_mono6 h e
theorem HasBoundedDegreeAndSpanningSet.up {K} (h : HasBoundedDegreeAndSpanningSet K R) (e : R ≤ R') : HasBoundedDegreeAndSpanningSet K R' := ⟨h.1, h.2.1.trans e, h.2.2.imp fun _ h => ⟨h.1.trans e, h.2⟩⟩
theorem extendedDegree.up {K K' q} {α g : SquareMatrix n ℚ} (h : extendedDegree K q α g) (e : K ≤ K') : extendedDegree K' q α g := fun v μ u =>
  (h v μ u).imp fun _ h => ⟨⟨e h.1.1, h.1.2⟩, h.2⟩
theorem bounded_datum_mono3 (h : isBoundedDatum D R) (e : R ≤ R') : isBoundedDatum D R' :=
  ⟨h.1.trans e, ⟨h.2.1.1.trans e, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 e)⟩, fun i => AlgebraicHeight.alg_bound_mono (h.2.2 i) e⟩
theorem fiberTranslation_mono (h : ThetaCoordinateBounds.fiberTranslationCentralizer D R y) (e : R ≤ R') : ThetaCoordinateBounds.fiberTranslationCentralizer D R' y := ⟨h.1, fun i => AlgebraicHeight.alg_bound_mono (h.2 i) e⟩

def IsPowerBounded2 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
variable {c c' : ℕ} {f g : ℕ → ℕ}
theorem IsPowerBounded2.const (n : ℕ) : IsPowerBounded2 n fun _ => n := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem IsPowerBounded2.id2 : IsPowerBounded2 1 fun X => X := fun _ _ => (pow_one _).ge
theorem IsPowerBounded2.mul (h : IsPowerBounded2 c f) (h' : IsPowerBounded2 c' g) : IsPowerBounded2 (c + c') fun X => f X * g X := fun X l =>
  (Nat.mul_le_mul (h X l) (h' X l)).trans_eq (pow_add ..).symm
theorem IsPowerBounded2.add (h : IsPowerBounded2 c f) (h' : IsPowerBounded2 c' g) : IsPowerBounded2 (c + c' + 1) fun X => f X + g X := fun X l => by
  have u := (h X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c'))
  have v := (h' X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left c' c))
  rw [pow_succ]; nlinarith
theorem IsPowerBounded2.pow (h : IsPowerBounded2 c f) (n : ℕ) : IsPowerBounded2 (c * n) fun X => f X ^ n := fun X l => pow_mul X c n ▸ Nat.pow_le_pow_left (h X l) n
end PureShimuraBounds2.heightSubmodule
