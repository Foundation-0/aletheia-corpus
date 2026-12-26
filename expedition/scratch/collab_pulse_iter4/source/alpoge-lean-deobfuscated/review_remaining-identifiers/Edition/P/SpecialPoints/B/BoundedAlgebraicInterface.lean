/- Reading edition
Restates the bounded-height algebraic number and bounded polynomial closure lemmas through
wrapper predicates, and bounds short iterates of the growth function by a single
Ackermann-type step for large parameters.
-/

import P.SpecialPoints.A.AckermannGrowthAndDefinableCoordinates
import P.SpecialPoints.A.AlgebraicHeightCalculus

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.AlgebraicHeight
open MvPolynomial

theorem iterate_le_A_one_of_four_mul_le {k R : ℕ} (h : 4 * k ≤ R) : scale2^[k] R ≤ A 1 R :=
    (ground_iterate_mono_count h).trans (ack_le_ack (by omega) le_rfl)
theorem iterate_le_A_one_of_large {k R : ℕ} (b : ScaleAtLeast65536 R) (h : k ≤ 16384 := by omega) :
    scale2^[k] R ≤ A 1 R := iterate_le_A_one_of_four_mul_le (by unfold ScaleAtLeast65536 at b; omega)
section
variable {K σ τ α : Type} [CommRing K] {R R' : ℕ} {x y : K} {P Q : MvPolynomial σ K} {s : Finset α}
theorem alg_bound_mono (h : flagWeightsSatisfy R x) (l : R ≤ R') : flagWeightsSatisfy R' x := Condition.mono h l
theorem one_le_of_bounded (h : flagWeightsSatisfy R x) : 1 ≤ R := Condition.scaled_adjoint_product_nonneg h
theorem of_int_cast_abs_le {c : ℤ} (h : |c| ≤ R) (p : 1 ≤ R) : flagWeightsSatisfy R (c : K) := of_int_abs_le h p
theorem bounded_zero3 (p : 1 ≤ R) : flagWeightsSatisfy R (0 : K) := zero_bound2 p
theorem bounded_add4 (h : flagWeightsSatisfy R x) (h' : flagWeightsSatisfy R y) (l : 2 ≤ R) :
    flagWeightsSatisfy (scale2^[4] R) (x + y) := Condition.add h h' l
theorem bounded_mul6 (h : flagWeightsSatisfy R x) (h' : flagWeightsSatisfy R y) (l : 2 ≤ R) :
    flagWeightsSatisfy (scale2^[4] R) (x * y) := Condition.mul h h' l
theorem bounded_sum4 {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, flagWeightsSatisfy R (f a)) :
    flagWeightsSatisfy (scale2^[4] R) (∑ a ∈ s, f a) := sum_bound c h
theorem bounded_prod3 {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, flagWeightsSatisfy R (f a)) :
    flagWeightsSatisfy (scale2^[4] R) (∏ a ∈ s, f a) := prod_bound c h
theorem permutation_expansion_mono (h : productCoeff R P) (l : R ≤ R') : productCoeff R' P := SubFamily.mono h l
theorem boundedPoly_C (h : flagWeightsSatisfy R x) : productCoeff R (C x : MvPolynomial σ K) := subFamily_C h
theorem poly_bound_X (l : 1 ≤ R) (i : σ) : productCoeff R (X i : MvPolynomial σ K) := subFamily_X l i
theorem poly_bound_sum_monomials {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, productCoeff R (f a)) :
    productCoeff (scale2^[4] R) (∑ a ∈ s, f a) := subFamily_sum c h
variable [Fintype σ] (n : Fintype.card σ ≤ R)
include n
theorem boundedPoly_prod {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, productCoeff R (f a)) :
    productCoeff (scale2^[8] R) (∏ a ∈ s, f a) :=
  subFamily_prod n c h
theorem boundedPoly_mul (h : productCoeff R P) (h' : productCoeff R Q) (l : 2 ≤ R) : productCoeff (scale2^[8] R)
    (P * Q) := SubFamily.mul n h h' l
theorem boundedPoly_bind [Fintype τ] (n' : Fintype.card τ ≤ R) (l : 2 ≤ R) {f : τ → MvPolynomial σ K} {T : MvPolynomial τ K}
    (h : ∀ i, productCoeff R (f i)) (t : productCoeff R T) : productCoeff (scale2^[28] R) (bind₁ f T) := subFamily_bind n n' l h t
end
variable {K : Type} [Field K] {R : ℕ} {z : K}
theorem bounded_inv (h : flagWeightsSatisfy R z) : flagWeightsSatisfy R z⁻¹ := Condition.inv2 h
theorem bounded_of_root {p : Polynomial K} (l : 2 ≤ R) (p0 : p ≠ 0) (d : p.natDegree ≤ R) (h : ∀ i,
    flagWeightsSatisfy R (p.coeff i)) (e : p.eval z = 0) :
    flagWeightsSatisfy (scale2^[8] R) z := of_root_of_bounded_poly l p0 d h e

end PureShimuraBounds2.AlgebraicHeight
