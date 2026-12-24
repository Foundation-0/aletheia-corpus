/- Reading edition
Counts complex numbers of bounded height and roots of specialized coefficient-bounded
polynomials, giving iterated tensor-power bounds and relating these root sets to countable
equivalence classes of fibers.
-/

import P.SpecialPoints.E.EquivalenceExtensionViaClosures
import P.SpecialPoints.U.UncountableFibersAndRootSets

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.FieldClosureComparison
open Set AlgebraicHeight MvPolynomial
attribute [local irreducible] scale2
variable {K : Type} [Field K] {R x : ℕ}
theorem productCoeff_sub {σ : Type} {P Q : MvPolynomial σ K} (p : productCoeff R P) (q : productCoeff R Q) (o : 2 ≤ R) : productCoeff (scale2^[8] R) (P - Q) :=
  ⟨(totalDegree_sub P Q).trans ((max_le p.1 q.1).trans (ground_le_iterated_scale 8 R)), fun m => by
    have g := (bounded_height_filtration (K := K) o).st
    rw [sub_eq_add_neg]
    exact ((g 1 _ (g 0 _ (p.2 m)).1).2.2 _ (g 0 _ (q.2 m)).2.1).1⟩
theorem bounded_derivative_coeff {σ : Type} [Fintype σ] {P : MvPolynomial σ K} (p : productCoeff R P) (o : 2 ≤ R) (i : σ) : productCoeff (scale2^[4] R) (pderiv i P) :=
  ⟨(totalDegree_pderiv_le9 i P).trans (p.1.trans (ground_le_iterated_scale 4 R)), fun m => by
    rw [coeff_pderiv]
    by_cases h : m + Finsupp.single i 1 ∈ P.support
    · have := exponent_le_of_total_degree_le4 p.1 h i
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
      exact bounded_mul6 (p.2 _) (by simpa using of_int_cast_abs_le (K := K) (c := m i + 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega : 1 ≤ R)) o
    · rw [notMem_support_iff.1 h, zero_mul]; exact bounded_zero3 ((by omega : 1 ≤ R).trans (ground_le_iterated_scale 4 R))⟩
theorem mul_le_tensor_pow {a b : ℕ} (p : a ≤ x) (q : b ≤ x) : a * b ≤ scale2 x := (Nat.mul_le_mul (by omega) (by omega)).trans (square_le_bound x)
variable {T : thetaChar K} {α β : Type} [FiniteCoords K α] [FiniteCoords K β] {w : T.W} (a : α)
def baseDim (R : ℕ) (a : α) : Set (Polynomial K) := toFamily2 (FiniteCoords.e a) '' {P | productCoeff R P}
theorem eval_specialize_eq_ev (P : MvPolynomial (FiniteCoords.ι K (α × K)) K) (t : K) : (toFamily2 (FiniteCoords.e a) P).eval t = PureShimuraBounds2.ev (a, t) P :=
  (exists_coordinate_polynomial _ P t).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
variable {a} in
theorem roots_mono_of_le {R' : ℕ} (l : R ≤ R') : exists_finite_fiber_values (K := K) (baseDim R a) ⊆ exists_finite_fiber_values (baseDim R' a) := fun _ ⟨f, ⟨P, p, e⟩, h⟩ => ⟨f, ⟨P, permutation_expansion_mono p l, e⟩, h⟩
variable [CharZero K]
theorem dependent_of_nontrivial_root {b : β} (h : ∀ j, FiniteCoords.e (K := K) b j ∈ exists_finite_fiber_values (baseDim R a)) : firstRadius K R a b := fun j => by
  obtain ⟨_, ⟨P, p, rfl⟩, o, e⟩ := h j
  exact ⟨P, p, eval_specialize_eq_ev a P _ ▸ e, (not_forall.1 (mt (Polynomial.zero_of_eval_zero _) o)).imp fun t n => eval_specialize_eq_ev a P t ▸ n⟩
theorem card_bounded_height_le (R : ℕ) : {z : K | flagWeightsSatisfy R z}.ncard ≤ scale2^[3] R := by
  have f := Poly2.fin (d := R) (finite_Icc (-R : ℤ) R)
  have t := root_set_finite_card_le (f.image (Polynomial.map (algebraMap ℤ K)))
  have := square_le_bound R
  have s : {z : K | flagWeightsSatisfy R z} ⊆ exists_finite_fiber_values (Polynomial.map (algebraMap ℤ K) '' Poly2 R (Icc (-R : ℤ) R)) := fun z ⟨P, o, d, c, e⟩ =>
    ⟨_, ⟨P, ⟨d, fun i => abs_le.1 (c i)⟩, rfl⟩, (Polynomial.map_ne_zero_iff (algebraMap ℤ K).injective_int).2 o,
      (Polynomial.eval_map_algebraMap P z).trans e⟩
  refine (ncard_le_ncard s t.1).trans ((t.2 R (by
      rintro _ ⟨P, p, rfl⟩; exact Polynomial.natDegree_map_le.trans p.1)).trans (mul_le_tensor_pow ((ncard_image_le f).trans
        ((card_bounded_polys_le2 (finite_Icc _ _) R).trans (twice_pow_le (x := scale2 R) ?_ (by nlinarith)))) (ground_le_iterated_scale 2 R)))
  rw [← Finset.coe_Icc, ncard_coe_finset, Int.card_Icc]
  have : 2 * R ≤ scale2 R := by nlinarith
  omega
theorem bounded_roots_finite_card_le (c : lexKey K α ≤ R) : (baseDim (K := K) R a).Finite ∧ (exists_finite_fiber_values (K := K) (baseDim R a)).ncard ≤ scale2^[5] R := by
  obtain ⟨f, n⟩ := finite_and_ncard_bounded_polynomials (σ := FiniteCoords.ι K α ⊕ Unit) (finite_bounded_algebraic (K := K) R) R
  exact ⟨f.image _, ((root_set_finite_card_le (f.image _)).2 R (by rintro _ ⟨P, p, rfl⟩; exact (natDegree_specialize_le _ P).trans p.1)).trans (mul_le_tensor_pow
    ((ncard_image_le f).trans (n.trans (twice_pow_le ((card_bounded_height_le R).trans (Nat.le_add_right _ 2)) ((twice_pow_le (x := R) (by omega)
      (by rw [Fintype.card_sum]; exact add_le_add c (by simp))).trans ((ground_le_iterated_scale 2 _).trans (Nat.le_add_right _ 2)))))) (ground_le_iterated_scale 4 R))⟩
theorem one2 (o : One (T.r w)) (l : 45 ≤ x) (c : lexKey K α < x) (z : K) :
    (z ∈ exists_finite_fiber_values (baseDim (ack 4 (ack 4 x)) a) ∨ ¬ {z' | Eqv T x w (a, z) w (a, z')}.Countable) ∧
      ∃ z' ∈ exists_finite_fiber_values (baseDim (ack 4 (ack 4 x)) a), Eqv T x w (a, z) w (a, z') := by
  have e : scale2^[8] (scale2^[8] (scale2^[8] x)) ≤ ack 4 (ack 4 x) := (iterate_tensorPow_le_ack_four 24 x).trans (ack_mono_right 4 (le_trans (by omega) (leading_block_matrix_bound le_rfl)))
  have y := ground_le_iterated_scale 8 x
  by_cases h : z ∈ exists_finite_fiber_values (baseDim (scale2^[8] x) a)
  · exact have := roots_mono_of_le ((ground_le_iterated_scale 8 _).trans ((ground_le_iterated_scale 8 _).trans e)) h; ⟨.inl this, z, this, fun _ _ _ _ => .rfl⟩
  obtain ⟨f, n⟩ := bounded_roots_finite_card_le a (c.le.trans y)
  obtain ⟨Y, hYLower, y2, z', hYBound, hYAux⟩ := o.uncountableFiber _ f z h
  have t : Y ⊆ {z' | Eqv T x w (a, z) w (a, z')} := fun z' m P Q p q => by
    have := hYLower z' m _ ⟨_, productCoeff_sub p q (by omega), rfl⟩
    rwa [eval_specialize_eq_ev, eval_specialize_eq_ev, PureShimuraBounds2.ev, PureShimuraBounds2.ev, map_sub, map_sub, ← o.sub, ← o.sub] at this
  refine ⟨.inr (mt (·.mono t) y2), z', roots_mono_of_le e ?_, t hYBound⟩
  generalize scale2^[8] x = s at *
  have u := ground_le_iterated_scale 8 s
  obtain ⟨m, b, rfl⟩ | ⟨_, ⟨P, p, rfl⟩, _, ⟨Q, q, rfl⟩, _, b, d⟩ := hYAux
  · have := (b.trans n).trans (iterated_scale_mono (show 5 ≤ 8 by omega) s)
    exact ⟨Polynomial.X - .C (m : K), ⟨_, productCoeff_sub (R := scale2^[8] s) (poly_bound_X (by omega) (.inr ())) (boundedPoly_C (of_int_cast_abs_le (c := m)
      (abs_le.2 ⟨by omega, by omega⟩) (by omega))) (by omega), by simp [toFamily2]⟩, Polynomial.X_sub_C_ne_zero _, by simp⟩
  have r := boundedPoly_mul (σ := FiniteCoords.ι K α ⊕ Unit) (by rw [Fintype.card_sum, Fintype.card_unit]; exact c.trans_le y) p q (by omega)
  refine ⟨_, ?_, d⟩
  obtain rfl | rfl := b
  · exact ⟨_, permutation_expansion_mono (bounded_derivative_coeff r (by omega) _) (iterated_scale_mono (show 4 ≤ 8 by omega) (scale2^[8] s)), by rw [specialize_pderiv_eq_derivative, map_mul]⟩
  · exact ⟨_, productCoeff_sub (R := scale2^[8] s) r (boundedPoly_C (of_int_cast_abs_le (c := 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega))) (by omega), by simp⟩
end PureShimuraBounds2.FieldClosureComparison
