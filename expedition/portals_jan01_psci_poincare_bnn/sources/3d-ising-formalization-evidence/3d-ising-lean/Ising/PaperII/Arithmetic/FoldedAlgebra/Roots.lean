import Ising.PaperII.Arithmetic.FoldedAlgebra.Series

/-!
# Stage P2C: the zeros of `Q_V` over a splitting field

Paper II, `sections/03-galois-construction.tex`, lines 603-623 (eq:finite-newton,
eq:bulk-powers) and `sections/04-coefficient-reconstruction.tex`, lines 193-283 (the roots forms
in Theorem `thm:fold` and its proof).

Throughout, `F` is a field over `E = ℚ(y)` in which `Q_V(Z, y)` splits (hypothesis `hF`); the
paper's splitting field is one such `F`, and so is every field containing it, for instance a
rational function field `F₀(t)` over a splitting field `F₀`. The roots `r_j`, with
multiplicity, are the multiset `p2C_roots L F`, and `α_j = p2C_alphaRoot F r_j`.

* `p2C_roots_product` (audit S4.25): `Q_V = ∏_j (1 - t/r_j)`, the multiset of the roots is
  closed under inversion; there are `V` roots, none is zero, `∏_j (-1/r_j) = 1`.
* `p2C_finite_newton` (audit S3.61, eq:finite-newton):
  `t ∂_t Q_V / Q_V = -Σ_j (t/r_j)/(1 - t/r_j) = -Σ_{m ≥ 1} tᵐ Σ_j r_j⁻ᵐ`.
* `p2C_bulk_powers` (audit S3.62, eq:bulk-powers): `Σ_j r_j⁻ᵐ = Σ_j r_jᵐ`, and
  `G_m(y) = V⁻¹ Σ_j r_j⁻ᵐ = V⁻¹ Σ_j r_jᵐ` in the stable range.
* `p2C_norm_trace_roots` (audit S4.24): the norm and the trace of an element of `A_V` are the
  product and the sum of its values at the zeros, with multiplicity.
* `p2C_finite_powers_roots` (audit S4.35): `Tr(Zᵐ) = Tr(Z⁻ᵐ) = Σ_j r_j⁻ᵐ`.
* `p2C_BV_roots` (audit S4.21): `B_{V,n} = (2V)⁻¹ Tr(αⁿ) = (2V)⁻¹ Σ_j α_jⁿ`.
* `p2C_quadratic_norm`, `p2C_fold_roots`, `p2C_normPoly_roots` (audit S4.26): the product of the
  values of `(1 - t/r)/(1 + t)` at `t` and `t⁻¹` is `-r⁻¹ (1 - ξ α(r))`, and
  `R_V² = ∏_j (1 - ξ α_j) = Nm(1 - ξ α)`.
* `p2C_odd_root` (audit S4.27): if `V` is odd then `Q_V(-1, y) = 0`; `α = 0` at the zero `-1`.
* `p2C_trace_log_roots` (audit S4.28, roots forms): `-log Nm(1 - ξ α) = -Σ_j log(1 - ξ α_j)`
  and `-∂_ξ log Nm(1 - ξ α) = Σ_j α_j/(1 - ξ α_j)`.
-/

open Polynomial
open scoped TensorProduct PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### Auxiliary facts on polynomials, matrices and logarithms -/

/-- The reverse of `X - a` is `1 - a X`. -/
theorem p2C_reverse_X_sub_C {K : Type*} [Field K] (a : K) :
    (X - C a : K[X]).reverse = 1 - C a * X := by
  rw [reverse, natDegree_X_sub_C, reflect_sub, reflect_one_X, reflect_C, pow_one]

/-- The reverse of `∏ (X - a)` is `∏ (1 - a X)`. -/
theorem p2C_reverse_prod {K : Type*} [Field K] (s : Multiset K) :
    ((s.map fun a ↦ (X - C a : K[X])).prod).reverse =
      (s.map fun a ↦ (1 - C a * X : K[X])).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.map_zero, Multiset.prod_zero, reverse,
      natDegree_one, ← C_1, reflect_C, pow_zero, mul_one]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      reverse_mul_of_domain, ih, p2C_reverse_X_sub_C]

/-- The top coefficient of `det(1 - X M)` is `(-1)ⁿ det M`. -/
theorem p2C_coeff_charpolyRev_card {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [Nontrivial R] (M : Matrix n n R) :
    M.charpolyRev.coeff (Fintype.card n) = (-1) ^ Fintype.card n * M.det := by
  rw [← Matrix.reverse_charpoly, coeff_reverse, Matrix.charpoly_natDegree_eq_dim,
    revAt_le le_rfl, Nat.sub_self, Matrix.det_eq_sign_charpoly_coeff, ← mul_assoc, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_mul]

/-- A matrix with `det(1 - X M) = ∏ (1 - a X)` has the power sums `Tr(M^{k+1}) = Σ a^{k+1}`. -/
theorem p2C_trace_pow_of_prod {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n K) (s : Multiset K)
    (h : M.charpolyRev = (s.map fun a ↦ (1 - C a * X : K[X])).prod) (k : ℕ) :
    (M ^ (k + 1)).trace = (s.map fun a ↦ a ^ (k + 1)).sum := by
  have h1 := p2C_mx_trace_log M
  have h2 := p2C_mx_prod_linear s
  rw [← h] at h2
  have hN : ((M.charpolyRev : K[X]) : K⟦X⟧) ≠ 0 := by
    intro h0
    have h3 := congrArg PowerSeries.constantCoeff h0
    rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev,
      map_zero] at h3
    exact one_ne_zero h3
  have h3 := mul_left_cancel₀ hN (neg_injective (h1.symm.trans h2))
  have h4 := congrArg (PowerSeries.coeff k) h3
  rwa [PowerSeries.coeff_mk, PowerSeries.coeff_mk] at h4

/-- Over a field of characteristic zero, a matrix with the power sums `Tr(M^{k+1}) = Σ a^{k+1}`
has `det(1 - X M) = ∏ (1 - a X)` (Newton's identities, in logarithmic form). -/
theorem p2C_charpolyRev_of_trace_pow {K : Type*} [Field K] [CharZero K] {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n K) (s : Multiset K)
    (h : ∀ k, (M ^ (k + 1)).trace = (s.map fun a ↦ a ^ (k + 1)).sum) :
    M.charpolyRev = (s.map fun a ↦ (1 - C a * X : K[X])).prod := by
  apply Polynomial.coe_injective (R := K)
  refine p2C_mx_logder_unique _ _ (PowerSeries.mk fun k ↦ (M ^ (k + 1)).trace) ?_
    (p2C_mx_trace_log M) ?_
  · rw [Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero,
      coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev, eval_multiset_prod, Multiset.map_map]
    simp
  · rw [p2C_mx_prod_linear s]
    congr 3
    funext k
    exact (h k).symm

/-- The logarithm of a product of power series with constant term one is the sum of the
logarithms. -/
theorem p2C_logOf_multiset_prod {A : Type*} [CommRing A] [Algebra ℚ A] (s : Multiset A⟦X⟧)
    (h : ∀ g ∈ s, PowerSeries.constantCoeff g = 1) :
    PowerSeries.logOf s.prod = (s.map PowerSeries.logOf).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero, Multiset.map_zero, Multiset.sum_zero]
    have h1 := p2C_logOf_pow (A := A) (f := 1) (map_one _) 0
    rwa [pow_zero, Nat.cast_zero, zero_smul] at h1
  | cons a s ih =>
    have ha : PowerSeries.constantCoeff a = 1 := h a (Multiset.mem_cons_self a s)
    have hs : ∀ g ∈ s, PowerSeries.constantCoeff g = 1 :=
      fun g hg ↦ h g (Multiset.mem_cons_of_mem hg)
    have hp : PowerSeries.constantCoeff s.prod = 1 := by
      rw [map_multiset_prod, Multiset.prod_eq_one]
      intro x hx
      obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hx
      exact hs g hg
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, p2C_logOf_mul ha hp, ih hs]

/-- The geometric series: `a (1 - a X)⁻¹ = Σ_k a^{k+1} Xᵏ` over a field. -/
theorem p2C_geom_inv {K : Type*} [Field K] (a : K) :
    PowerSeries.C a * (1 - PowerSeries.C a * PowerSeries.X)⁻¹ =
      PowerSeries.mk fun k ↦ a ^ (k + 1) := by
  have hc : PowerSeries.constantCoeff (1 - PowerSeries.C a * PowerSeries.X : K⟦X⟧) ≠ 0 := by
    simp
  have h1 := p2C_mx_geom_scalar a
  have h2 := PowerSeries.mul_inv_cancel _ hc
  linear_combination (-(1 - PowerSeries.C a * PowerSeries.X)⁻¹) * h1 +
    (PowerSeries.mk fun k ↦ a ^ (k + 1)) * h2

variable (L : ℕ) [NeZero L] (F : Type*) [Field F] [Algebra (RatFunc ℚ) F]

/-! ### The polynomial `Q_V` over `F` and its roots -/

/-- `Q_V` over `F` is monic. -/
theorem p2C_QF_monic : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Monic :=
  (p2C_QE_monic L).map _

/-- `Q_V` over `F` is not zero. -/
theorem p2C_QF_ne_zero : (p2C_QE L).map (algebraMap (RatFunc ℚ) F) ≠ 0 :=
  (p2C_QF_monic L F).ne_zero

/-- `Q_V` over `F` has constant term one. -/
theorem p2C_QF_coeff_zero : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).coeff 0 = 1 := by
  rw [coeff_map, p2C_QE_coeff_zero, map_one]

/-- `Q_V` over `F` is reciprocal. -/
theorem p2C_QF_reverse :
    ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).reverse =
      (p2C_QE L).map (algebraMap (RatFunc ℚ) F) := by
  ext k
  rw [coeff_reverse, (p2C_QE_monic L).natDegree_map, coeff_map, coeff_map, ← coeff_reverse,
    p2C_QE_reverse]

/-- A root of `Q_V` is not zero. -/
theorem p2C_roots_ne_zero (r : F) (hr : r ∈ p2C_roots L F) : r ≠ 0 := by
  rintro rfl
  have h := (mem_roots (p2C_QF_ne_zero L F)).1 hr
  rw [IsRoot.def, ← coeff_zero_eq_eval_zero, p2C_QF_coeff_zero] at h
  exact one_ne_zero h

/-- `Q_V = ∏_j (t - r_j)` over a field in which it splits. -/
theorem p2C_QF_prod (hF : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits) :
    (p2C_QE L).map (algebraMap (RatFunc ℚ) F) =
      ((p2C_roots L F).map fun r ↦ (X - C r : F[X])).prod :=
  hF.eq_prod_roots_of_monic (p2C_QF_monic L F)

/-- `Q_V = ∏_j (1 - r_j t)` over a field in which it splits (reciprocity). -/
theorem p2C_QF_prod_rev (hF : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits) :
    (p2C_QE L).map (algebraMap (RatFunc ℚ) F) =
      ((p2C_roots L F).map fun r ↦ (1 - C r * X : F[X])).prod := by
  rw [← p2C_reverse_prod, ← p2C_QF_prod L F hF, p2C_QF_reverse]

/-- `∏_j (-r_j) = Q_V(0) = 1`. -/
theorem p2C_roots_neg_prod (hF : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits) :
    ((p2C_roots L F).map fun r ↦ -r).prod = 1 := by
  have h := hF.eval_eq_prod_roots_of_monic (p2C_QF_monic L F) 0
  rw [← coeff_zero_eq_eval_zero, p2C_QF_coeff_zero] at h
  rw [h, p2C_roots]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ ?_)
  rw [zero_sub]

/-- The multiset of the roots of `Q_V` is closed under inversion. -/
theorem p2C_roots_inv (hF : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits) :
    (p2C_roots L F).map (fun r ↦ r⁻¹) = p2C_roots L F := by
  have h1 : ((p2C_roots L F).map fun r ↦ (1 - C r * X : F[X])).prod =
      (((p2C_roots L F).map fun r ↦ r⁻¹).map fun a ↦ (X - C a : F[X])).prod := by
    have h2 : (p2C_roots L F).map (fun r ↦ (1 - C r * X : F[X])) =
        (p2C_roots L F).map (fun r ↦ C (-r) * (X - C r⁻¹ : F[X])) := by
      refine Multiset.map_congr rfl fun r hr ↦ ?_
      have hr0 := p2C_roots_ne_zero L F r hr
      rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ hr0]
      simp only [C_neg, C_1]
      ring
    have h3 : ((p2C_roots L F).map fun r ↦ (C (-r) : F[X])).prod = 1 := by
      have h4 := congrArg C (p2C_roots_neg_prod L F hF)
      rw [← Multiset.prod_hom, Multiset.map_map, C_1] at h4
      exact h4
    rw [h2, Multiset.prod_map_mul, h3, one_mul, Multiset.map_map]
    rfl
  have h5 := p2C_QF_prod_rev L F hF
  rw [h1] at h5
  have h6 := congrArg roots h5
  rw [roots_multiset_prod_X_sub_C] at h6
  exact h6.symm

/-- The number of roots of `Q_V`, with multiplicity, is `V = L³`. -/
theorem p2C_roots_card (hF : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits) :
    Multiset.card (p2C_roots L F) = L ^ 3 := by
  rw [p2C_roots, ← hF.natDegree_eq_card_roots, (p2C_QE_monic L).natDegree_map,
    p2C_QE_natDegree]

/-- `Q_V = ∏_j (1 - t/r_j)` over a field in which it splits. -/
theorem p2C_QF_prod_inv (hF : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits) :
    (p2C_QE L).map (algebraMap (RatFunc ℚ) F) =
      ((p2C_roots L F).map fun r ↦ (1 - C r⁻¹ * X : F[X])).prod := by
  have h := p2C_QF_prod_rev L F hF
  rw [← p2C_roots_inv L F hF, Multiset.map_map] at h
  exact h

/-! ### Traces over `F` through matrices -/

/-- The trace of `1 ∈ A_V` is `V`. -/
theorem p2C_trace_one : Algebra.trace (RatFunc ℚ) (p2C_A L) 1 = (L : RatFunc ℚ) ^ 3 := by
  rw [p2C_trace_eq_mat, map_one, Matrix.trace_one, Fintype.card_fin, p2C_pb_dim]
  push_cast
  rfl

/-- The image in `F` of the trace of a power is the trace of the power of the matrix over
`F`. -/
theorem p2C_matF_trace_pow (a : p2C_A L) (k : ℕ) :
    algebraMap (RatFunc ℚ) F (Algebra.trace (RatFunc ℚ) (p2C_A L) (a ^ k)) =
      (((p2C_mat L a).map (algebraMap (RatFunc ℚ) F)) ^ k).trace := by
  have h1 : ((p2C_mat L a).map (algebraMap (RatFunc ℚ) F)) ^ k =
      (p2C_mat L (a ^ k)).map (algebraMap (RatFunc ℚ) F) := by
    rw [map_pow, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_pow]
  rw [p2C_trace_eq_mat, h1]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]

/-- If `det(1 - x M_a) = ∏_{b ∈ s} (1 - b x)` over `F` for a multiset `s` of `V` elements, then
`Tr(aᵐ) = Σ_{b ∈ s} bᵐ` for every `m ≥ 0`. -/
theorem p2C_trace_pow_of_charpolyRev_roots (a : p2C_A L) (s : Multiset F)
    (hcard : Multiset.card s = L ^ 3)
    (h : ((p2C_mat L a).charpolyRev).map (algebraMap (RatFunc ℚ) F) =
      (s.map fun b ↦ (1 - C b * X : F[X])).prod) (m : ℕ) :
    algebraMap (RatFunc ℚ) F (Algebra.trace (RatFunc ℚ) (p2C_A L) (a ^ m)) =
      (s.map fun b ↦ b ^ m).sum := by
  cases m with
  | zero =>
    rw [pow_zero, p2C_trace_one, map_pow, map_natCast]
    simp [hcard]
  | succ k =>
    rw [p2C_matF_trace_pow]
    refine p2C_trace_pow_of_prod _ s ?_ k
    rw [p2C_mx_charpolyRev_map]
    exact h


/-- `Tr(Zᵐ) = Σ_j r_jᵐ` over a field in which `Q_V` splits, for every `m ≥ 0`. -/
theorem p2C_trace_Z_pow_roots (hF : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits)
    (m : ℕ) :
    algebraMap (RatFunc ℚ) F (Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_Z L ^ m)) =
      ((p2C_roots L F).map fun r ↦ r ^ m).sum := by
  refine p2C_trace_pow_of_charpolyRev_roots L F (p2C_Z L) (p2C_roots L F)
    (p2C_roots_card L F hF) ?_ m
  rw [p2C_mat_Z_charpolyRev]
  exact p2C_QF_prod_rev L F hF

/-- `Tr(Z⁻ᵐ) = Σ_j r_j⁻ᵐ` over a field in which `Q_V` splits, for every `m ≥ 0`. -/
theorem p2C_trace_Zinv_pow_roots (hF : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits)
    (m : ℕ) :
    algebraMap (RatFunc ℚ) F (Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_Zinv L ^ m)) =
      ((p2C_roots L F).map fun r ↦ r⁻¹ ^ m).sum := by
  have h := p2C_trace_pow_of_charpolyRev_roots L F (p2C_Zinv L)
    ((p2C_roots L F).map fun r ↦ r⁻¹)
    (by rw [Multiset.card_map]; exact p2C_roots_card L F hF) ?_ m
  · rw [Multiset.map_map] at h
    exact h
  · rw [p2C_mat_Zinv_charpolyRev, Multiset.map_map]
    exact p2C_QF_prod_inv L F hF

/-- The trace of the class of a polynomial `p` is the sum of the values of `p` at the zeros of
`Q_V`, with multiplicity. -/
theorem p2C_trace_mk_roots (hF : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits)
    (p : (RatFunc ℚ)[X]) :
    algebraMap (RatFunc ℚ) F
        (Algebra.trace (RatFunc ℚ) (p2C_A L) (AdjoinRoot.mk (p2C_QE L) p)) =
      ((p2C_roots L F).map fun r ↦ eval₂ (algebraMap (RatFunc ℚ) F) r p).sum := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq, ← Multiset.sum_map_add]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun r _ ↦ ?_)
    rw [eval₂_add]
  | monomial n a =>
    have h1 : AdjoinRoot.mk (p2C_QE L) (monomial n a) = a • p2C_Z L ^ n := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        Algebra.smul_def, AdjoinRoot.algebraMap_eq]
      rfl
    rw [h1, map_smul, smul_eq_mul, map_mul, p2C_trace_Z_pow_roots L F hF,
      ← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun r _ ↦ ?_)
    rw [eval₂_monomial]

/-- For the class `a` of a polynomial `p`, `det(1 - x M_a) = ∏_j (1 - p(r_j) x)` over a field in
which `Q_V` splits: the eigenvalues of the multiplication by `p(Z)` are the values of `p` at the
zeros of `Q_V`, with multiplicity. -/
theorem p2C_charpolyRev_mk_roots (hF : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits)
    (p : (RatFunc ℚ)[X]) :
    ((p2C_mat L (AdjoinRoot.mk (p2C_QE L) p)).charpolyRev).map (algebraMap (RatFunc ℚ) F) =
      ((p2C_roots L F).map fun r ↦
        (1 - C (eval₂ (algebraMap (RatFunc ℚ) F) r p) * X : F[X])).prod := by
  have hch : CharZero F :=
    charZero_of_injective_algebraMap (algebraMap (RatFunc ℚ) F).injective
  have h := p2C_charpolyRev_of_trace_pow
    ((p2C_mat L (AdjoinRoot.mk (p2C_QE L) p)).map (algebraMap (RatFunc ℚ) F))
    ((p2C_roots L F).map fun r ↦ eval₂ (algebraMap (RatFunc ℚ) F) r p) (fun k ↦ ?_)
  · rw [p2C_mx_charpolyRev_map, Multiset.map_map] at h
    exact h
  · rw [← p2C_matF_trace_pow, ← map_pow, p2C_trace_mk_roots L F hF, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun r _ ↦ ?_)
    rw [eval₂_pow]
    rfl

/-- A polynomial in `Z` representing `α = (2 + Z + Z⁻¹)/(1 - y)`: the inverse of `Z` is the
class of `-(Q_V - 1)/Z`. -/
def p2C_alphaPoly : (RatFunc ℚ)[X] :=
  C (1 - RatFunc.X : RatFunc ℚ)⁻¹ * (2 + X - divX (p2C_QE L))

/-- `α` is the class of the polynomial `p2C_alphaPoly L`. -/
theorem p2C_alpha_eq_mk : p2C_alpha L = AdjoinRoot.mk (p2C_QE L) (p2C_alphaPoly L) := by
  rw [p2C_alphaPoly, map_mul, map_sub, map_add, map_ofNat, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
    p2C_alpha, (p2C_Z_invertible L).2.2.2, Algebra.smul_def, AdjoinRoot.algebraMap_eq,
    ← sub_eq_add_neg]
  rfl

/-- The value of the polynomial representing `α` at a zero `r` of `Q_V` is
`(2 + r + r⁻¹)/(1 - y)`. -/
theorem p2C_alphaPoly_eval (r : F) (hr : r ∈ p2C_roots L F) :
    eval₂ (algebraMap (RatFunc ℚ) F) r (p2C_alphaPoly L) = p2C_alphaRoot F r := by
  have hr0 := p2C_roots_ne_zero L F r hr
  have hroot := (mem_roots (p2C_QF_ne_zero L F)).1 hr
  rw [IsRoot.def, eval_map] at hroot
  have hd := congrArg (eval₂ (algebraMap (RatFunc ℚ) F) r) (divX_mul_X_add (p2C_QE L))
  rw [p2C_QE_coeff_zero, eval₂_add, eval₂_mul, eval₂_X, eval₂_C, map_one, hroot] at hd
  have he : eval₂ (algebraMap (RatFunc ℚ) F) r (divX (p2C_QE L)) = -r⁻¹ := by
    field_simp
    linear_combination hd
  have h2 : eval₂ (algebraMap (RatFunc ℚ) F) r (2 : (RatFunc ℚ)[X]) = 2 := by
    simp
  rw [p2C_alphaPoly, eval₂_mul, eval₂_C, eval₂_sub, eval₂_add, eval₂_X, he, h2, p2C_alphaRoot,
    map_inv₀, sub_neg_eq_add]

/-! ### Audit S4.25: the product over the zeros and the inversion -/

/-- **Audit S4.25.** Over a field `F ⊇ E` in which `Q_V` splits: `Q_V` has `V = L³` roots with
multiplicity, none of them zero; `Q_V(t, y) = ∏_j (1 - t/r_j)`; the multiset of the roots is
closed under inversion, `{r_j} = {r_j⁻¹}` (spin reversal, eq:reciprocity); and
`∏_j (-r_j⁻¹) = 1`. -/
theorem p2C_roots_product (hF : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits) :
    Multiset.card (p2C_roots L F) = L ^ 3 ∧ (∀ r ∈ p2C_roots L F, r ≠ 0) ∧
      (p2C_QE L).map (algebraMap (RatFunc ℚ) F) =
        ((p2C_roots L F).map fun r ↦ (1 - C r⁻¹ * X : F[X])).prod ∧
      (p2C_roots L F).map (fun r ↦ r⁻¹) = p2C_roots L F ∧
      ((p2C_roots L F).map fun r ↦ -r⁻¹).prod = 1 := by
  refine ⟨p2C_roots_card L F hF, p2C_roots_ne_zero L F, p2C_QF_prod_inv L F hF,
    p2C_roots_inv L F hF, ?_⟩
  have h := p2C_roots_neg_prod L F hF
  rw [← p2C_roots_inv L F hF, Multiset.map_map] at h
  exact h

/-! ### Audit S3.61: the Newton sums of the zeros (eq:finite-newton) -/

/-- **Audit S3.61, (eq:finite-newton).** Over a field `F ⊇ E` in which `Q_V` splits, as formal
power series in `t`:
`t ∂_t Q_V / Q_V = -Σ_j (t/r_j)/(1 - t/r_j) = -Σ_{m ≥ 1} tᵐ Σ_j r_j⁻ᵐ`; hence
`H_m[Q_V](y) = -Σ_j r_j⁻ᵐ` for `m ≥ 1`. -/
theorem p2C_finite_newton (hF : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits) :
    PowerSeries.X * d⁄dX (((p2C_QE L).map (algebraMap (RatFunc ℚ) F) : F[X]) : F⟦X⟧) *
          (((p2C_QE L).map (algebraMap (RatFunc ℚ) F) : F[X]) : F⟦X⟧)⁻¹ =
        -((p2C_roots L F).map fun r ↦ PowerSeries.C r⁻¹ * PowerSeries.X *
          (1 - PowerSeries.C r⁻¹ * PowerSeries.X)⁻¹).sum ∧
      PowerSeries.X * d⁄dX (((p2C_QE L).map (algebraMap (RatFunc ℚ) F) : F[X]) : F⟦X⟧) *
          (((p2C_QE L).map (algebraMap (RatFunc ℚ) F) : F[X]) : F⟦X⟧)⁻¹ =
        -PowerSeries.mk (fun m ↦ if m = 0 then 0 else
          ((p2C_roots L F).map fun r ↦ r⁻¹ ^ m).sum) ∧
      ∀ m : ℕ, 1 ≤ m → algebraMap (RatFunc ℚ) F (p2C_H L m) =
        -((p2C_roots L F).map fun r ↦ r⁻¹ ^ m).sum := by
  have hQ := p2C_QF_prod_inv L F hF
  set QF : F⟦X⟧ := (((p2C_QE L).map (algebraMap (RatFunc ℚ) F) : F[X]) : F⟦X⟧) with hQF
  have hc : PowerSeries.constantCoeff QF ≠ 0 := by
    rw [hQF, Polynomial.constantCoeff_coe, p2C_QF_coeff_zero]
    exact one_ne_zero
  have hinv := PowerSeries.mul_inv_cancel _ hc
  have hd : d⁄dX QF = -(QF * PowerSeries.mk fun k ↦
      ((p2C_roots L F).map fun r ↦ r⁻¹ ^ (k + 1)).sum) := by
    have h := p2C_mx_prod_linear ((p2C_roots L F).map fun r ↦ r⁻¹)
    simp only [Multiset.map_map, Function.comp_def] at h
    rw [← hQ] at h
    exact h
  have e : PowerSeries.X * d⁄dX QF * QF⁻¹ = -(PowerSeries.X * PowerSeries.mk fun k ↦
      ((p2C_roots L F).map fun r ↦ r⁻¹ ^ (k + 1)).sum) := by
    rw [hd]
    linear_combination (-(PowerSeries.X * PowerSeries.mk fun k ↦
      ((p2C_roots L F).map fun r ↦ r⁻¹ ^ (k + 1)).sum)) * hinv
  have h1 : ((p2C_roots L F).map fun r ↦ PowerSeries.C r⁻¹ * PowerSeries.X *
      (1 - PowerSeries.C r⁻¹ * PowerSeries.X)⁻¹).sum = PowerSeries.X * PowerSeries.mk fun k ↦
      ((p2C_roots L F).map fun r ↦ r⁻¹ ^ (k + 1)).sum := by
    have h3 : (p2C_roots L F).map (fun r ↦ PowerSeries.C r⁻¹ * PowerSeries.X *
        (1 - PowerSeries.C r⁻¹ * PowerSeries.X)⁻¹) =
        (p2C_roots L F).map (fun r ↦ (PowerSeries.X : F⟦X⟧) *
          PowerSeries.mk fun k ↦ r⁻¹ ^ (k + 1)) := by
      refine Multiset.map_congr rfl fun r _ ↦ ?_
      rw [← p2C_geom_inv]
      ring
    rw [h3, Multiset.sum_map_mul_left]
    congr 1
    ext k
    rw [map_multiset_sum, Multiset.map_map, PowerSeries.coeff_mk]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun r _ ↦ ?_)
    simp only [Function.comp_apply, PowerSeries.coeff_mk]
  have h2 : PowerSeries.X * d⁄dX QF * QF⁻¹ = -PowerSeries.mk (fun m ↦ if m = 0 then 0 else
      ((p2C_roots L F).map fun r ↦ r⁻¹ ^ m).sum) := by
    rw [e]
    congr 1
    ext m
    cases m with
    | zero => rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk, ite_eq_left rfl]
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        ite_eq_right (Nat.succ_ne_zero k)]
  refine ⟨?_, h2, fun m hm ↦ ?_⟩
  · rw [e, h1]
  · rw [← p2C_trace_Zinv_pow_roots L F hF, (p2C_finite_powers L m hm).2, map_neg, neg_neg]

/-! ### Audit S3.62: the two power sums (eq:bulk-powers) -/

/-- **Audit S3.62, (eq:bulk-powers).** Inversion permutes the roots with their multiplicities
(`p2C_roots_product`), so `Σ_j r_j⁻ᵐ = Σ_j r_jᵐ` for every `m`; on every torus
`q_{L,m}(y) = V⁻¹ Σ_j r_j⁻ᵐ` for `m ≥ 1`; and in the stable range (`m ≥ 1`, `2m ≤ L`, which
contains the paper's `L > 2m`) `G_m(y) = V⁻¹ Σ_j r_j⁻ᵐ = V⁻¹ Σ_j r_jᵐ`. -/
theorem p2C_bulk_powers (hF : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits) (m : ℕ)
    (hm : 1 ≤ m) :
    ((p2C_roots L F).map fun r ↦ r⁻¹ ^ m).sum = ((p2C_roots L F).map fun r ↦ r ^ m).sum ∧
      algebraMap (RatFunc ℚ) F (p2C_iotaQ (exAH_qL L m)) =
        ((L : F) ^ 3)⁻¹ * ((p2C_roots L F).map fun r ↦ r⁻¹ ^ m).sum ∧
      (2 * m ≤ L →
        algebraMap (RatFunc ℚ) F (p2C_iota (exAE_q m)) =
            ((L : F) ^ 3)⁻¹ * ((p2C_roots L F).map fun r ↦ r⁻¹ ^ m).sum ∧
          algebraMap (RatFunc ℚ) F (p2C_iota (exAE_q m)) =
            ((L : F) ^ 3)⁻¹ * ((p2C_roots L F).map fun r ↦ r ^ m).sum) := by
  have hch : CharZero F :=
    charZero_of_injective_algebraMap (algebraMap (RatFunc ℚ) F).injective
  have hLF : (L : F) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have h1 : ((p2C_roots L F).map fun r ↦ r⁻¹ ^ m).sum =
      ((p2C_roots L F).map fun r ↦ r ^ m).sum := by
    conv_rhs => rw [← p2C_roots_inv L F hF, Multiset.map_map]
    rfl
  have h2 : algebraMap (RatFunc ℚ) F (p2C_iotaQ (exAH_qL L m)) =
      ((L : F) ^ 3)⁻¹ * ((p2C_roots L F).map fun r ↦ r⁻¹ ^ m).sum := by
    have hH := (p2C_finite_newton L F hF).2.2 m hm
    rw [p2C_H_eq_qL, map_neg, map_mul, map_pow, map_natCast, neg_inj] at hH
    rw [← hH, ← mul_assoc, inv_mul_cancel₀ hLF, one_mul]
  refine ⟨h1, h2, fun hL ↦ ?_⟩
  have h3 : p2C_iota (exAE_q m) = p2C_iotaQ (exAH_qL L m) := by
    rw [exAH_torus_stab m L hm hL]
    rfl
  rw [h3, h2]
  exact ⟨rfl, by rw [h1]⟩

/-! ### Audit S4.24: norm and trace through the zeros -/

/-- **Audit S4.24.** Over a field `F ⊇ E` in which `Q_V` splits, the norm and the trace of an
element `a = p(Z)` of `A_V` (every element is the class of a polynomial `p ∈ E[Z]`) are the
product and the sum of the values `p(r_j)` at the zeros of `Q_V`, each zero occurring with its
full multiplicity. -/
theorem p2C_norm_trace_roots (hF : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits)
    (p : (RatFunc ℚ)[X]) :
    algebraMap (RatFunc ℚ) F (Algebra.norm (RatFunc ℚ) (AdjoinRoot.mk (p2C_QE L) p)) =
        ((p2C_roots L F).map fun r ↦ eval₂ (algebraMap (RatFunc ℚ) F) r p).prod ∧
      algebraMap (RatFunc ℚ) F
          (Algebra.trace (RatFunc ℚ) (p2C_A L) (AdjoinRoot.mk (p2C_QE L) p)) =
        ((p2C_roots L F).map fun r ↦ eval₂ (algebraMap (RatFunc ℚ) F) r p).sum := by
  refine ⟨?_, p2C_trace_mk_roots L F hF p⟩
  have hcard : Fintype.card (Fin (p2C_pb L).dim) = L ^ 3 := by
    rw [Fintype.card_fin, p2C_pb_dim]
  have h2 := congrArg (fun q : F[X] ↦ q.coeff (L ^ 3)) (p2C_charpolyRev_mk_roots L F hF p)
  have h3 := p2C_coeff_charpolyRev_card (p2C_mat L (AdjoinRoot.mk (p2C_QE L) p))
  rw [hcard] at h3
  have h4 := coeff_multiset_prod_of_natDegree_le
    ((p2C_roots L F).map fun r ↦ (1 - C (eval₂ (algebraMap (RatFunc ℚ) F) r p) * X : F[X])) 1
    (fun q hq ↦ by
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
      compute_degree)
  rw [Multiset.card_map, p2C_roots_card L F hF, mul_one, Multiset.map_map] at h4
  have h5 : (p2C_roots L F).map ((fun q : F[X] ↦ q.coeff 1) ∘ fun r ↦
      (1 - C (eval₂ (algebraMap (RatFunc ℚ) F) r p) * X : F[X])) =
      ((p2C_roots L F).map fun r ↦ eval₂ (algebraMap (RatFunc ℚ) F) r p).map Neg.neg := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun r _ ↦ ?_
    rw [Function.comp_apply, coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_one,
      ite_eq_right one_ne_zero, zero_sub]
    rfl
  simp only [coeff_map] at h2
  rw [h3, h4, h5, Multiset.prod_map_neg, Multiset.card_map, p2C_roots_card L F hF, map_mul,
    map_pow, map_neg, map_one] at h2
  rw [Algebra.norm_eq_matrix_det (p2C_pb L).basis]
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h2

/-! ### Audit S4.35 and S4.21: the roots forms of the traces -/

/-- **Audit S4.35, (eq:finite-powers), roots form.** For every torus and every `m`:
`Tr(Zᵐ) = Σ_j r_jᵐ` and `Tr(Z⁻ᵐ) = Σ_j r_j⁻ᵐ`; both are equal to `-H_m[Q_V]` for `m ≥ 1`
(`p2C_finite_powers`, `p2C_finite_newton`). -/
theorem p2C_finite_powers_roots (hF : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits)
    (m : ℕ) :
    algebraMap (RatFunc ℚ) F (Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_Z L ^ m)) =
        ((p2C_roots L F).map fun r ↦ r ^ m).sum ∧
      algebraMap (RatFunc ℚ) F (Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_Zinv L ^ m)) =
        ((p2C_roots L F).map fun r ↦ r⁻¹ ^ m).sum := by
  exact ⟨p2C_trace_Z_pow_roots L F hF m, p2C_trace_Zinv_pow_roots L F hF m⟩

/-- **Audit S4.21, Theorem `thm:fold`, second line of (eq:fold).**
`B_{V,n}(y) = (2V)⁻¹ Tr_{A_V/E}(αⁿ) = (2V)⁻¹ Σ_j α_jⁿ`, where
`α_j = (2 + r_j + r_j⁻¹)/(1 - y)` and `r_j` runs through the roots of `Q_V` with
multiplicity. -/
theorem p2C_BV_roots (hF : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits) (n : ℕ) :
    algebraMap (RatFunc ℚ) F (Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_alpha L ^ n)) =
        ((p2C_roots L F).map fun r ↦ p2C_alphaRoot F r ^ n).sum ∧
      algebraMap (RatFunc ℚ) F (p2C_BV L n) =
        (2 * (L : F) ^ 3)⁻¹ * ((p2C_roots L F).map fun r ↦ p2C_alphaRoot F r ^ n).sum := by
  have h1 : algebraMap (RatFunc ℚ) F
      (Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_alpha L ^ n)) =
      ((p2C_roots L F).map fun r ↦ p2C_alphaRoot F r ^ n).sum := by
    rw [p2C_alpha_eq_mk, ← map_pow, p2C_trace_mk_roots L F hF]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun r hr ↦ ?_)
    rw [eval₂_pow, p2C_alphaPoly_eval L F r hr]
  refine ⟨h1, ?_⟩
  rw [p2C_BV, map_mul, h1, map_inv₀, map_mul, map_pow, map_natCast, map_ofNat]

/-! ### Audit S4.26 and S4.27: the quadratic norm of a factor, the zero `-1` -/

/-- **Audit S4.26, first display.** The quadratic norm of `F(t)/F(ξ)` multiplies the values at
`t` and at `σ(t) = t⁻¹`. For a single factor of `R_V`, in every field `F` over `E`, with
`ξ = (1 - y) t/(1 + t)²`:
`(1 - t/r)/(1 + t) · (1 - t⁻¹/r)/(1 + t⁻¹) = (1 - t/r)/(1 + t) · (t - r⁻¹)/(1 + t)
= -r⁻¹ (1 - t/r)(1 - t r)/(1 + t)² = -r⁻¹ (1 - ξ α(r))`. -/
theorem p2C_quadratic_norm (r t : F) (hr : r ≠ 0) (ht : t ≠ 0) (ht1 : 1 + t ≠ 0) :
    (1 - t / r) / (1 + t) * ((1 - t⁻¹ / r) / (1 + t⁻¹)) =
        (1 - t / r) / (1 + t) * ((t - r⁻¹) / (1 + t)) ∧
      (1 - t / r) / (1 + t) * ((t - r⁻¹) / (1 + t)) =
        -r⁻¹ * ((1 - t / r) * (1 - t * r)) / (1 + t) ^ 2 ∧
      -r⁻¹ * ((1 - t / r) * (1 - t * r)) / (1 + t) ^ 2 =
        -r⁻¹ * (1 - algebraMap (RatFunc ℚ) F (1 - RatFunc.X) * t / (1 + t) ^ 2 *
          p2C_alphaRoot F r) := by
  have hc : algebraMap (RatFunc ℚ) F (1 - RatFunc.X) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (RatFunc ℚ) F).injective).2 p2C_one_sub_y_ne_zero
  have ht' : 1 + t⁻¹ ≠ 0 := by
    intro h
    apply ht1
    have h2 : t * (1 + t⁻¹) = 0 := by rw [h, mul_zero]
    rw [mul_add, mul_one, mul_inv_cancel₀ ht] at h2
    linear_combination h2
  refine ⟨?_, ?_, ?_⟩
  · congr 1
    rw [div_eq_div_iff ht' ht1]
    linear_combination (-(1 + r⁻¹)) * mul_inv_cancel₀ ht
  · field_simp
    ring
  · rw [p2C_alphaRoot]
    field_simp
    ring

/-- **Audit S4.26, the norm through the zeros.** Over a field `F ⊇ E` in which `Q_V` splits,
`Nm(1 - ξ α) = ∏_j (1 - ξ α_j)` as polynomials in `ξ`: the norm counts all `V` zeros with their
multiplicities. -/
theorem p2C_normPoly_roots (hF : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits) :
    (p2C_normPoly L).map (algebraMap (RatFunc ℚ) F) =
      ((p2C_roots L F).map fun r ↦ (1 - C (p2C_alphaRoot F r) * X : F[X])).prod := by
  have h := p2C_charpolyRev_mk_roots L F hF (p2C_alphaPoly L)
  rw [← p2C_alpha_eq_mk, ← p2C_normPoly_eq] at h
  rw [h]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun r hr ↦ ?_)
  rw [p2C_alphaPoly_eval L F r hr]

/-- **Audit S4.26, second display.** Over a field `F ⊇ E` in which `Q_V` splits and for `t : F`
with `1 + t ≠ 0`, with `ξ = (1 - y) t/(1 + t)²`:
`R_V² = Q_V(t, y)²/(1 + t)^{2V} = ∏_j (1 - ξ α_j)`. -/
theorem p2C_fold_roots (hF : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits) (t : F)
    (ht1 : 1 + t ≠ 0) :
    aeval t (p2C_QE L) ^ 2 / (1 + t) ^ (2 * L ^ 3) =
      ((p2C_roots L F).map fun r ↦
        1 - algebraMap (RatFunc ℚ) F (1 - RatFunc.X) * t / (1 + t) ^ 2 *
          p2C_alphaRoot F r).prod := by
  have hx : algebraMap (RatFunc ℚ) F (1 - RatFunc.X) * t / (1 + t) ^ 2 * (1 + t) ^ 2 =
      algebraMap (RatFunc ℚ) F (1 - RatFunc.X) * t := div_mul_cancel₀ _ (pow_ne_zero 2 ht1)
  have h := p2C_fold_poly L F (algebraMap (RatFunc ℚ) F (1 - RatFunc.X) * t / (1 + t) ^ 2) t hx
  have hev : aeval (algebraMap (RatFunc ℚ) F (1 - RatFunc.X) * t / (1 + t) ^ 2)
      (p2C_normPoly L) = ((p2C_roots L F).map fun r ↦
        1 - algebraMap (RatFunc ℚ) F (1 - RatFunc.X) * t / (1 + t) ^ 2 *
          p2C_alphaRoot F r).prod := by
    rw [aeval_def, ← eval_map, p2C_normPoly_roots L F hF, eval_multiset_prod, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ ?_)
    simp only [Function.comp_apply, eval_sub, eval_one, eval_mul, eval_C, eval_X]
    rw [mul_comm]
  rw [← hev, div_eq_iff (pow_ne_zero _ ht1)]
  exact h.symm

/-- **Audit S4.27.** If `V = L³` is odd, then `Q_V(-1, y) = 0` (in `ℤ[y]`, hence in `E`); and at
a zero `r_j = -1` one has `α_j = 0`, so that this zero contributes the factor `1 - ξ α_j = 1` to
the norm. -/
theorem p2C_odd_root :
    (Odd (L ^ 3) → (exAH_Q L).eval (-1) = 0 ∧ (p2C_QE L).eval (-1) = 0) ∧
      p2C_alphaRoot F (-1) = 0 := by
  refine ⟨fun hodd ↦ ?_, ?_⟩
  · have hrev : (exAH_Q L).reverse = exAH_Q L := by
      rw [reverse, exAH_Q_natDegree, exAH_Q_reflect]
    let inst : Invertible (-1 : ℤ[X]) := ⟨-1, by ring, by ring⟩
    have hinv : ⅟(-1 : ℤ[X]) = -1 := rfl
    have h := eval₂_reverse_mul_pow (RingHom.id ℤ[X]) (-1 : ℤ[X]) (exAH_Q L)
    rw [hrev, exAH_Q_natDegree, hodd.neg_one_pow, hinv, eval₂_id] at h
    have h0 : (exAH_Q L).eval (-1) = 0 := by
      have h2 : (2 : ℤ[X]) * (exAH_Q L).eval (-1) = 0 := by linear_combination -h
      exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
    refine ⟨h0, ?_⟩
    rw [p2C_QE, eval_map, ← map_one p2C_iota, ← map_neg, eval₂_hom, h0, map_zero]
  · rw [p2C_alphaRoot, inv_neg_one]
    ring

/-! ### Audit S4.28: the logarithm of the norm through the zeros -/

/-- **Audit S4.28, roots forms of (eq:trace-log).** Over a field `F ⊇ E` in which `Q_V` splits,
as formal power series in `ξ` over `F`:
`log Nm(1 - ξ α) = Σ_j log(1 - ξ α_j)` and
`-∂_ξ log Nm(1 - ξ α) = Σ_j α_j/(1 - ξ α_j)`. (The instance `CharZero F` holds for every field
over `E`; it is asked for because the formal logarithm needs a `ℚ`-algebra.) -/
theorem p2C_trace_log_roots [CharZero F]
    (hF : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits) :
    PowerSeries.map (algebraMap (RatFunc ℚ) F)
        (PowerSeries.logOf ((p2C_normPoly L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧)) =
        ((p2C_roots L F).map fun r ↦
          PowerSeries.logOf (1 - PowerSeries.C (p2C_alphaRoot F r) * PowerSeries.X)).sum ∧
      PowerSeries.map (algebraMap (RatFunc ℚ) F)
        (-d⁄dX (PowerSeries.logOf ((p2C_normPoly L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧))) =
        ((p2C_roots L F).map fun r ↦ PowerSeries.C (p2C_alphaRoot F r) *
          (1 - PowerSeries.C (p2C_alphaRoot F r) * PowerSeries.X)⁻¹).sum := by
  have hmapN : PowerSeries.map (algebraMap (RatFunc ℚ) F)
      ((p2C_normPoly L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) =
      ((p2C_roots L F).map fun r ↦
        (1 - PowerSeries.C (p2C_alphaRoot F r) * PowerSeries.X : F⟦X⟧)).prod := by
    rw [← Polynomial.polynomial_map_coe, p2C_normPoly_roots L F hF,
      ← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ ?_)
    simp
  refine ⟨?_, ?_⟩
  · have hs : PowerSeries.HasSubst
        (((p2C_normPoly L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) - 1) :=
      PowerSeries.HasSubst.of_constantCoeff_zero'
        (by rw [map_sub, p2C_normPoly_constantCoeff, map_one, sub_self])
    have hml : PowerSeries.map (algebraMap (RatFunc ℚ) F)
        (PowerSeries.logOf ((p2C_normPoly L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧)) =
        PowerSeries.logOf (PowerSeries.map (algebraMap (RatFunc ℚ) F)
          ((p2C_normPoly L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧)) := by
      have h := PowerSeries.map_subst hs (h := algebraMap (RatFunc ℚ) F)
        (PowerSeries.log (RatFunc ℚ))
      rw [PowerSeries.map_log, map_sub, map_one] at h
      exact h
    rw [hml, hmapN, p2C_logOf_multiset_prod, Multiset.map_map]
    · rfl
    · intro g hg
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hg
      simp
  · rw [(p2C_trace_log L).2.1]
    ext k
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, (p2C_BV_roots L F hF (k + 1)).1,
      map_multiset_sum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun r _ ↦ ?_)
    simp only [Function.comp_apply, p2C_geom_inv, PowerSeries.coeff_mk]

end

end Ising3D
