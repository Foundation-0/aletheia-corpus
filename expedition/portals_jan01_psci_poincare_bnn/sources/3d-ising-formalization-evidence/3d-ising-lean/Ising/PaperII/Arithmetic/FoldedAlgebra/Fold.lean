import Ising.PaperII.Arithmetic.FoldedAlgebra.Matrix
import Ising.PaperII.Moments.Tori.Partition

/-!
# Stage P2C: the algebra `A_V` and the folded norm (Theorem `thm:fold`, first half)

Paper II, `sections/04-coefficient-reconstruction.tex`, lines 168-192 and 236-265.

* `p2C_QE_monic`, `p2C_QE_natDegree`, `p2C_QE_coeff_zero`, `p2C_QE_reverse`: `Q_V(Z, y)` is monic
  of degree `V = L³` over `E = ℚ(y)`, has constant term one and is reciprocal (eq:reciprocity).
* `p2C_basis`, `p2C_finrank`, `p2C_charpoly_mulZ` (audit S4.18): the classes `1, Z, …, Z^{V-1}`
  form a basis of `A_V = E[Z]/(Q_V)`, and the characteristic polynomial of the multiplication by
  `Z` is `Q_V`, so that its eigenvalues are the zeros of `Q_V` with multiplicity.
* `p2C_Z_invertible`, `p2C_alpha_spec` (audit S4.19): `Z` and `Q_V(Z, y)` are relatively prime,
  `Z` is invertible in `A_V`, and `(1 - y) α = 2 + Z + Z⁻¹ = Z⁻¹ (1 + Z)²`.
* `p2C_norm_eq_aeval`: for every `E`-algebra `K` and `x : K`, the norm of `1 - x α` in
  `A_V ⊗_E K` over `K` is the value at `x` of the polynomial `p2C_normPoly L ∈ E[ξ]`.
* `p2C_fold_poly`, `p2C_fold_norm`, `p2C_fold` (audit S4.20, eq:fold, first line):
  `Nm_{A_V ⊗ E(ξ)/E(ξ)}(1 - ξ α) = Q_V(t, y)²/(1 + t)^{2V}` after `ξ = (1 - y) t/(1 + t)²`.
* `p2C_resolvent_trace`: for every `E`-algebra `K`, `x : K` and inverse `w` of `1 - x α`,
  `Tr(x α w) · N(x) = -x N'(x)` with `N = p2C_normPoly L`, and `Tr(w) = V + Tr(x α w)`.
-/

open Polynomial
open scoped TensorProduct PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The coefficient map `ℤ[y] → ℚ(y)` is injective. -/
theorem p2C_iota_injective : Function.Injective p2C_iota := by
  rw [p2C_iota, p2C_iotaQ]
  exact (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp
    (Polynomial.map_injective _ Int.cast_injective)

/-- `1 - y ≠ 0` in `E = ℚ(y)`. -/
theorem p2C_one_sub_y_ne_zero : (1 - RatFunc.X : RatFunc ℚ) ≠ 0 := by
  have h : (1 - X : ℚ[X]) ≠ 0 := fun h ↦ by
    have h1 := congrArg (eval 0) h
    simp at h1
  have h2 := (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).2 h
  rwa [map_sub, map_one, RatFunc.algebraMap_X] at h2

/-! ### The polynomial `Q_V(Z, y)` over `E` -/

/-- `Q_V(Z, y)` is monic in `Z` over `E = ℚ(y)`. -/
theorem p2C_QE_monic (L : ℕ) [NeZero L] : (p2C_QE L).Monic := by
  exact (exAH_Q_monic L).map _

/-- `Q_V(Z, y)` has degree `V = L³` in `Z`. -/
theorem p2C_QE_natDegree (L : ℕ) [NeZero L] : (p2C_QE L).natDegree = L ^ 3 := by
  rw [p2C_QE, (exAH_Q_monic L).natDegree_map, exAH_Q_natDegree]

/-- `Q_V(0, y) = 1`. -/
theorem p2C_QE_coeff_zero (L : ℕ) [NeZero L] : (p2C_QE L).coeff 0 = 1 := by
  rw [p2C_QE, coeff_map, exAH_Q_coeff_zero, map_one]

/-- Spin reversal (eq:reciprocity): `Q_V(t, y) = t^V Q_V(t⁻¹, y)`, that is, `Q_V` equals its
reverse polynomial. -/
theorem p2C_QE_reverse (L : ℕ) [NeZero L] : (p2C_QE L).reverse = p2C_QE L := by
  ext k
  rw [coeff_reverse, p2C_QE_natDegree, p2C_QE, coeff_map, coeff_map, ← coeff_reflect,
    exAH_Q_reflect]

/-- The algebra `A_V` is finite over `E`. -/
instance p2C_A_finite (L : ℕ) [NeZero L] : Module.Finite (RatFunc ℚ) (p2C_A L) :=
  (p2C_QE_monic L).finite_adjoinRoot

/-- The power basis `1, Z, …, Z^{V-1}` of `A_V` over `E`. -/
def p2C_pb (L : ℕ) [NeZero L] : PowerBasis (RatFunc ℚ) (p2C_A L) :=
  AdjoinRoot.powerBasis' (p2C_QE_monic L)

/-- The power basis of `A_V` has `V = L³` elements. -/
theorem p2C_pb_dim (L : ℕ) [NeZero L] : (p2C_pb L).dim = L ^ 3 := by
  rw [p2C_pb, AdjoinRoot.powerBasis'_dim, p2C_QE_natDegree]

/-- The generator of the power basis of `A_V` is `Z`. -/
theorem p2C_pb_gen (L : ℕ) [NeZero L] : (p2C_pb L).gen = p2C_Z L := rfl

/-- The matrix of the multiplication by `a ∈ A_V` in the basis `1, Z, …, Z^{V-1}`. -/
def p2C_mat (L : ℕ) [NeZero L] :
    p2C_A L →ₐ[RatFunc ℚ] Matrix (Fin (p2C_pb L).dim) (Fin (p2C_pb L).dim) (RatFunc ℚ) :=
  Algebra.leftMulMatrix (p2C_pb L).basis

/-- The characteristic polynomial of the matrix of the multiplication by `Z` is `Q_V`. -/
theorem p2C_mat_Z_charpoly (L : ℕ) [NeZero L] : (p2C_mat L (p2C_Z L)).charpoly = p2C_QE L := by
  have h := charpoly_leftMulMatrix (p2C_pb L)
  rw [p2C_pb_gen] at h
  rw [p2C_mat, h, p2C_Z, AdjoinRoot.minpoly_root (p2C_QE_monic L).ne_zero,
    (p2C_QE_monic L).leadingCoeff, inv_one, map_one, mul_one]

/-- The reverse characteristic polynomial of the matrix of the multiplication by `Z` is `Q_V`
(reciprocity). -/
theorem p2C_mat_Z_charpolyRev (L : ℕ) [NeZero L] :
    (p2C_mat L (p2C_Z L)).charpolyRev = p2C_QE L := by
  rw [← Matrix.reverse_charpoly, p2C_mat_Z_charpoly, p2C_QE_reverse]

/-- The determinant of the matrix of the multiplication by `Z` is `(-1)^V`. -/
theorem p2C_mat_Z_det (L : ℕ) [NeZero L] : (p2C_mat L (p2C_Z L)).det = (-1) ^ L ^ 3 := by
  rw [Matrix.det_eq_sign_charpoly_coeff, p2C_mat_Z_charpoly, p2C_QE_coeff_zero, mul_one,
    Fintype.card_fin, p2C_pb_dim]

/-! ### Audit S4.18: the basis and the eigenvalues of the multiplication by `Z` -/

/-- **Audit S4.18 (first clause).** In `A_V = E[Z]/(Q_V(Z, y))` the classes of
`1, Z, …, Z^{V-1}` form a basis over `E`, `V = L³`. -/
theorem p2C_basis (L : ℕ) [NeZero L] :
    ∃ b : Module.Basis (Fin (L ^ 3)) (RatFunc ℚ) (p2C_A L), ∀ i, b i = p2C_Z L ^ (i : ℕ) := by
  refine ⟨(p2C_pb L).basis.reindex (finCongr (p2C_pb_dim L)), fun i ↦ ?_⟩
  rw [Module.Basis.reindex_apply, PowerBasis.coe_basis, p2C_pb_gen]
  rfl

/-- The algebra `A_V` has dimension `V = L³` over `E`. -/
theorem p2C_finrank (L : ℕ) [NeZero L] : Module.finrank (RatFunc ℚ) (p2C_A L) = L ^ 3 := by
  obtain ⟨b, -⟩ := p2C_basis L
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- **Audit S4.18 (second clause).** The characteristic polynomial of the `E`-linear map
`b ↦ Z b` of `A_V` is `Q_V(Z, y)`: the eigenvalues of the multiplication by `Z` are the zeros of
`Q_V`, counted with multiplicity (in every extension `F` of `E`: `p2C_eigenvalues`). -/
theorem p2C_charpoly_mulZ (L : ℕ) [NeZero L] :
    (Algebra.lmul (RatFunc ℚ) (p2C_A L) (p2C_Z L)).charpoly = p2C_QE L := by
  rw [← LinearMap.charpoly_toMatrix _ (p2C_pb L).basis, ← Algebra.leftMulMatrix_apply]
  exact p2C_mat_Z_charpoly L

/-- **Audit S4.18 (second clause, in an extension).** In every extension `F` of `E` the roots of
the characteristic polynomial of the multiplication by `Z`, with multiplicity, are the roots of
`Q_V`. -/
theorem p2C_eigenvalues (L : ℕ) [NeZero L] (F : Type*) [Field F] [Algebra (RatFunc ℚ) F] :
    (((Algebra.lmul (RatFunc ℚ) (p2C_A L) (p2C_Z L)).charpoly).map
      (algebraMap (RatFunc ℚ) F)).roots = p2C_roots L F := by
  rw [p2C_charpoly_mulZ, p2C_roots]

/-! ### Audit S4.19: `Z` is invertible, the element `α` -/

/-- **Audit S4.19.** Since `Q_V(0, y) = 1`, the polynomials `Z` and `Q_V(Z, y)` are relatively
prime, so `Z` is invertible in `A_V`; its inverse is the class of `-(Q_V(Z, y) - 1)/Z`. -/
theorem p2C_Z_invertible (L : ℕ) [NeZero L] :
    IsCoprime (X : (RatFunc ℚ)[X]) (p2C_QE L) ∧ IsUnit (p2C_Z L) ∧
      p2C_Z L * p2C_Zinv L = 1 ∧
      p2C_Zinv L = -AdjoinRoot.mk (p2C_QE L) (divX (p2C_QE L)) := by
  have h0 : divX (p2C_QE L) * X + 1 = p2C_QE L := by
    have h := divX_mul_X_add (p2C_QE L)
    rwa [p2C_QE_coeff_zero, C_1] at h
  have hmul : p2C_Z L * -AdjoinRoot.mk (p2C_QE L) (divX (p2C_QE L)) = 1 := by
    have h1 := congrArg (AdjoinRoot.mk (p2C_QE L)) h0
    rw [map_add, map_mul, map_one, AdjoinRoot.mk_self, AdjoinRoot.mk_X] at h1
    rw [p2C_Z]
    linear_combination -h1
  have hu : IsUnit (p2C_Z L) := IsUnit.of_mul_eq_one _ hmul
  have hinv : p2C_Zinv L = -AdjoinRoot.mk (p2C_QE L) (divX (p2C_QE L)) := by
    rw [p2C_Zinv]
    calc Ring.inverse (p2C_Z L)
        = Ring.inverse (p2C_Z L) * (p2C_Z L * -AdjoinRoot.mk (p2C_QE L) (divX (p2C_QE L))) := by
          rw [hmul, mul_one]
      _ = -AdjoinRoot.mk (p2C_QE L) (divX (p2C_QE L)) := by
          rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  refine ⟨⟨-divX (p2C_QE L), 1, ?_⟩, hu, ?_, hinv⟩
  · linear_combination -h0
  · rw [hinv, hmul]

/-- **Audit S4.19 (the element `α`).** `(1 - y) α = 2 + Z + Z⁻¹ = Z⁻¹ (1 + Z)²` in `A_V`. -/
theorem p2C_alpha_spec (L : ℕ) [NeZero L] :
    (1 - RatFunc.X : RatFunc ℚ) • p2C_alpha L = 2 + p2C_Z L + p2C_Zinv L ∧
      (1 - RatFunc.X : RatFunc ℚ) • p2C_alpha L = p2C_Zinv L * (1 + p2C_Z L) ^ 2 := by
  have h1 : (1 - RatFunc.X : RatFunc ℚ) • p2C_alpha L = 2 + p2C_Z L + p2C_Zinv L := by
    rw [p2C_alpha, smul_smul, mul_inv_cancel₀ p2C_one_sub_y_ne_zero, one_smul]
  refine ⟨h1, ?_⟩
  rw [h1]
  linear_combination (-(p2C_Z L) - 2) * (p2C_Z_invertible L).2.2.1

/-! ### Audit S4.20: the folded norm (eq:fold) -/

/-- The basis `1 ⊗ Z^i` of `A_V ⊗_E K` over `K`. -/
def p2C_bK (L : ℕ) [NeZero L] (K : Type*) [CommRing K] [Algebra (RatFunc ℚ) K] :
    Module.Basis (Fin (p2C_pb L).dim) K (K ⊗[RatFunc ℚ] p2C_A L) :=
  Algebra.TensorProduct.basis K (p2C_pb L).basis

/-- The matrix of the multiplication by `x ⊗ a` in `A_V ⊗_E K` is `x` times the matrix of the
multiplication by `a`. -/
theorem p2C_leftMul_tmul (L : ℕ) [NeZero L] (K : Type*) [CommRing K] [Algebra (RatFunc ℚ) K]
    (x : K) (a : p2C_A L) :
    Algebra.leftMulMatrix (p2C_bK L K) (x ⊗ₜ[RatFunc ℚ] a) =
      x • (p2C_mat L a).map (algebraMap (RatFunc ℚ) K) :=
  p2C_mx_leftMul_tmul K (p2C_pb L).basis x a

/-- The matrix of the multiplication by `1 - x α` in `A_V ⊗_E K`. -/
theorem p2C_leftMul_foldElt (L : ℕ) [NeZero L] (K : Type*) [CommRing K]
    [Algebra (RatFunc ℚ) K] (x : K) :
    Algebra.leftMulMatrix (p2C_bK L K) (p2C_foldElt L K x) =
      1 - x • (p2C_mat L (p2C_alpha L)).map (algebraMap (RatFunc ℚ) K) := by
  rw [p2C_foldElt, map_sub, map_one, p2C_leftMul_tmul]

/-- The norm polynomial is the reverse characteristic polynomial `det(1 - ξ M_α)` of the matrix
of the multiplication by `α`. -/
theorem p2C_normPoly_eq (L : ℕ) [NeZero L] :
    p2C_normPoly L = (p2C_mat L (p2C_alpha L)).charpolyRev := by
  rw [p2C_normPoly, Algebra.norm_eq_matrix_det (p2C_bK L (RatFunc ℚ)[X]), p2C_leftMul_foldElt,
    Matrix.charpolyRev]
  rfl

/-- The norm polynomial has constant term one: `Nm(1 - ξ α) = 1` at `ξ = 0`. -/
theorem p2C_normPoly_coeff_zero (L : ℕ) [NeZero L] : (p2C_normPoly L).coeff 0 = 1 := by
  rw [p2C_normPoly_eq, coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]

/-- **Extension of scalars.** For every `E`-algebra `K` and every `x : K`, the norm over `K` of
`1 - x α` in `A_V ⊗_E K` is the value at `x` of the polynomial `Nm(1 - ξ α) ∈ E[ξ]`
(`p2C_normPoly L`). In particular the norm over `E(ξ)`, over `E[ξ]` and over `E⟦ξ⟧` is the same
polynomial in `ξ`. -/
theorem p2C_norm_eq_aeval (L : ℕ) [NeZero L] (K : Type*) [CommRing K] [Algebra (RatFunc ℚ) K]
    (x : K) :
    Algebra.norm K (p2C_foldElt L K x) = aeval x (p2C_normPoly L) := by
  rw [Algebra.norm_eq_matrix_det (p2C_bK L K), p2C_leftMul_foldElt, ← p2C_mx_eval_charpolyRev,
    p2C_mx_charpolyRev_map, eval_map, ← aeval_def, p2C_normPoly_eq]

/-- **Audit S4.20, polynomial form of (eq:fold).** In every `E`-algebra `K`, if
`x (1 + t)² = (1 - y) t` then `N(x) (1 + t)^{2V} = Q_V(t, y)²`, where `N = Nm(1 - ξ α) ∈ E[ξ]`. -/
theorem p2C_fold_poly (L : ℕ) [NeZero L] (K : Type*) [CommRing K] [Algebra (RatFunc ℚ) K]
    (x t : K) (h : x * (1 + t) ^ 2 = algebraMap (RatFunc ℚ) K (1 - RatFunc.X) * t) :
    aeval x (p2C_normPoly L) * (1 + t) ^ (2 * L ^ 3) = aeval t (p2C_QE L) ^ 2 := by
  -- the identity `(1 + t)² Z (1 - x α) = (Z - t)(1 - t Z)` in `A_V ⊗_E K`
  set f := algebraMap (RatFunc ℚ) K with hf
  set T := K ⊗[RatFunc ℚ] p2C_A L with hT
  set inc : p2C_A L →ₐ[RatFunc ℚ] T := Algebra.TensorProduct.includeRight with hinc
  have hincdef : ∀ a : p2C_A L, inc a = (1 : K) ⊗ₜ[RatFunc ℚ] a := fun a ↦ rfl
  set z : T := inc (p2C_Z L) with hz
  set zi : T := inc (p2C_Zinv L) with hzi
  set a : T := inc (p2C_alpha L) with ha
  have h3 : z * zi = 1 := by
    rw [hz, hzi, ← map_mul, (p2C_Z_invertible L).2.2.1, map_one]
  have h2 : algebraMap K T (f (1 - RatFunc.X)) * a = zi * (1 + z) ^ 2 := by
    have h := congrArg inc (p2C_alpha_spec L).2
    rw [map_smul, map_mul, map_pow, map_add, map_one] at h
    rw [← h, ← Algebra.smul_def, hf, algebraMap_smul]
  have h1 : algebraMap K T x * (1 + algebraMap K T t) ^ 2 =
      algebraMap K T (f (1 - RatFunc.X)) * algebraMap K T t := by
    rw [← map_one (algebraMap K T), ← map_add, ← map_pow, ← map_mul, ← map_mul, h]
  have hfold : p2C_foldElt L K x = 1 - algebraMap K T x * a := by
    rw [p2C_foldElt, ha, hincdef, ← Algebra.smul_def, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
  have key : ((1 + t) ^ 2 • z) * p2C_foldElt L K x = (z - t • 1) * (1 - t • z) := by
    rw [hfold, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_pow, map_add, map_one]
    linear_combination (-a * z) * h1 - (algebraMap K T t * z) * h2 -
      (algebraMap K T t * (1 + z) ^ 2) * h3
  -- norms
  have hMZ : Algebra.leftMulMatrix (p2C_bK L K) z = (p2C_mat L (p2C_Z L)).map f := by
    rw [hz, hincdef, p2C_leftMul_tmul, one_smul]
  have hcard : Fintype.card (Fin (p2C_pb L).dim) = L ^ 3 := by
    rw [Fintype.card_fin, p2C_pb_dim]
  have n1 : Algebra.norm K ((1 + t) ^ 2 • z) = (1 + t) ^ (2 * L ^ 3) * (-1) ^ L ^ 3 := by
    rw [Algebra.norm_eq_matrix_det (p2C_bK L K), map_smul, hMZ, Matrix.det_smul, hcard,
      ← pow_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, p2C_mat_Z_det, map_pow, map_neg,
      map_one]
  have n2 : Algebra.norm K (z - t • 1) = (-1) ^ L ^ 3 * aeval t (p2C_QE L) := by
    have hc : ((p2C_mat L (p2C_Z L)).map f).charpoly = (p2C_QE L).map f := by
      rw [Matrix.charpoly_map, p2C_mat_Z_charpoly]
    rw [Algebra.norm_eq_matrix_det (p2C_bK L K), map_sub, map_smul, map_one, hMZ, aeval_def,
      ← eval_map, ← hc, Matrix.eval_charpoly,
      ← neg_sub ((p2C_mat L (p2C_Z L)).map f) (Matrix.scalar _ t), Matrix.det_neg, hcard,
      Matrix.scalar_apply, Matrix.smul_one_eq_diagonal, ← mul_assoc, ← mul_pow, neg_one_mul,
      neg_neg, one_pow, one_mul]
  have n3 : Algebra.norm K (1 - t • z) = aeval t (p2C_QE L) := by
    rw [Algebra.norm_eq_matrix_det (p2C_bK L K), map_sub, map_smul, map_one, hMZ,
      ← p2C_mx_eval_charpolyRev, p2C_mx_charpolyRev_map, p2C_mat_Z_charpolyRev, eval_map,
      aeval_def]
  have hnorm := congrArg (Algebra.norm K) key
  rw [map_mul, map_mul, n1, n2, n3, p2C_norm_eq_aeval] at hnorm
  have hs : ((-1 : K) ^ L ^ 3) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination ((-1 : K) ^ L ^ 3) * hnorm -
    (aeval x (p2C_normPoly L) * (1 + t) ^ (2 * L ^ 3) - aeval t (p2C_QE L) ^ 2) * hs

/-- **Audit S4.20, Theorem `thm:fold`, first line of (eq:fold).** Let `K` and `K'` be fields over
`E` and `φ : K → K'` an `E`-embedding (the paper: `K = E(ξ) ⊆ K' = E(t)`). If `ξ : K` and
`t : K'` satisfy `ξ = (1 - y) t/(1 + t)²`, then
`Nm_{A_V ⊗_E K / K}(1 - ξ α) = Q_V(t, y)²/(1 + t)^{2V}` in `K'`. -/
theorem p2C_fold_norm (L : ℕ) [NeZero L] (K K' : Type*) [Field K] [Field K']
    [Algebra (RatFunc ℚ) K] [Algebra (RatFunc ℚ) K'] (φ : K →ₐ[RatFunc ℚ] K') (x : K) (t : K')
    (h : φ x * (1 + t) ^ 2 = algebraMap (RatFunc ℚ) K' (1 - RatFunc.X) * t) :
    φ (Algebra.norm K (p2C_foldElt L K x)) = aeval t (p2C_QE L) ^ 2 / (1 + t) ^ (2 * L ^ 3) := by
  have hy : algebraMap (RatFunc ℚ) K' (1 - RatFunc.X) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (RatFunc ℚ) K').injective).2 p2C_one_sub_y_ne_zero
  have ht : (1 + t) ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero] at h
    have h1 : t = 0 := by
      rcases mul_eq_zero.1 h.symm with h2 | h2
      · exact absurd h2 hy
      · exact h2
    rw [h1, add_zero] at h0
    exact one_ne_zero h0
  rw [p2C_norm_eq_aeval, ← aeval_algHom_apply, eq_div_iff (pow_ne_zero _ ht)]
  exact p2C_fold_poly L K' (φ x) t h

/-- **Audit S4.20, (eq:fold) in the rational function fields.** With `E(ξ)` and `E(t)` two copies
of the rational function field over `E`, for every `E`-embedding `φ : E(ξ) → E(t)` with
`φ(ξ) = (1 - y) t/(1 + t)²`:
`φ(Nm_{A_V ⊗_E E(ξ)/E(ξ)}(1 - ξ α)) = Q_V(t, y)²/(1 + t)^{2V}`. Such an embedding exists and is
unique (`p2C_xiHom_exists`). -/
theorem p2C_fold (L : ℕ) [NeZero L]
    (φ : RatFunc (RatFunc ℚ) →ₐ[RatFunc ℚ] RatFunc (RatFunc ℚ))
    (hφ : φ RatFunc.X =
      RatFunc.C (1 - RatFunc.X : RatFunc ℚ) * RatFunc.X / (1 + RatFunc.X) ^ 2) :
    φ (Algebra.norm (RatFunc (RatFunc ℚ)) (p2C_foldElt L (RatFunc (RatFunc ℚ)) RatFunc.X)) =
      algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2C_QE L) ^ 2 /
        (1 + RatFunc.X) ^ (2 * L ^ 3) := by
  have h1 : (1 + RatFunc.X : RatFunc (RatFunc ℚ)) ≠ 0 := by
    intro h
    have h2 : (1 + X : (RatFunc ℚ)[X]) = 0 := by
      apply IsFractionRing.injective (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ))
      rw [map_add, map_one, RatFunc.algebraMap_X, h, map_zero]
    have h3 := congrArg (eval 0) h2
    simp at h3
  have h := p2C_fold_norm L (RatFunc (RatFunc ℚ)) (RatFunc (RatFunc ℚ)) φ RatFunc.X RatFunc.X
    (by rw [hφ, RatFunc.algebraMap_eq_C, div_mul_cancel₀ _ (pow_ne_zero 2 h1)])
  rw [h, RatFunc.aeval_X_left_eq_algebraMap]

/-- The substitution `ξ ↦ (1 - y) t/(1 + t)²` defines an `E`-embedding `E(ξ) → E(t)`, and it is
the only one with this value at `ξ`. -/
theorem p2C_xiHom_exists :
    ∃! φ : RatFunc (RatFunc ℚ) →ₐ[RatFunc ℚ] RatFunc (RatFunc ℚ),
      φ RatFunc.X = RatFunc.C (1 - RatFunc.X : RatFunc ℚ) * RatFunc.X / (1 + RatFunc.X) ^ 2 := by
  have h1 : (1 + RatFunc.X : RatFunc (RatFunc ℚ)) ≠ 0 := by
    intro h
    have h2 : (1 + X : (RatFunc ℚ)[X]) = 0 := by
      apply IsFractionRing.injective (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ))
      rw [map_add, map_one, RatFunc.algebraMap_X, h, map_zero]
    have h3 := congrArg (eval 0) h2
    simp at h3
  set f : RatFunc (RatFunc ℚ) :=
    RatFunc.C (1 - RatFunc.X : RatFunc ℚ) * RatFunc.X / (1 + RatFunc.X) ^ 2 with hf
  have hne : ¬∃ c, f = RatFunc.C c := by
    rintro ⟨c, hc⟩
    rw [hf, div_eq_iff (pow_ne_zero 2 h1)] at hc
    have h2 : (C (1 - RatFunc.X : RatFunc ℚ) * X : (RatFunc ℚ)[X]) = C c * (1 + X) ^ 2 := by
      apply IsFractionRing.injective (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ))
      rw [map_mul, map_mul, map_pow, map_add, map_one, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
        RatFunc.algebraMap_C, hc]
    have h3 := congrArg (eval (-1)) h2
    simp at h3
    exact p2C_one_sub_y_ne_zero (by linear_combination -h3)
  have htr := RatFunc.transcendental_of_ne_C f hne
  refine ⟨(IntermediateField.val _).comp (RatFunc.algEquivOfTranscendental f htr).toAlgHom, ?_,
    fun ψ hψ ↦ ?_⟩
  · simp
  · refine IsLocalization.algHom_ext (nonZeroDivisors (RatFunc ℚ)[X]) ?_
    refine Polynomial.algHom_ext ?_
    have hX : (Algebra.algHom (RatFunc ℚ) (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ))) X =
        RatFunc.X := RatFunc.algebraMap_X
    have hψ' : ψ RatFunc.X = f := hψ
    simp only [AlgHom.comp_apply, hX, hψ']
    simp

/-! ### The trace of the resolvent -/

/-- **The resolvent trace over an arbitrary extension of scalars.** Let `K` be an `E`-algebra,
`x : K` and `w` an inverse of `1 - x α` in `A_V ⊗_E K`. Then, with `N = Nm(1 - ξ α) ∈ E[ξ]`,
`Tr(x α (1 - x α)⁻¹) · N(x) = -x N'(x)` (the trace is `-ξ ∂_ξ log Nm(1 - ξ α)`), and
`Tr((1 - x α)⁻¹) = V + Tr(x α (1 - x α)⁻¹)`. -/
theorem p2C_resolvent_trace (L : ℕ) [NeZero L] (K : Type*) [CommRing K]
    [Algebra (RatFunc ℚ) K] (x : K) (w : K ⊗[RatFunc ℚ] p2C_A L)
    (hw : p2C_foldElt L K x * w = 1) :
    Algebra.trace K (K ⊗[RatFunc ℚ] p2C_A L) ((x ⊗ₜ[RatFunc ℚ] p2C_alpha L) * w) *
        aeval x (p2C_normPoly L) = -(x * aeval x (derivative (p2C_normPoly L))) ∧
      Algebra.trace K (K ⊗[RatFunc ℚ] p2C_A L) w =
        (L : K) ^ 3 + Algebra.trace K (K ⊗[RatFunc ℚ] p2C_A L)
          ((x ⊗ₜ[RatFunc ℚ] p2C_alpha L) * w) := by
  set Ma := (p2C_mat L (p2C_alpha L)).map (algebraMap (RatFunc ℚ) K) with hMa
  set W := Algebra.leftMulMatrix (p2C_bK L K) w with hW
  have hUW : (1 - x • Ma) * W = 1 := by
    rw [hW, ← p2C_leftMul_foldElt, ← map_mul, hw, map_one]
  have hj := p2C_mx_jacobi Ma W x hUW
  rw [hMa, p2C_mx_charpolyRev_map, ← p2C_normPoly_eq, derivative_map, eval_map, eval_map,
    ← aeval_def, ← aeval_def, ← hMa] at hj
  have htr : Algebra.trace K (K ⊗[RatFunc ℚ] p2C_A L) ((x ⊗ₜ[RatFunc ℚ] p2C_alpha L) * w) =
      x * (Ma * W).trace := by
    rw [Algebra.trace_eq_matrix_trace (p2C_bK L K), map_mul, p2C_leftMul_tmul, ← hMa, ← hW,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [htr]
    linear_combination x * hj
  · have hw1 : w = 1 + (x ⊗ₜ[RatFunc ℚ] p2C_alpha L) * w := by
      have h := hw
      rw [p2C_foldElt, sub_mul, one_mul] at h
      linear_combination h
    have h1 : Algebra.trace K (K ⊗[RatFunc ℚ] p2C_A L) 1 = (L : K) ^ 3 := by
      rw [Algebra.trace_eq_matrix_trace (p2C_bK L K), map_one, Matrix.trace_one,
        Fintype.card_fin, p2C_pb_dim]
      push_cast
      rfl
    conv_lhs => rw [hw1]
    rw [map_add, h1]

/-- Over a field `K` over `E`, the element `1 - x α` of `A_V ⊗_E K` is invertible as soon as its
norm `N(x)` does not vanish; in particular over `K = E(ξ)` at `x = ξ`. -/
theorem p2C_foldElt_isUnit (L : ℕ) [NeZero L] (K : Type*) [Field K] [Algebra (RatFunc ℚ) K]
    (x : K) (hx : aeval x (p2C_normPoly L) ≠ 0) : IsUnit (p2C_foldElt L K x) := by
  have hdet : LinearMap.det (Algebra.lmul K (K ⊗[RatFunc ℚ] p2C_A L) (p2C_foldElt L K x)) ≠ 0 := by
    rw [← Algebra.norm_apply, p2C_norm_eq_aeval]
    exact hx
  have hfin : FiniteDimensional K (K ⊗[RatFunc ℚ] p2C_A L) :=
    Module.Finite.of_basis (p2C_bK L K)
  let e := LinearMap.equivOfDetNeZero _ hdet
  refine IsUnit.of_mul_eq_one (e.symm 1) ?_
  exact e.apply_symm_apply 1

end

end Ising3D
