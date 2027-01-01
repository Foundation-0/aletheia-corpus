import Ising.PaperII.Results.Definitions.Identification
import Ising.PaperII.Arithmetic.Folding.Fold
import Ising.PaperII.Arithmetic.Folding.Moment

set_option autoImplicit false

/-!
# Paper II challenge: C6, C7

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`evidence/paper2_2026_12_16/challenge_proofs/compare.py`). The proofs use the
library.
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

namespace IsingGalois

section chFTransport

open Ising3D

/-- The identification of `E = FractionRing ℚ[X]` with the library's `RatFunc ℚ`. -/
noncomputable def chF_aux_iota : Ey ≃+* RatFunc ℚ :=
  (IsLocalization.algEquiv (nonZeroDivisors ℚ[X]) Ey (RatFunc ℚ)).toRingEquiv

/-- `chF_aux_iota` is the identity on polynomials. -/
theorem chF_aux_iota_algebraMap (p : ℚ[X]) :
    chF_aux_iota (algebraMap ℚ[X] Ey p) = algebraMap ℚ[X] (RatFunc ℚ) p :=
  (IsLocalization.algEquiv (nonZeroDivisors ℚ[X]) Ey (RatFunc ℚ)).commutes p

/-- `chF_aux_iota` sends `y` to `y`. -/
theorem chF_aux_iota_yE : chF_aux_iota yE = RatFunc.X := by
  rw [yE, ratVar, chF_aux_iota_algebraMap, RatFunc.algebraMap_X]

/-- `chF_aux_iota` sends `1 - y` to `1 - y`. -/
theorem chF_aux_iota_one_sub : chF_aux_iota (1 - yE) = 1 - RatFunc.X := by
  rw [map_sub, map_one, chF_aux_iota_yE]

/-- `chF_aux_iota` on the image of `ℤ[y]`. -/
theorem chF_aux_iota_intToE (p : ℤ[X]) : chF_aux_iota (intToE p) = p2C_iota p := by
  rw [intToE, RingHom.comp_apply, chF_aux_iota_algebraMap]
  rfl

/-- The challenge's `Q_V` over `E` becomes the library's. -/
theorem chF_aux_QE_map (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (QE L).map (chF_aux_iota : Ey →+* RatFunc ℚ) = p2C_QE L := by
  rw [QE, Polynomial.map_map, p2C_QE, ch_QV_eq L hL]
  congr 1
  exact RingHom.ext fun p ↦ chF_aux_iota_intToE p


/-- `Q_V(0, y) = 1` over `E`. -/
theorem chF_aux_QE_coeff_zero (L : ℕ) [NeZero L] (hL : 3 ≤ L) : (QE L).coeff 0 = 1 := by
  apply chF_aux_iota.injective
  rw [map_one, ← RingEquiv.coe_toRingHom, ← Polynomial.coeff_map, chF_aux_QE_map L hL,
    p2C_QE_coeff_zero]

/-- `Q_V` is monic over `E`. -/
theorem chF_aux_QE_monic (L : ℕ) [NeZero L] (hL : 3 ≤ L) : (QE L).Monic := by
  rw [QE, ch_QV_eq L hL]
  exact (exAH_Q_monic L).map _

/-- The class of `Z` in `A_V` has the inverse `-(Q_V(Z, y) - 1)/Z`. -/
theorem chF_aux_root_mul (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    AdjoinRoot.root (QE L) * -AdjoinRoot.mk (QE L) (divX (QE L)) = 1 := by
  have h0 : divX (QE L) * X + 1 = QE L := by
    have h := divX_mul_X_add (QE L)
    rwa [chF_aux_QE_coeff_zero L hL, C_1] at h
  have h1 := congrArg (AdjoinRoot.mk (QE L)) h0
  rw [map_add, map_mul, map_one, AdjoinRoot.mk_X, AdjoinRoot.mk_self] at h1
  linear_combination -h1

/-- The ring map `A_V → p2C_A L` sending `Z` to `Z`, semilinear over `chF_aux_iota`. -/
noncomputable def chF_aux_psi (L : ℕ) [NeZero L] (hL : 3 ≤ L) : AV L →+* p2C_A L :=
  AdjoinRoot.lift ((algebraMap (RatFunc ℚ) (p2C_A L)).comp (chF_aux_iota : Ey →+* RatFunc ℚ))
    (p2C_Z L) (by
      rw [← Polynomial.eval₂_map, chF_aux_QE_map L hL, AdjoinRoot.algebraMap_eq, p2C_Z,
        AdjoinRoot.eval₂_root])

/-- `chF_aux_psi` on scalars. -/
theorem chF_aux_psi_algebraMap (L : ℕ) [NeZero L] (hL : 3 ≤ L) (c : Ey) :
    chF_aux_psi L hL (algebraMap Ey (AV L) c) =
      algebraMap (RatFunc ℚ) (p2C_A L) (chF_aux_iota c) := by
  change AdjoinRoot.lift _ _ _ (AdjoinRoot.of (QE L) c) = _
  rw [AdjoinRoot.lift_of]
  rfl

/-- `chF_aux_psi` sends `Z` to `Z`. -/
theorem chF_aux_psi_root (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    chF_aux_psi L hL (AdjoinRoot.root (QE L)) = p2C_Z L := by
  rw [chF_aux_psi, AdjoinRoot.lift_root]

/-- `chF_aux_psi` sends `α` to `α`. -/
theorem chF_aux_psi_alpha (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    chF_aux_psi L hL (alphaV L) = p2C_alpha L := by
  have hu : IsUnit (AdjoinRoot.root (QE L)) := IsUnit.of_mul_eq_one _ (chF_aux_root_mul L hL)
  have h1 : chF_aux_psi L hL (Ring.inverse (AdjoinRoot.root (QE L))) * p2C_Z L = 1 := by
    rw [← chF_aux_psi_root L hL, ← map_mul, Ring.inverse_mul_cancel _ hu, map_one]
  have h2 : chF_aux_psi L hL (Ring.inverse (AdjoinRoot.root (QE L))) = p2C_Zinv L :=
    left_inv_eq_right_inv h1 (p2C_Z_invertible L).2.2.1
  rw [alphaV, map_mul, map_add, map_add, map_ofNat, chF_aux_psi_algebraMap, chF_aux_psi_root, h2,
    p2C_alpha, Algebra.smul_def, map_inv₀, chF_aux_iota_one_sub]

/-- Coordinates under a ring map that is semilinear and sends a basis to a basis. -/
theorem chF_aux_repr_map {R R' A A' : Type*} [CommRing R] [CommRing R'] [CommRing A]
    [CommRing A'] [Algebra R A] [Algebra R' A'] (f : R →+* R') (ψ : A →+* A')
    (hψ : ∀ c, ψ (algebraMap R A c) = algebraMap R' A' (f c)) {n : Type*} [Fintype n]
    (b : Module.Basis n R A) (b' : Module.Basis n R' A') (hb : ∀ i, ψ (b i) = b' i)
    (a : A) (i : n) : b'.repr (ψ a) i = f (b.repr a i) := by
  have h : ψ a = ∑ j, f (b.repr a j) • b' j := by
    conv_lhs => rw [← b.sum_repr a]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hψ, hb]
  rw [h, b'.repr_sum_self]

/-- Matrices of multiplication under a ring map that is semilinear and sends a basis to a
basis. -/
theorem chF_aux_leftMulMatrix_map {R R' A A' : Type*} [CommRing R] [CommRing R'] [CommRing A]
    [CommRing A'] [Algebra R A] [Algebra R' A'] (f : R →+* R') (ψ : A →+* A')
    (hψ : ∀ c, ψ (algebraMap R A c) = algebraMap R' A' (f c)) {n : Type*} [Fintype n]
    [DecidableEq n] (b : Module.Basis n R A) (b' : Module.Basis n R' A')
    (hb : ∀ i, ψ (b i) = b' i) (a : A) :
    (Algebra.leftMulMatrix b a).map f = Algebra.leftMulMatrix b' (ψ a) := by
  ext i j
  rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    ← hb, ← map_mul, chF_aux_repr_map f ψ hψ b b' hb]

/-- The norm of `1 - x a` after extension of scalars is the reverse characteristic polynomial of
the matrix of `a`, evaluated at `x`. -/
theorem chF_aux_norm_one_sub {R A K : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing K] [Algebra R K] {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis n R A) (x : K) (a : A) :
    Algebra.norm K (1 - x ⊗ₜ[R] a) = aeval x (Algebra.leftMulMatrix b a).charpolyRev := by
  rw [Algebra.norm_eq_matrix_det (Algebra.TensorProduct.basis K b), map_sub, map_one,
    p2C_mx_leftMul_tmul, ← p2C_mx_eval_charpolyRev, p2C_mx_charpolyRev_map, eval_map,
    ← aeval_def]

/-- The power basis `1, Z, …` of `A_V`. -/
noncomputable def chF_aux_pb (L : ℕ) [NeZero L] (hL : 3 ≤ L) : PowerBasis Ey (AV L) :=
  AdjoinRoot.powerBasis' (chF_aux_QE_monic L hL)

/-- The generator of `chF_aux_pb` is `Z`. -/
theorem chF_aux_pb_gen (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (chF_aux_pb L hL).gen = AdjoinRoot.root (QE L) :=
  rfl

/-- The two power bases have the same size. -/
theorem chF_aux_dim (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (chF_aux_pb L hL).dim = (p2C_pb L).dim := by
  rw [chF_aux_pb, p2C_pb, AdjoinRoot.powerBasis'_dim, AdjoinRoot.powerBasis'_dim,
    ← chF_aux_QE_map L hL, Polynomial.natDegree_map]

/-- The basis `1, Z, …` of the library's `A_V`, indexed like `chF_aux_pb`. -/
noncomputable def chF_aux_basis (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    Module.Basis (Fin (chF_aux_pb L hL).dim) (RatFunc ℚ) (p2C_A L) :=
  (p2C_pb L).basis.reindex (finCongr (chF_aux_dim L hL).symm)

/-- `chF_aux_psi` sends the basis to the basis. -/
theorem chF_aux_psi_basis (L : ℕ) [NeZero L] (hL : 3 ≤ L) (i : Fin (chF_aux_pb L hL).dim) :
    chF_aux_psi L hL ((chF_aux_pb L hL).basis i) = chF_aux_basis L hL i := by
  rw [chF_aux_basis, Module.Basis.reindex_apply, PowerBasis.coe_basis, PowerBasis.coe_basis,
    map_pow, p2C_pb_gen, chF_aux_pb_gen, chF_aux_psi_root]
  rfl

/-- The matrix of multiplication by `a` is carried to the library's. -/
theorem chF_aux_mat (L : ℕ) [NeZero L] (hL : 3 ≤ L) (a : AV L) :
    (Algebra.leftMulMatrix (chF_aux_pb L hL).basis a).map (chF_aux_iota : Ey →+* RatFunc ℚ) =
      Algebra.leftMulMatrix (chF_aux_basis L hL) (chF_aux_psi L hL a) :=
  chF_aux_leftMulMatrix_map _ _ (chF_aux_psi_algebraMap L hL) _ _ (chF_aux_psi_basis L hL) a

/-- Traces are carried to the library's. -/
theorem chF_aux_trace (L : ℕ) [NeZero L] (hL : 3 ≤ L) (a : AV L) :
    chF_aux_iota (Algebra.trace Ey (AV L) a) =
      Algebra.trace (RatFunc ℚ) (p2C_A L) (chF_aux_psi L hL a) := by
  rw [Algebra.trace_eq_matrix_trace (chF_aux_pb L hL).basis,
    Algebra.trace_eq_matrix_trace (chF_aux_basis L hL), ← chF_aux_mat L hL]
  simp [Matrix.trace, map_sum]

/-- `B_{V,n}` is the library's. -/
theorem chF_aux_BV (L : ℕ) [NeZero L] (hL : 3 ≤ L) (n : ℕ) :
    chF_aux_iota (BV L n) = p2C_BV L n := by
  rw [BV, p2C_BV, map_mul, chF_aux_trace L hL, map_pow, chF_aux_psi_alpha L hL, map_inv₀, map_mul,
    map_pow, map_natCast, map_ofNat]


/-- `Nm(1 - ξ α)` over `E[ξ]` is the reverse characteristic polynomial of the matrix of `α`. -/
theorem chF_aux_foldNormPoly (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    foldNormPoly L =
      (Algebra.leftMulMatrix (chF_aux_pb L hL).basis (alphaV L)).charpolyRev := by
  rw [foldNormPoly, chF_aux_norm_one_sub (chF_aux_pb L hL).basis, aeval_X_left_apply]

/-- `Nm(1 - ξ α)` is the library's norm polynomial. -/
theorem chF_aux_normPoly_map (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (foldNormPoly L).map (chF_aux_iota : Ey →+* RatFunc ℚ) = p2C_normPoly L := by
  rw [chF_aux_foldNormPoly L hL, ← p2C_mx_charpolyRev_map, chF_aux_mat, chF_aux_psi_alpha,
    p2C_normPoly, p2C_foldElt, chF_aux_norm_one_sub (chF_aux_basis L hL), aeval_X_left_apply]

/-- `Nm(1 - ξ α) = 1` at `ξ = 0`. -/
theorem chF_aux_foldNormPoly_coeff_zero (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (foldNormPoly L).coeff 0 = 1 := by
  rw [chF_aux_foldNormPoly L hL, coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]

/-- The formal logarithm commutes with a change of coefficients. -/
theorem chF_aux_map_logOf {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (h : A →+* B) (f : A⟦X⟧) (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.map h (PowerSeries.logOf f) = PowerSeries.logOf (PowerSeries.map h f) := by
  have hs : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_sub, hf, map_one, sub_self])
  have h1 := PowerSeries.map_subst (h := h) hs (PowerSeries.log A)
  rw [PowerSeries.map_log, map_sub, map_one] at h1
  rw [PowerSeries.logOf_eq, PowerSeries.logOf_eq]
  exact h1

/-- Scalar multiples under the change of coefficients `chF_aux_iota`. -/
theorem chF_aux_map_smul (c : Ey) (f : Ey⟦X⟧) :
    PowerSeries.map (chF_aux_iota : Ey →+* RatFunc ℚ) (c • f) =
      chF_aux_iota c • PowerSeries.map (chF_aux_iota : Ey →+* RatFunc ℚ) f := by
  rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.map_C]
  rfl

/-- The change of coefficients `chF_aux_iota` is injective on power series. -/
theorem chF_aux_map_injective :
    Function.Injective (PowerSeries.map (chF_aux_iota : Ey →+* RatFunc ℚ)) := by
  intro f g h
  refine PowerSeries.ext fun n ↦ chF_aux_iota.injective ?_
  have h1 := congrArg (PowerSeries.coeff n) h
  rwa [PowerSeries.coeff_map, PowerSeries.coeff_map] at h1

/-- `𝓕_V` is the library's. -/
theorem chF_aux_calFV (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    PowerSeries.map (chF_aux_iota : Ey →+* RatFunc ℚ) (calFV L) = p2C_FV L := by
  rw [calFV, p2C_FV, p2C_norm_series, map_neg, chF_aux_map_smul, chF_aux_map_logOf,
    ← Polynomial.polynomial_map_coe, chF_aux_normPoly_map L hL, map_inv₀, map_mul, map_pow,
    map_natCast, map_ofNat]
  rw [Polynomial.constantCoeff_coe, chF_aux_foldNormPoly_coeff_zero L hL]

/-- The series `ξ(t)` is the library's. -/
theorem chF_aux_xiSeries :
    PowerSeries.map (chF_aux_iota : Ey →+* RatFunc ℚ) xiSeries = p2C_xiE := by
  rw [xiSeries, mul_assoc]
  change PowerSeries.map _ (PowerSeries.C (1 - yE) * p2C_sSer Ey) = _
  rw [map_mul, PowerSeries.map_C, p2C_sSer_map, p2C_xiE, RingEquiv.coe_toRingHom,
    chF_aux_iota_one_sub]

/-- The series `ξ(t)` has no constant term. -/
theorem chF_aux_xiSeries_constantCoeff : PowerSeries.constantCoeff xiSeries = 0 := by
  rw [xiSeries, map_mul, map_mul, PowerSeries.constantCoeff_X, mul_zero, zero_mul]

/-- `1 - ξ α` is invertible in `E⟦ξ⟧ ⊗_E A_V`. -/
theorem chF_aux_isUnit (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    IsUnit (1 - (PowerSeries.X : Ey⟦X⟧) ⊗ₜ[Ey] alphaV L) := by
  set b := Algebra.TensorProduct.basis Ey⟦X⟧ (chF_aux_pb L hL).basis with hb
  have hN : IsUnit (LinearMap.det (Algebra.lmul Ey⟦X⟧ (Ey⟦X⟧ ⊗[Ey] AV L)
      (1 - (PowerSeries.X : Ey⟦X⟧) ⊗ₜ[Ey] alphaV L))) := by
    rw [← Algebra.norm_apply, chF_aux_norm_one_sub (chF_aux_pb L hL).basis, p2C_aeval_X_series,
      ← chF_aux_foldNormPoly L hL]
    refine PowerSeries.isUnit_iff_constantCoeff.2 ?_
    rw [Polynomial.constantCoeff_coe, chF_aux_foldNormPoly_coeff_zero L hL]
    exact isUnit_one
  have hfin : Module.Finite Ey⟦X⟧ (Ey⟦X⟧ ⊗[Ey] AV L) := Module.Finite.of_basis b
  have hfree : Module.Free Ey⟦X⟧ (Ey⟦X⟧ ⊗[Ey] AV L) := Module.Free.of_basis b
  obtain ⟨g, hg⟩ := ((LinearMap.isUnit_iff_isUnit_det _).2 hN).exists_right_inv
  refine IsUnit.of_mul_eq_one (g 1) ?_
  exact congrArg (fun φ : Module.End Ey⟦X⟧ (Ey⟦X⟧ ⊗[Ey] AV L) ↦ φ 1) hg

/-- The expansion `𝓑_V = Σ_{n ≥ 1} B_{V,n} ξⁿ`. -/
theorem chF_aux_calBV (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    calBV L = PowerSeries.mk (fun n ↦ if n = 0 then 0 else BV L n) := by
  set M := Algebra.leftMulMatrix (chF_aux_pb L hL).basis (alphaV L) with hM
  set bK := Algebra.TensorProduct.basis Ey⟦X⟧ (chF_aux_pb L hL).basis with hbK
  set w := Ring.inverse (1 - (PowerSeries.X : Ey⟦X⟧) ⊗ₜ[Ey] alphaV L) with hw
  set W := Algebra.leftMulMatrix bK w with hW
  have e : Algebra.leftMulMatrix bK (1 - (PowerSeries.X : Ey⟦X⟧) ⊗ₜ[Ey] alphaV L) =
      1 - (PowerSeries.X : Ey⟦X⟧) • M.map PowerSeries.C := by
    rw [map_sub, map_one, hbK, p2C_mx_leftMul_tmul]
    rfl
  have hUW : (1 - (PowerSeries.X : Ey⟦X⟧) • M.map PowerSeries.C) * W = 1 := by
    rw [← e, hW, ← map_mul, Ring.mul_inverse_cancel _ (chF_aux_isUnit L hL), map_one]
  have hWg : W = p2C_mx_geom M := by
    have h1 := mul_eq_one_comm.mp hUW
    calc W = W * ((1 - (PowerSeries.X : Ey⟦X⟧) • M.map PowerSeries.C) * p2C_mx_geom M) := by
          rw [p2C_mx_geom_mul, mul_one]
      _ = p2C_mx_geom M := by rw [← mul_assoc, h1, one_mul]
  have htr0 : (M.map (PowerSeries.C : Ey →+* Ey⟦X⟧) * p2C_mx_geom M).trace =
      PowerSeries.mk fun k ↦ (M ^ (k + 1)).trace := by
    ext k
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, p2C_mx_geom,
      Matrix.map_apply, Matrix.of_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ', Matrix.mul_apply]
  have htr : Algebra.trace Ey⟦X⟧ (Ey⟦X⟧ ⊗[Ey] AV L)
      (((PowerSeries.X : Ey⟦X⟧) ⊗ₜ[Ey] alphaV L) * w) =
        PowerSeries.X * PowerSeries.mk fun k ↦ (M ^ (k + 1)).trace := by
    rw [Algebra.trace_eq_matrix_trace bK, map_mul, hbK, p2C_mx_leftMul_tmul, ← hbK, ← hW, hWg,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← htr0]
    rfl
  rw [calBV, ← hw, htr]
  ext n
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk]
  rcases n with _ | k
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero k), BV,
      Algebra.trace_eq_matrix_trace (chF_aux_pb L hL).basis, map_pow, smul_eq_mul]

end chFTransport

/-- **C6 (Theorem `thm:fold`, folded norm and trace).** On the periodic cube of side `L ≥ 3` (for
`L = 1, 2` the nearest-neighbour graph is not six-regular and the norm identity fails). In
`A_V = E[Z]/(Q_V(Z, y))` the class `Z`
is invertible. With `α = (2 + Z + Z⁻¹)/(1 - y)`: `B_{V,n} = (2V)⁻¹ Tr(α^n) = (2V)⁻¹ Σ_j α_j^n`
over the zeros `r_j` of `Q_V` with multiplicity, `α_j = (2 + r_j + r_j⁻¹)/(1 - y)`, in every field
where `Q_V` splits; `Nm_{A_V ⊗ E(ξ)/E(ξ)}(1 - ξα) = Q_V(t, y)²/(1 + t)^{2V}` (eq:fold); the formal
expansions of `𝓕_V = -(2V)⁻¹ log Nm(1 - ξα)` and `𝓑_V = (2V)⁻¹ Tr(ξα/(1 - ξα))` are
`Σ B_{V,n} ξ^n/n` and `Σ B_{V,n} ξ^n = ξ ∂_ξ 𝓕_V` (eq:foldseries); and
`V⁻¹ log Q_V(t, y) = log(1 + t) - 𝓕_V((1 - y)t/(1 + t)², y)` (eq:fold-log). -/
theorem folded_norm_and_trace (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    IsUnit (AdjoinRoot.root (QE L)) ∧
    (∀ (F : Type) [Field F] [Algebra Ey F], ((QE L).map (algebraMap Ey F)).Splits →
      ∀ n : ℕ, algebraMap Ey F (BV L n) = (2 * (L : F) ^ 3)⁻¹ *
        (((QE L).map (algebraMap Ey F)).roots.map fun r ↦
          ((2 + r + r⁻¹) / algebraMap Ey F (1 - yE)) ^ n).sum) ∧
    ((Algebra.norm xiField (1 - IntermediateField.AdjoinSimple.gen Ey xiE ⊗ₜ[Ey] alphaV L) :
        xiField) : RatFn Ey) = aeval tE (QE L) ^ 2 / (1 + tE) ^ (2 * L ^ 3) ∧
    calFV L = PowerSeries.mk (fun n ↦ (n : Ey)⁻¹ * BV L n) ∧
    calBV L = PowerSeries.mk (fun n ↦ if n = 0 then 0 else BV L n) ∧
    calBV L = PowerSeries.X * PowerSeries.derivative (R := Ey) (calFV L) ∧
    ((L : Ey) ^ 3)⁻¹ • PowerSeries.logOf (QE L : Ey⟦X⟧) =
      PowerSeries.logOf (1 + PowerSeries.X) - (calFV L).subst xiSeries := by
  have hF : calFV L = PowerSeries.mk (fun n ↦ (n : Ey)⁻¹ * BV L n) := by
    apply chF_aux_map_injective
    rw [chF_aux_calFV L hL, (Ising3D.p2C_foldseries L).1]
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk, RingEquiv.coe_toRingHom]
    split_ifs with h
    · subst h
      simp
    · rw [map_mul, map_inv₀, map_natCast, chF_aux_BV L hL]
  have hB := chF_aux_calBV L hL
  refine ⟨IsUnit.of_mul_eq_one _ (chF_aux_root_mul L hL), ?_, ?_, hF, hB, ?_, ?_⟩
  · intro F _ _ hFs n
    let _ : Algebra (RatFunc ℚ) F :=
      ((algebraMap Ey F).comp (chF_aux_iota.symm : RatFunc ℚ →+* Ey)).toAlgebra
    have hc : ∀ c : Ey, algebraMap (RatFunc ℚ) F (chF_aux_iota c) = algebraMap Ey F c :=
      fun c ↦ by simp [RingHom.algebraMap_toAlgebra]
    have hmap : (Ising3D.p2C_QE L).map (algebraMap (RatFunc ℚ) F) =
        (QE L).map (algebraMap Ey F) := by
      rw [← chF_aux_QE_map L hL, Polynomial.map_map]
      congr 1
      exact RingHom.ext hc
    obtain ⟨-, h⟩ := ((Ising3D.p2S_fold L).2.2.1 n).2 F (hmap ▸ hFs)
    rw [hmap, ← chF_aux_BV L hL, hc, ← chF_aux_iota_yE, hc] at h
    rw [map_sub, map_one]
    exact h
  · rw [chF_aux_norm_one_sub (chF_aux_pb L hL).basis, ← chF_aux_foldNormPoly L hL]
    have hval : ((aeval (IntermediateField.AdjoinSimple.gen Ey xiE) (foldNormPoly L) : xiField) :
        RatFn Ey) = aeval xiE (foldNormPoly L) :=
      (Polynomial.aeval_algHom_apply xiField.val _ _).symm
    rw [hval]
    let _ : Algebra (RatFunc ℚ) (RatFn Ey) :=
      ((algebraMap Ey (RatFn Ey)).comp (chF_aux_iota.symm : RatFunc ℚ →+* Ey)).toAlgebra
    have hc : ∀ c : Ey, algebraMap (RatFunc ℚ) (RatFn Ey) (chF_aux_iota c) =
        algebraMap Ey (RatFn Ey) c := fun c ↦ by simp [RingHom.algebraMap_toAlgebra]
    have hav : ∀ (p : Ey[X]) (z : RatFn Ey),
        aeval z (p.map (chF_aux_iota : Ey →+* RatFunc ℚ)) = aeval z p := by
      intro p z
      rw [aeval_def, aeval_def, eval₂_map]
      congr 1
      exact RingHom.ext hc
    have h1t : (1 + tE : RatFn Ey) ≠ 0 := by
      have h0 : (1 + X : Ey[X]) ≠ 0 := fun h ↦ by simpa using congrArg (eval 0) h
      have h2 := (map_ne_zero_iff _ (IsFractionRing.injective Ey[X] (RatFn Ey))).2 h0
      rwa [map_add, map_one] at h2
    have hx : xiE * (1 + tE) ^ 2 = algebraMap (RatFunc ℚ) (RatFn Ey) (1 - RatFunc.X) * tE := by
      rw [← chF_aux_iota_one_sub, hc, xiE, div_mul_cancel₀ _ (pow_ne_zero 2 h1t)]
    have h := Ising3D.p2C_fold_poly L (RatFn Ey) xiE tE hx
    rw [← chF_aux_normPoly_map L hL, hav, ← chF_aux_QE_map L hL, hav] at h
    rw [eq_div_iff (pow_ne_zero _ h1t)]
    exact h
  · rw [hB, hF]
    ext n
    rcases n with _ | k
    · simp
    · rw [PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero k), PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
      have hk : ((k + 1 : ℕ) : Ey) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
      push_cast at hk ⊢
      field_simp
  · apply chF_aux_map_injective
    have hsx : PowerSeries.HasSubst xiSeries :=
      PowerSeries.HasSubst.of_constantCoeff_zero' chF_aux_xiSeries_constantCoeff
    have hs : PowerSeries.map (chF_aux_iota : Ey →+* RatFunc ℚ) ((calFV L).subst xiSeries) =
        (Ising3D.p2C_FV L).subst Ising3D.p2C_xiE := by
      have h1 := PowerSeries.map_subst (h := (chF_aux_iota : Ey →+* RatFunc ℚ)) hsx (calFV L)
      have h2 : MvPowerSeries.map (chF_aux_iota : Ey →+* RatFunc ℚ) xiSeries = Ising3D.p2C_xiE :=
        chF_aux_xiSeries
      rw [chF_aux_calFV L hL, h2] at h1
      exact h1
    have hQ : PowerSeries.constantCoeff (QE L : Ey⟦X⟧) = 1 := by
      rw [Polynomial.constantCoeff_coe, chF_aux_QE_coeff_zero L hL]
    rw [map_sub, hs, chF_aux_map_logOf _ _ (by simp), map_add, map_one, PowerSeries.map_X,
      PowerSeries.logOf_one_add_X, chF_aux_map_smul, chF_aux_map_logOf _ _ hQ,
      ← Polynomial.polynomial_map_coe, chF_aux_QE_map L hL, map_inv₀, map_pow, map_natCast]
    exact Ising3D.p2C_fold_log L

/-- **C7 (Theorem `thm:moment`, moment transform).** For every `n ≥ 1` the value of `B_{V,n}` is
independent of `L` once `L > 2n`, and its stable value `B_n(y) ∈ ℚ(y)` satisfies
`(1 - y)^n B_n(y) = ½ binom(2n, n) + Σ_{m=1}^n binom(2n, n+m) G_m(y)` (eq:moment). Along periodic
cubes the coefficients of `𝓕_V` and `𝓑_V` converge to those of `𝓕 = Σ B_n ξ^n/n` and
`𝓑 = Σ B_n ξ^n` (eq:canonicalF) (they are eventually constant), and
`f(t, y) = log(1 + t) - 𝓕((1 - y)t/(1 + t)², y)` (eq:ftransform). -/
theorem moment_transform :
    (∀ n : ℕ, 1 ≤ n → ∀ (L L' : ℕ) [NeZero L] [NeZero L'], 2 * n < L → 2 * n < L' →
      BV L n = BV L' n) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ (L : ℕ) [NeZero L], 2 * n < L →
      (1 - yE) ^ n * BV L n = algebraMap ℚ[X] Ey (Cpoly n)) ∧
    (∀ n : ℕ, ∀ᶠ L : ℕ in atTop, PowerSeries.coeff n (calFV (L + 1)) =
      (n : Ey)⁻¹ * (algebraMap ℚ[X] Ey (Cpoly n) / (1 - yE) ^ n)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ᶠ L : ℕ in atTop, PowerSeries.coeff n (calBV (L + 1)) =
      algebraMap ℚ[X] Ey (Cpoly n) / (1 - yE) ^ n) ∧
    fSeries.map (algebraMap ℚ[X] Ey) = PowerSeries.logOf (1 + PowerSeries.X) -
      (PowerSeries.mk fun n ↦ (n : Ey)⁻¹ * (algebraMap ℚ[X] Ey (Cpoly n) / (1 - yE) ^ n)).subst
        xiSeries := by
  have hy : (1 - yE) ≠ 0 := fun h ↦ Ising3D.p2C_one_sub_y_ne_zero (by
    rw [← chF_aux_iota_one_sub, h, map_zero])
  have hC : ∀ n : ℕ, 1 ≤ n → Ising3D.p2C_iota (Ising3D.exAE_C n) =
      (1 - RatFunc.X : RatFunc ℚ) ^ n * Ising3D.p2C_iota (Ising3D.exAE_B n) := fun n hn ↦ by
    rw [(Ising3D.exAE_height_divisibility n hn).1, map_mul, map_pow, map_sub, map_one,
      Ising3D.p2C_iota_eq X, Polynomial.map_X, Ising3D.p2C_iotaQ_X]
  have hCp : ∀ n : ℕ, 1 ≤ n → chF_aux_iota (algebraMap ℚ[X] Ey (Cpoly n)) =
      Ising3D.p2C_iota (Ising3D.exAE_C n) := fun n hn ↦ by
    rw [chF_aux_iota_algebraMap, ch_Cpoly_eq n hn]
    rfl
  have hstab : ∀ n : ℕ, 1 ≤ n → ∀ (L : ℕ) [NeZero L], 2 * n < L →
      chF_aux_iota (BV L n) = Ising3D.p2C_iota (Ising3D.exAE_B n) := fun n hn L _ hL ↦ by
    rw [chF_aux_BV L (by omega), Ising3D.p2C_BV_stable L n hn (by omega)]
  have hmom : ∀ n : ℕ, 1 ≤ n → ∀ (L : ℕ) [NeZero L], 2 * n < L →
      (1 - yE) ^ n * BV L n = algebraMap ℚ[X] Ey (Cpoly n) := fun n hn L _ hL ↦ by
    apply chF_aux_iota.injective
    rw [map_mul, map_pow, chF_aux_iota_one_sub, hstab n hn L hL, hCp n hn, hC n hn]
  have hBV : ∀ n : ℕ, 1 ≤ n → ∀ (L : ℕ) [NeZero L], 2 * n < L →
      BV L n = algebraMap ℚ[X] Ey (Cpoly n) / (1 - yE) ^ n := fun n hn L _ hL ↦ by
    rw [eq_div_iff (pow_ne_zero n hy), mul_comm, hmom n hn L hL]
  refine ⟨fun n hn L L' _ _ hL hL' ↦ chF_aux_iota.injective (by
    rw [hstab n hn L hL, hstab n hn L' hL']), hmom, fun n ↦ ?_, fun n hn ↦ ?_, ?_⟩
  · refine Filter.eventually_atTop.2 ⟨2 * n + 2, fun L hL ↦ ?_⟩
    rw [(folded_norm_and_trace (L + 1) (by omega)).2.2.2.1, PowerSeries.coeff_mk]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [hBV n hn (L + 1) (by omega)]
  · refine Filter.eventually_atTop.2 ⟨2 * n + 2, fun L hL ↦ ?_⟩
    rw [(folded_norm_and_trace (L + 1) (by omega)).2.2.2.2.1, PowerSeries.coeff_mk,
      ite_eq_right (by omega : n ≠ 0), hBV n hn (L + 1) (by omega)]
  · have hfs : fSeries = Ising3D.p2C_fser := by
      ext m
      rw [fSeries, Ising3D.p2C_fser, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · rw [ite_eq_right hm.ne', ch_G_eq m hm]
    have hsx : PowerSeries.HasSubst xiSeries :=
      PowerSeries.HasSubst.of_constantCoeff_zero' chF_aux_xiSeries_constantCoeff
    have hsQ : PowerSeries.HasSubst Ising3D.p2C_xiQ :=
      PowerSeries.HasSubst.of_constantCoeff_zero' Ising3D.p2C_xiQ_constantCoeff
    have hcomp : (chF_aux_iota : Ey →+* RatFunc ℚ).comp (algebraMap ℚ[X] Ey) =
        Ising3D.p2C_iotaQ := RingHom.ext chF_aux_iota_algebraMap
    set g : Ey⟦X⟧ := PowerSeries.mk fun n ↦ (n : Ey)⁻¹ *
      (algebraMap ℚ[X] Ey (Cpoly n) / (1 - yE) ^ n) with hg
    have hgm : PowerSeries.map (chF_aux_iota : Ey →+* RatFunc ℚ) g =
        PowerSeries.map Ising3D.p2C_iotaQ Ising3D.p2C_Fser := by
      ext n
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map, hg, Ising3D.p2C_Fser,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, RingEquiv.coe_toRingHom]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [ite_eq_right hn.ne', Ising3D.p2C_iotaQ_smul, ← Ising3D.p2C_iota_eq, map_mul,
          map_inv₀, map_natCast, map_div₀, hCp n hn, map_pow, chF_aux_iota_one_sub, hC n hn,
          mul_div_cancel_left₀ _ (pow_ne_zero n Ising3D.p2C_one_sub_y_ne_zero)]
        push_cast
        rfl
    have hs : PowerSeries.map (chF_aux_iota : Ey →+* RatFunc ℚ) (g.subst xiSeries) =
        (PowerSeries.map Ising3D.p2C_iotaQ Ising3D.p2C_Fser).subst Ising3D.p2C_xiE := by
      have h1 := PowerSeries.map_subst (h := (chF_aux_iota : Ey →+* RatFunc ℚ)) hsx g
      have h2 : MvPowerSeries.map (chF_aux_iota : Ey →+* RatFunc ℚ) xiSeries = Ising3D.p2C_xiE :=
        chF_aux_xiSeries
      rw [hgm, h2] at h1
      exact h1
    have hs' : PowerSeries.map Ising3D.p2C_iotaQ (Ising3D.p2C_Fser.subst Ising3D.p2C_xiQ) =
        (PowerSeries.map Ising3D.p2C_iotaQ Ising3D.p2C_Fser).subst Ising3D.p2C_xiE := by
      have h1 := PowerSeries.map_subst (h := Ising3D.p2C_iotaQ) hsQ Ising3D.p2C_Fser
      have h2 : MvPowerSeries.map Ising3D.p2C_iotaQ Ising3D.p2C_xiQ = Ising3D.p2C_xiE :=
        Ising3D.p2C_xiQ_map
      rw [h2] at h1
      exact h1
    apply chF_aux_map_injective
    rw [map_sub, hs, chF_aux_map_logOf _ _ (by simp), map_add, map_one, PowerSeries.map_X,
      PowerSeries.logOf_one_add_X, ← RingHom.comp_apply, ← PowerSeries.map_comp, hcomp, hfs,
      Ising3D.p2C_ftransform, map_sub, PowerSeries.map_log, hs']

end IsingGalois
