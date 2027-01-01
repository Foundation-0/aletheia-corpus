import Ising.PaperII.Arithmetic.FoldedAlgebra.Definitions

/-!
# Stage P2C: matrices, the reverse characteristic polynomial and the trace of the resolvent

General lemmas used for Theorem `thm:fold` of Paper II (no Ising content).

* `p2C_mx_leftMul_tmul`: the matrix of the multiplication by `x ⊗ a` in a base-changed algebra
  `K ⊗_R A`, in the basis `1 ⊗ b_i`, is `x` times the matrix of the multiplication by `a`.
* `p2C_mx_jacobi`: for a square matrix `M` over a commutative ring and an inverse `W` of
  `1 - c M`, `f'(c) = -f(c) Tr(M W)` where `f(ξ) = det(1 - ξ M)` is the reverse characteristic
  polynomial (Jacobi's formula along the pencil `1 - ξ M`).
* `p2C_mx_geom`, `p2C_mx_geom_mul`: the inverse `Σ_k ξ^k M^k` of `1 - ξ M` over the power series
  ring.
* `p2C_mx_trace_log`: `∂_ξ det(1 - ξ M) = -det(1 - ξ M) Σ_{k ≥ 0} Tr(M^{k+1}) ξ^k` as formal
  power series (the logarithmic derivative of the determinant is a trace; the paper's
  eq:trace-log in differentiated form).
* `p2C_mx_prod_linear`: the same identity for a product `∏ (1 - a ξ)` and the power sums of the
  `a`.
* `p2C_mx_logder_unique`: a power series over a field of characteristic zero is determined by
  its constant term and its logarithmic derivative.
-/

open Polynomial
open scoped TensorProduct PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The matrix of the multiplication by `x ⊗ a` in the base-changed algebra `K ⊗_R A`, in the
basis `1 ⊗ b_i`, is `x` times the image of the matrix of the multiplication by `a` in the basis
`b`. -/
theorem p2C_mx_leftMul_tmul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (K : Type*) [CommRing K] [Algebra R K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (x : K) (a : A) :
    Algebra.leftMulMatrix (Algebra.TensorProduct.basis K b) (x ⊗ₜ[R] a) =
      x • (Algebra.leftMulMatrix b a).map (algebraMap R K) := by
  have h1 : (x ⊗ₜ[R] a : K ⊗[R] A) = x • ((1 : K) ⊗ₜ[R] a) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h1, map_smul, Algebra.leftMulMatrix_apply, ← Algebra.baseChange_lmul,
    LinearMap.toMatrix_baseChange, ← Algebra.leftMulMatrix_apply]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The reverse characteristic polynomial commutes with a change of the coefficient ring. -/
theorem p2C_mx_charpolyRev_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix n n R) : (M.map f).charpolyRev = M.charpolyRev.map f := by
  rw [Matrix.charpolyRev, Matrix.charpolyRev, ← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  ext i j
  rcases eq_or_ne i j with rfl | hij <;> simp [*]

/-- The value of the reverse characteristic polynomial: `f(c) = det(1 - c M)`. -/
theorem p2C_mx_eval_charpolyRev {S : Type*} [CommRing S] (M : Matrix n n S) (c : S) :
    M.charpolyRev.eval c = (1 - c • M).det := by
  rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
    exact mul_comm _ _
  · simp [hij]
    exact mul_comm _ _

/-- **Jacobi's formula along the pencil `1 - ξ M`.** Let `M` be a square matrix over a
commutative ring, `f(ξ) = det(1 - ξ M)` its reverse characteristic polynomial and `W` an inverse
of `1 - c M`. Then `f'(c) = -f(c) Tr(M W)`. -/
theorem p2C_mx_jacobi {S : Type*} [CommRing S] (M W : Matrix n n S) (c : S)
    (h : (1 - c • M) * W = 1) :
    (derivative M.charpolyRev).eval c = -(M.charpolyRev.eval c * (M * W).trace) := by
  have e1 : (1 - (X : S[X]) • M.map C).map (compRingHom (X + C c)) =
      (1 - c • M).map C - (X : S[X]) • M.map C := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
      ring
    · simp [hij]
      ring
  have e2 : (1 - c • M).map C - (X : S[X]) • M.map C =
      (1 - c • M).map (C : S →+* S[X]) * (1 - (X : S[X]) • (W * M).map C) := by
    have h3 : (1 - c • M) * (W * M) = M := by rw [← mul_assoc, h, one_mul]
    rw [mul_sub, mul_one, Matrix.mul_smul, ← Matrix.map_mul, h3]
  have key : M.charpolyRev.comp (X + C c) = C ((1 - c • M).det) * (W * M).charpolyRev := by
    conv_lhs => rw [Matrix.charpolyRev, ← Polynomial.coe_compRingHom_apply, RingHom.map_det]
    change ((1 - (X : S[X]) • M.map C).map (compRingHom (X + C c))).det = _
    rw [e1, e2, Matrix.det_mul, Matrix.charpolyRev]
    congr 1
    change ((C : S →+* S[X]).mapMatrix (1 - c • M)).det = _
    rw [← RingHom.map_det]
  have hd : (derivative M.charpolyRev).eval c = (M.charpolyRev.comp (X + C c)).coeff 1 := by
    rw [← Polynomial.taylor_apply, Polynomial.taylor_coeff_one]
  rw [hd, key, Polynomial.coeff_C_mul, Matrix.coeff_charpolyRev_eq_neg_trace,
    p2C_mx_eval_charpolyRev, Matrix.trace_mul_comm W M]
  ring

/-- The matrix `Σ_k ξ^k M^k` over the power series ring: its `(i, j)` entry is the series with
coefficients `(M^k)_{ij}`. -/
def p2C_mx_geom {R : Type*} [CommRing R] (M : Matrix n n R) : Matrix n n R⟦X⟧ :=
  Matrix.of fun i j ↦ PowerSeries.mk fun k ↦ (M ^ k) i j

/-- The geometric series: `(1 - ξ M) · Σ_k ξ^k M^k = 1` over the power series ring. -/
theorem p2C_mx_geom_mul {R : Type*} [CommRing R] (M : Matrix n n R) :
    (1 - (PowerSeries.X : R⟦X⟧) • M.map PowerSeries.C) * p2C_mx_geom M = 1 := by
  ext i j m
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_apply, map_sub, smul_eq_mul]
  rcases m with _ | m
  · simp [p2C_mx_geom, Matrix.one_apply]
  · rw [PowerSeries.coeff_succ_X_mul, map_sum]
    simp only [p2C_mx_geom, Matrix.map_apply, Matrix.of_apply, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk]
    rw [← Matrix.mul_apply, ← pow_succ', sub_self, Matrix.one_apply]
    split_ifs <;> simp

/-- **The logarithmic derivative of `det(1 - ξ M)` is a trace.** For a square matrix `M` over a
commutative ring, as formal power series in `ξ`:
`∂_ξ det(1 - ξ M) = -det(1 - ξ M) · Σ_{k ≥ 0} Tr(M^{k+1}) ξ^k`. -/
theorem p2C_mx_trace_log {R : Type*} [CommRing R] (M : Matrix n n R) :
    d⁄dX ((M.charpolyRev : R[X]) : R⟦X⟧) =
      -(((M.charpolyRev : R[X]) : R⟦X⟧) * PowerSeries.mk fun k ↦ (M ^ (k + 1)).trace) := by
  have h := p2C_mx_jacobi (M.map (PowerSeries.C : R →+* R⟦X⟧)) (p2C_mx_geom M) PowerSeries.X
    (p2C_mx_geom_mul M)
  have htr : (M.map (PowerSeries.C : R →+* R⟦X⟧) * p2C_mx_geom M).trace =
      PowerSeries.mk fun k ↦ (M ^ (k + 1)).trace := by
    ext k
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, p2C_mx_geom,
      Matrix.map_apply, Matrix.of_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ', Matrix.mul_apply]
  rw [p2C_mx_charpolyRev_map, htr, Polynomial.derivative_map, Polynomial.eval_map,
    Polynomial.eval_map, Polynomial.eval₂_C_X_eq_coe, Polynomial.eval₂_C_X_eq_coe] at h
  rw [PowerSeries.derivative_coe, h]

/-- The geometric series of a scalar: `(1 - a ξ) Σ_k a^{k+1} ξ^k = a`. -/
theorem p2C_mx_geom_scalar {R : Type*} [CommRing R] (a : R) :
    (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun k ↦ a ^ (k + 1)) =
      PowerSeries.C a := by
  ext m
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  rcases m with _ | m
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_C]
    simp [pow_succ']

/-- **The logarithmic derivative of a product of linear factors.** For a multiset `s` of elements
of a commutative ring, as formal power series:
`∂_ξ ∏_{a ∈ s} (1 - a ξ) = -∏_{a ∈ s} (1 - a ξ) · Σ_{k ≥ 0} (Σ_{a ∈ s} a^{k+1}) ξ^k`. -/
theorem p2C_mx_prod_linear {R : Type*} [CommRing R] (s : Multiset R) :
    d⁄dX ((((s.map fun a ↦ (1 - C a * X : R[X])).prod : R[X]) : R⟦X⟧)) =
      -((((s.map fun a ↦ (1 - C a * X : R[X])).prod : R[X]) : R⟦X⟧) *
        PowerSeries.mk fun k ↦ (s.map fun a ↦ a ^ (k + 1)).sum) := by
  induction s using Multiset.induction_on with
  | empty =>
    have h0 : (PowerSeries.mk fun _ : ℕ ↦ (0 : R)) = 0 := by
      ext k
      simp
    simp [h0]
  | cons a s ih =>
    have hsum : (PowerSeries.mk fun k ↦ ((a ::ₘ s).map fun a ↦ a ^ (k + 1)).sum) =
        PowerSeries.mk (fun k ↦ a ^ (k + 1)) +
          PowerSeries.mk fun k ↦ (s.map fun a ↦ a ^ (k + 1)).sum := by
      ext k
      simp
    have hlin : ((1 - C a * X : R[X]) : R⟦X⟧) = 1 - PowerSeries.C a * PowerSeries.X := by
      simp
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, hsum, Derivation.leibniz,
      ih, hlin]
    have hd : d⁄dX (1 - PowerSeries.C a * PowerSeries.X : R⟦X⟧) = -PowerSeries.C a := by
      simp
    rw [hd]
    have hg := p2C_mx_geom_scalar a
    simp only [smul_eq_mul]
    linear_combination
      ((((s.map fun a ↦ (1 - C a * X : R[X])).prod : R[X]) : R⟦X⟧)) * hg

/-- A power series over a field of characteristic zero is determined by its constant term and
its logarithmic derivative: if `N₁' = -N₁ S` and `N₂' = -N₂ S` with the same constant term, then
`N₁ = N₂`. -/
theorem p2C_mx_logder_unique {F : Type*} [Field F] [CharZero F] (N₁ N₂ S : F⟦X⟧)
    (h0 : PowerSeries.constantCoeff N₁ = PowerSeries.constantCoeff N₂)
    (h₁ : d⁄dX N₁ = -(N₁ * S)) (h₂ : d⁄dX N₂ = -(N₂ * S)) : N₁ = N₂ := by
  ext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simpa using h0
    · have e1 := congrArg (PowerSeries.coeff m) h₁
      have e2 := congrArg (PowerSeries.coeff m) h₂
      rw [PowerSeries.coeff_derivative, map_neg, PowerSeries.coeff_mul] at e1 e2
      have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          PowerSeries.coeff p.1 N₁ * PowerSeries.coeff p.2 S =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
            PowerSeries.coeff p.1 N₂ * PowerSeries.coeff p.2 S := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        rw [ih p.1 (by omega)]
      have hm : ((m : F) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      rw [hsum, ← e2] at e1
      exact mul_right_cancel₀ hm e1

end

end Ising3D
