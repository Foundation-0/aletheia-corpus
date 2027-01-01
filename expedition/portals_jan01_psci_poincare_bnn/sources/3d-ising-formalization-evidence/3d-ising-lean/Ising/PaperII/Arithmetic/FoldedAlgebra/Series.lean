import Ising.PaperII.Arithmetic.FoldedAlgebra.Fold
import Ising.PaperII.Moments.Tori.Torus

/-!
# Stage P2C: the series `𝓕_V`, `𝓑_V`, `𝒯_V` of a torus (Theorem `thm:fold`, second half)

Paper II, `sections/04-coefficient-reconstruction.tex`, lines 193-300 and 336-364, and
`sections/06-magnetic-field.tex`, lines 44-55.

* `p2C_norm_series`, `p2C_foldElt_series_isUnit`: over the power series ring `E⟦ξ⟧` the norm of
  `1 - ξ α` is the polynomial `Nm(1 - ξ α)` and `1 - ξ α` is invertible.
* `p2C_trace_log` (audit S4.28, eq:trace-log): `-log Nm(1 - ξ α) = Σ_{n ≥ 1} ξⁿ Tr(αⁿ)/n`, with
  the differentiated form `Tr(α/(1 - ξ α)) = Σ_{n ≥ 1} ξ^{n-1} Tr(αⁿ)`.
* `p2C_foldseries` (audit S4.22, eq:foldseries): `𝓕_V = Σ B_{V,n} ξⁿ/n`,
  `𝓑_V = Σ B_{V,n} ξⁿ = ξ ∂_ξ 𝓕_V`.
* `p2C_FV_primitive` (audit S4.29): `𝓕_V` is the primitive of `𝓑_V(s)/s` without constant term,
  and `-2V 𝓕_V(ξ, y) = 2 log Q_V(t, y) - 2V log(1 + t)` after `ξ = (1 - y) t/(1 + t)²`.
* `p2C_fold_log` (audit S4.23, eq:fold-log): `V⁻¹ log Q_V(t, y) = log(1 + t) - 𝓕_V(ξ, y)`, for
  every torus.
* `p2C_finite_powers` (audit S4.35, eq:finite-powers): `Tr(Zᵐ) = Tr(Z⁻ᵐ) = -H_m[Q_V](y)`;
  `p2C_H_eq_qL`: `H_m[Q_V] = -V q_{L,m}` with the library's `exAH_qL`.
* `p2C_trace_to_torus` (eq:trace-to-torus): for every torus and every `n`,
  `(1 - y)ⁿ B_{V,n} = ½ binom(2n, n) - V⁻¹ Σ_{m=1}^n binom(2n, n+m) H_m[Q_V](y)`.
* `p2C_response_trace` (audit S6.04, eq:response-trace): `𝒯_V = 1 + 2 𝓑_V`, and its term of
  order `n` is determined by `H_1[Q_V], …, H_n[Q_V]`.
-/

open Polynomial
open scoped TensorProduct PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The formal logarithm of a series with constant term one -/

/-- The logarithmic derivative: `(log f)' f = f'` for a power series `f` with constant term one
over a `ℚ`-algebra. -/
theorem p2C_logOf_deriv {A : Type*} [CommRing A] [Algebra ℚ A] {f : A⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 1) :
    d⁄dX (PowerSeries.logOf f) * f = d⁄dX f := by
  have h0 : PowerSeries.constantCoeff (f - 1) = 0 := by rw [map_sub, hf, map_one, sub_self]
  have h := quickLc_derivative_log_subst_mul h0
  rwa [add_sub_cancel, map_sub, PowerSeries.derivative_one, sub_zero] at h

/-- Uniqueness of the formal logarithm: a series `G` without constant term with `G' f = f'` is
`log f` (for `f` with constant term one over a `ℚ`-algebra). -/
theorem p2C_logOf_unique {A : Type*} [CommRing A] [Algebra ℚ A] {f G : A⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 1) (hG : PowerSeries.constantCoeff G = 0)
    (h : d⁄dX G * f = d⁄dX f) : G = PowerSeries.logOf f := by
  have hud : HasUniqueDiv A := .of_module_rat A
  have hu : IsUnit f := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hf]; exact isUnit_one)
  refine PowerSeries.derivative.ext (hu.mul_left_injective ?_) ?_
  · exact h.trans (p2C_logOf_deriv hf).symm
  · rw [hG, PowerSeries.constantCoeff_logOf hf]

/-- `log(f g) = log f + log g` for power series with constant term one. -/
theorem p2C_logOf_mul {A : Type*} [CommRing A] [Algebra ℚ A] {f g : A⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) :
    PowerSeries.logOf (f * g) = PowerSeries.logOf f + PowerSeries.logOf g := by
  refine (p2C_logOf_unique (by rw [map_mul, hf, hg, mul_one])
    (by rw [map_add, PowerSeries.constantCoeff_logOf hf, PowerSeries.constantCoeff_logOf hg,
      add_zero]) ?_).symm
  have h1 := p2C_logOf_deriv hf
  have h2 := p2C_logOf_deriv hg
  rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination g * h1 + f * h2

/-- `log(f^k) = k log f` for a power series with constant term one. -/
theorem p2C_logOf_pow {A : Type*} [CommRing A] [Algebra ℚ A] {f : A⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 1) (k : ℕ) :
    PowerSeries.logOf (f ^ k) = (k : A) • PowerSeries.logOf f := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_smul]
    refine (p2C_logOf_unique (map_one _) (map_zero _) ?_).symm
    rw [map_zero, zero_mul, PowerSeries.derivative_one]
  | succ k ih =>
    rw [pow_succ, p2C_logOf_mul (by rw [map_pow, hf, one_pow]) hf, ih, Nat.cast_succ, add_smul,
      one_smul]

/-- `(log f)(g) = log(f(g))` for `f` with constant term one and `g` without constant term. -/
theorem p2C_logOf_subst {A : Type*} [CommRing A] [Algebra ℚ A] {f g : A⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 0) :
    ((PowerSeries.logOf f).subst g : A⟦X⟧) = PowerSeries.logOf (f.subst g : A⟦X⟧) := by
  have hb : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  have ha : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_sub, hf, map_one, sub_self])
  have h1 : ((1 : A⟦X⟧).subst g : A⟦X⟧) = 1 := by
    rw [← PowerSeries.coe_substAlgHom hb, map_one]
  rw [PowerSeries.logOf_eq, PowerSeries.logOf_eq, PowerSeries.subst_comp_subst_apply ha hb,
    PowerSeries.subst_sub hb, h1]

/-- A polynomial evaluated at the variable of the power series ring is its image there. -/
theorem p2C_aeval_X_series {R : Type*} [CommRing R] (p : R[X]) :
    aeval (PowerSeries.X : R⟦X⟧) p = (p : R⟦X⟧) :=
  Polynomial.eval₂_C_X_eq_coe

/-- A symmetric splitting of a sum over `0, …, 2n` around its middle term. -/
theorem p2C_sum_symm {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range (2 * n + 1), f k =
      f n + ∑ m ∈ Finset.Icc 1 n, (f (n + m) + f (n - m)) := by
  have h1 : ∑ m ∈ Finset.Icc 1 n, (f (n + m) + f (n - m)) =
      ∑ k ∈ Finset.range n, (f (n + (k + 1)) + f (n - 1 - k)) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by simp) fun k _ ↦ ?_
    rw [add_comm 1 k, Nat.sub_sub, add_comm 1 k]
  have h2 : 2 * n + 1 = n + (n + 1) := by ring
  rw [h1, Finset.sum_add_distrib, Finset.sum_range_reflect, h2, Finset.sum_range_add,
    Finset.sum_range_succ', add_zero]
  abel

/-- In a commutative ring with `u v = 1`:
`(2 + u + v)ⁿ = binom(2n, n) + Σ_{m=1}^n binom(2n, n+m) (uᵐ + vᵐ)`. -/
theorem p2C_binomial_fold {R : Type*} [CommRing R] (u v : R) (huv : u * v = 1) (n : ℕ) :
    (2 + u + v) ^ n = (Nat.centralBinom n : R) +
      ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : R) * (u ^ m + v ^ m) := by
  have h1 : 2 + u + v = v * (u + 1) ^ 2 := by linear_combination (-u - 2) * huv
  have hvu : v * u = 1 := by rw [mul_comm]; exact huv
  rw [h1, mul_pow, ← pow_mul, add_pow, Finset.mul_sum, p2C_sum_symm]
  congr 1
  · rw [one_pow, mul_one, ← mul_assoc, ← mul_pow, hvu, one_pow, one_mul,
      Nat.centralBinom_eq_two_mul_choose]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := (Finset.mem_Icc.1 hm).2
    have hc : (2 * n).choose (n - m) = (2 * n).choose (n + m) :=
      Nat.choose_symm_of_eq_add (by omega)
    have e1 : v ^ n * u ^ (n + m) = u ^ m := by
      rw [pow_add, ← mul_assoc, ← mul_pow, hvu, one_pow, one_mul]
    have e2 : v ^ n * u ^ (n - m) = v ^ m := by
      have h3 : v ^ n = v ^ (n - m) * v ^ m := by rw [← pow_add]; congr 1; omega
      rw [h3, mul_right_comm, ← mul_pow, hvu, one_pow, one_mul]
    rw [one_pow, one_pow, mul_one, mul_one, hc, ← mul_assoc, ← mul_assoc, e1, e2]
    ring

/-! ### The norm and the resolvent over `E⟦ξ⟧` -/

/-- Over the power series ring `E⟦ξ⟧` the norm of `1 - ξ α` is the polynomial `Nm(1 - ξ α)` of
`E[ξ]` (`p2C_normPoly L`), viewed as a power series: the formal expansion at `ξ = 0` of the norm
over `E(ξ)`. -/
theorem p2C_norm_series (L : ℕ) [NeZero L] :
    Algebra.norm (RatFunc ℚ)⟦X⟧ (p2C_foldElt L (RatFunc ℚ)⟦X⟧ PowerSeries.X) =
      ((p2C_normPoly L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) := by
  rw [p2C_norm_eq_aeval, p2C_aeval_X_series]

/-- The element `1 - ξ α` is invertible in `A_V ⊗_E E⟦ξ⟧` (geometric series in `A_V⟦ξ⟧`). -/
theorem p2C_foldElt_series_isUnit (L : ℕ) [NeZero L] :
    IsUnit (p2C_foldElt L (RatFunc ℚ)⟦X⟧ PowerSeries.X) := by
  have hN : IsUnit (LinearMap.det (Algebra.lmul (RatFunc ℚ)⟦X⟧
      ((RatFunc ℚ)⟦X⟧ ⊗[RatFunc ℚ] p2C_A L) (p2C_foldElt L (RatFunc ℚ)⟦X⟧ PowerSeries.X))) := by
    rw [← Algebra.norm_apply, p2C_norm_series]
    refine PowerSeries.isUnit_iff_constantCoeff.2 ?_
    rw [Polynomial.constantCoeff_coe, p2C_normPoly_coeff_zero]
    exact isUnit_one
  have hfin : Module.Finite (RatFunc ℚ)⟦X⟧ ((RatFunc ℚ)⟦X⟧ ⊗[RatFunc ℚ] p2C_A L) :=
    Module.Finite.of_basis (p2C_bK L (RatFunc ℚ)⟦X⟧)
  have hfree : Module.Free (RatFunc ℚ)⟦X⟧ ((RatFunc ℚ)⟦X⟧ ⊗[RatFunc ℚ] p2C_A L) :=
    Module.Free.of_basis (p2C_bK L (RatFunc ℚ)⟦X⟧)
  obtain ⟨g, hg⟩ := ((LinearMap.isUnit_iff_isUnit_det _).2 hN).exists_right_inv
  refine IsUnit.of_mul_eq_one (g 1) ?_
  have h := congrArg (fun φ : Module.End (RatFunc ℚ)⟦X⟧
    ((RatFunc ℚ)⟦X⟧ ⊗[RatFunc ℚ] p2C_A L) ↦ φ 1) hg
  exact h

/-- The trace over `E` of `a ∈ A_V` is the trace of the matrix of the multiplication by `a`. -/
theorem p2C_trace_eq_mat (L : ℕ) [NeZero L] (a : p2C_A L) :
    Algebra.trace (RatFunc ℚ) (p2C_A L) a = (p2C_mat L a).trace :=
  Algebra.trace_eq_matrix_trace (p2C_pb L).basis a

/-- The logarithmic derivative of the norm polynomial:
`∂_ξ Nm(1 - ξ α) = -Nm(1 - ξ α) Σ_{n ≥ 0} ξⁿ Tr(α^{n+1})`. -/
theorem p2C_normPoly_deriv (L : ℕ) [NeZero L] :
    d⁄dX ((p2C_normPoly L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) =
      -(((p2C_normPoly L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) * PowerSeries.mk fun n ↦
        Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_alpha L ^ (n + 1))) := by
  have h := p2C_mx_trace_log (p2C_mat L (p2C_alpha L))
  rw [← p2C_normPoly_eq] at h
  rw [h]
  congr 3
  funext n
  rw [p2C_trace_eq_mat, map_pow]

/-- The norm polynomial, as a power series, has constant term one. -/
theorem p2C_normPoly_constantCoeff (L : ℕ) [NeZero L] :
    PowerSeries.constantCoeff ((p2C_normPoly L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) = 1 := by
  rw [Polynomial.constantCoeff_coe, p2C_normPoly_coeff_zero]

/-! ### Audit S4.28: the logarithm of the norm is a trace (eq:trace-log) -/

/-- **Audit S4.28, (eq:trace-log) and the display before it.** As formal power series in `ξ` over
`E`: `-log Nm(1 - ξ α) = Σ_{n ≥ 1} ξⁿ Tr(αⁿ)/n`;
`-∂_ξ log Nm(1 - ξ α) = Σ_{n ≥ 1} ξ^{n-1} Tr(αⁿ)`; and the right side is the trace
`Tr(α/(1 - ξ α))` over `E⟦ξ⟧`, the inverse of `1 - ξ α` being the geometric series in `A_V⟦ξ⟧`.
The expressions through the zeros `α_j` are `p2C_trace_log_roots` (file `P2CRoots.lean`). -/
theorem p2C_trace_log (L : ℕ) [NeZero L] :
    -PowerSeries.logOf ((p2C_normPoly L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) =
        PowerSeries.mk (fun n ↦ if n = 0 then 0 else
          (n : RatFunc ℚ)⁻¹ * Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_alpha L ^ n)) ∧
      -d⁄dX (PowerSeries.logOf ((p2C_normPoly L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧)) =
        PowerSeries.mk (fun n ↦ Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_alpha L ^ (n + 1))) ∧
      Algebra.trace (RatFunc ℚ)⟦X⟧ ((RatFunc ℚ)⟦X⟧ ⊗[RatFunc ℚ] p2C_A L)
          (((1 : (RatFunc ℚ)⟦X⟧) ⊗ₜ[RatFunc ℚ] p2C_alpha L) *
            Ring.inverse (p2C_foldElt L (RatFunc ℚ)⟦X⟧ PowerSeries.X)) =
        PowerSeries.mk (fun n ↦ Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_alpha L ^ (n + 1))) := by
  set N : (RatFunc ℚ)⟦X⟧ := ((p2C_normPoly L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) with hN
  set Smk : (RatFunc ℚ)⟦X⟧ := PowerSeries.mk fun n ↦
    Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_alpha L ^ (n + 1)) with hS
  have hN1 : PowerSeries.constantCoeff N = 1 := p2C_normPoly_constantCoeff L
  have hN0 : N ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hN1
    exact zero_ne_one hN1
  have hdN : d⁄dX N = -(N * Smk) := p2C_normPoly_deriv L
  -- the logarithmic derivative
  have h2 : -d⁄dX (PowerSeries.logOf N) = Smk := by
    have h := p2C_logOf_deriv hN1
    rw [hdN] at h
    refine mul_right_cancel₀ hN0 ?_
    linear_combination -h
  -- the resolvent
  have h3 : Algebra.trace (RatFunc ℚ)⟦X⟧ ((RatFunc ℚ)⟦X⟧ ⊗[RatFunc ℚ] p2C_A L)
      (((1 : (RatFunc ℚ)⟦X⟧) ⊗ₜ[RatFunc ℚ] p2C_alpha L) *
        Ring.inverse (p2C_foldElt L (RatFunc ℚ)⟦X⟧ PowerSeries.X)) = Smk := by
    set w := Ring.inverse (p2C_foldElt L (RatFunc ℚ)⟦X⟧ PowerSeries.X) with hw
    have hmul : p2C_foldElt L (RatFunc ℚ)⟦X⟧ PowerSeries.X * w = 1 :=
      Ring.mul_inverse_cancel _ (p2C_foldElt_series_isUnit L)
    have h := (p2C_resolvent_trace L (RatFunc ℚ)⟦X⟧ PowerSeries.X w hmul).1
    have e : ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) ⊗ₜ[RatFunc ℚ] p2C_alpha L) * w =
        (PowerSeries.X : (RatFunc ℚ)⟦X⟧) •
          (((1 : (RatFunc ℚ)⟦X⟧) ⊗ₜ[RatFunc ℚ] p2C_alpha L) * w) := by
      rw [← smul_mul_assoc, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul, smul_eq_mul, p2C_aeval_X_series, p2C_aeval_X_series,
      ← PowerSeries.derivative_coe, ← hN, hdN] at h
    refine mul_left_cancel₀ (PowerSeries.X_ne_zero (R := RatFunc ℚ)) ?_
    refine mul_right_cancel₀ hN0 ?_
    linear_combination h
  refine ⟨?_, h2, h3⟩
  have hud : HasUniqueDiv (RatFunc ℚ) := .of_module_rat (RatFunc ℚ)
  refine PowerSeries.derivative.ext ?_ ?_
  · rw [map_neg, h2]
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      ite_eq_right (Nat.succ_ne_zero n)]
    have hn : ((n + 1 : ℕ) : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    rw [mul_right_comm, Nat.cast_succ, inv_mul_cancel₀ (by exact_mod_cast hn), one_mul]
  · rw [map_neg, PowerSeries.constantCoeff_logOf hN1, neg_zero,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, ite_eq_left rfl]

/-! ### Audit S4.22: the expansions of `𝓕_V` and `𝓑_V` (eq:foldseries) -/

/-- **Audit S4.22, Theorem `thm:fold`, (eq:Fnorm), (eq:Bresolvent), (eq:foldseries).** The formal
expansions at `ξ = 0` of `𝓕_V = -(2V)⁻¹ log Nm(1 - ξ α)` and of
`𝓑_V = (2V)⁻¹ Tr(ξ α/(1 - ξ α))` are `𝓕_V = Σ_{n ≥ 1} B_{V,n} ξⁿ/n` and
`𝓑_V = Σ_{n ≥ 1} B_{V,n} ξⁿ = ξ ∂_ξ 𝓕_V`, with `B_{V,n} = (2V)⁻¹ Tr_{A_V/E}(αⁿ)`. -/
theorem p2C_foldseries (L : ℕ) [NeZero L] :
    p2C_FV L = PowerSeries.mk (fun n ↦ if n = 0 then 0 else (n : RatFunc ℚ)⁻¹ * p2C_BV L n) ∧
      p2C_BVser L = PowerSeries.mk (fun n ↦ if n = 0 then 0 else p2C_BV L n) ∧
      p2C_BVser L = PowerSeries.X * d⁄dX (p2C_FV L) := by
  have h1 : p2C_FV L =
      PowerSeries.mk (fun n ↦ if n = 0 then 0 else (n : RatFunc ℚ)⁻¹ * p2C_BV L n) := by
    rw [p2C_FV, p2C_norm_series, ← smul_neg, (p2C_trace_log L).1]
    ext n
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    split_ifs with h
    · rw [smul_zero]
    · rw [p2C_BV, smul_eq_mul]
      ring
  have h2 : p2C_BVser L = PowerSeries.mk (fun n ↦ if n = 0 then 0 else p2C_BV L n) := by
    have e : ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) ⊗ₜ[RatFunc ℚ] p2C_alpha L) *
        Ring.inverse (p2C_foldElt L (RatFunc ℚ)⟦X⟧ PowerSeries.X) =
        (PowerSeries.X : (RatFunc ℚ)⟦X⟧) •
          (((1 : (RatFunc ℚ)⟦X⟧) ⊗ₜ[RatFunc ℚ] p2C_alpha L) *
            Ring.inverse (p2C_foldElt L (RatFunc ℚ)⟦X⟧ PowerSeries.X)) := by
      rw [← smul_mul_assoc, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [p2C_BVser, e, map_smul, (p2C_trace_log L).2.2, smul_eq_mul]
    ext n
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk]
    cases n with
    | zero => rw [PowerSeries.coeff_zero_X_mul, smul_zero, ite_eq_left rfl]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero n),
        p2C_BV, smul_eq_mul]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  ext n
  cases n with
  | zero => rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk, ite_eq_left rfl]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (Nat.succ_ne_zero n)]
    have hn : ((n + 1 : ℕ) : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    rw [mul_right_comm, Nat.cast_succ, inv_mul_cancel₀ (by exact_mod_cast hn), one_mul]

/-- The series `ξ = (1 - y) t/(1 + t)²` of `E⟦t⟧` has no constant term. -/
theorem p2C_xiE_constantCoeff : PowerSeries.constantCoeff p2C_xiE = 0 := by
  rw [p2C_xiE, p2C_sSer, map_mul, map_mul, PowerSeries.constantCoeff_X, zero_mul, mul_zero]

/-- The relation `ξ (1 + t)² = (1 - y) t` in `E⟦t⟧`. -/
theorem p2C_xiE_rel :
    p2C_xiE * (1 + PowerSeries.X) ^ 2 =
      algebraMap (RatFunc ℚ) (RatFunc ℚ)⟦X⟧ (1 - RatFunc.X) * PowerSeries.X := by
  have h : ((1 + PowerSeries.X) ^ 2 : (RatFunc ℚ)⟦X⟧) *
      PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ 2) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by simp)
  rw [p2C_xiE, p2C_sSer, ← PowerSeries.C_eq_algebraMap]
  linear_combination (PowerSeries.C (1 - RatFunc.X : RatFunc ℚ) * PowerSeries.X) * h

/-- The norm formula in logarithmic form: after `ξ = (1 - y) t/(1 + t)²`,
`log Nm(1 - ξ α) = 2 log Q_V(t, y) - 2V log(1 + t)` in `E⟦t⟧`. -/
theorem p2C_log_normPoly_subst (L : ℕ) [NeZero L] :
    ((PowerSeries.logOf ((p2C_normPoly L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧)).subst p2C_xiE :
        (RatFunc ℚ)⟦X⟧) =
      (2 : RatFunc ℚ) • PowerSeries.logOf ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) -
        (2 * (L : RatFunc ℚ) ^ 3) • PowerSeries.log (RatFunc ℚ) := by
  have hs : PowerSeries.HasSubst p2C_xiE :=
    PowerSeries.HasSubst.of_constantCoeff_zero' p2C_xiE_constantCoeff
  have hfp := p2C_fold_poly L (RatFunc ℚ)⟦X⟧ p2C_xiE PowerSeries.X p2C_xiE_rel
  rw [← PowerSeries.subst_coe hs, p2C_aeval_X_series] at hfp
  set Ns : (RatFunc ℚ)⟦X⟧ :=
    (((p2C_normPoly L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧).subst p2C_xiE : (RatFunc ℚ)⟦X⟧)
    with hNs
  have hQ1 : PowerSeries.constantCoeff ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) = 1 := by
    rw [Polynomial.constantCoeff_coe, p2C_QE_coeff_zero]
  have hX1 : PowerSeries.constantCoeff (1 + PowerSeries.X : (RatFunc ℚ)⟦X⟧) = 1 := by
    rw [map_add, map_one, PowerSeries.constantCoeff_X, add_zero]
  have hNs1 : PowerSeries.constantCoeff Ns = 1 := by
    have h := congrArg PowerSeries.constantCoeff hfp
    rwa [map_mul, map_pow, map_pow, hQ1, hX1, one_pow, one_pow, mul_one] at h
  have hlog := congrArg PowerSeries.logOf hfp
  rw [p2C_logOf_mul hNs1 (by rw [map_pow, hX1, one_pow]), p2C_logOf_pow hX1,
    p2C_logOf_pow hQ1, PowerSeries.logOf_one_add_X] at hlog
  rw [p2C_logOf_subst (p2C_normPoly_constantCoeff L) p2C_xiE_constantCoeff, ← hNs]
  have hc : ((2 * L ^ 3 : ℕ) : RatFunc ℚ) = 2 * (L : RatFunc ℚ) ^ 3 := by push_cast; ring
  have h2 : ((2 : ℕ) : RatFunc ℚ) = 2 := by norm_num
  rw [hc, h2] at hlog
  rw [← hlog, add_sub_cancel_right]

/-- The series `𝓕_V` after the substitution `ξ = (1 - y) t/(1 + t)²`. -/
theorem p2C_FV_subst (L : ℕ) [NeZero L] :
    ((p2C_FV L).subst p2C_xiE : (RatFunc ℚ)⟦X⟧) =
      (-(2 * (L : RatFunc ℚ) ^ 3)⁻¹) •
        ((2 : RatFunc ℚ) • PowerSeries.logOf ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) -
          (2 * (L : RatFunc ℚ) ^ 3) • PowerSeries.log (RatFunc ℚ)) := by
  have hs : PowerSeries.HasSubst p2C_xiE :=
    PowerSeries.HasSubst.of_constantCoeff_zero' p2C_xiE_constantCoeff
  rw [p2C_FV, p2C_norm_series, ← neg_smul, PowerSeries.subst_smul hs, p2C_log_normPoly_subst]

/-- `L ≠ 0` in `E`. -/
theorem p2C_L_ne_zero (L : ℕ) [NeZero L] : (L : RatFunc ℚ) ≠ 0 :=
  Nat.cast_ne_zero.2 (NeZero.ne L)

/-- `V = L³ ≠ 0` in `E`. -/
theorem p2C_V_ne_zero (L : ℕ) [NeZero L] : (L : RatFunc ℚ) ^ 3 ≠ 0 :=
  pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))

/-! ### Audit S4.29: the primitive, and the substitution in the norm formula -/

/-- **Audit S4.29.** `𝓕_V(ξ, y) = ∫_0^ξ 𝓑_V(s, y)/s ds` with `𝓕_V(0, y) = 0`: both series have
zero constant term (the integrand is regular at the origin) and
`[ξⁿ] 𝓕_V = [ξⁿ] 𝓑_V / n`. After the substitution `ξ = (1 - y) t/(1 + t)²` in the norm formula,
`-2V 𝓕_V(ξ, y) = 2 log Q_V(t, y) - 2V log(1 + t)` in `E⟦t⟧`. -/
theorem p2C_FV_primitive (L : ℕ) [NeZero L] :
    PowerSeries.constantCoeff (p2C_FV L) = 0 ∧
      PowerSeries.constantCoeff (p2C_BVser L) = 0 ∧
      (∀ n : ℕ, PowerSeries.coeff n (p2C_FV L) =
        (n : RatFunc ℚ)⁻¹ * PowerSeries.coeff n (p2C_BVser L)) ∧
      -((2 * (L : RatFunc ℚ) ^ 3) • ((p2C_FV L).subst p2C_xiE : (RatFunc ℚ)⟦X⟧)) =
        (2 : RatFunc ℚ) • PowerSeries.logOf ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) -
          (2 * (L : RatFunc ℚ) ^ 3) • PowerSeries.log (RatFunc ℚ) := by
  obtain ⟨h1, h2, -⟩ := p2C_foldseries L
  have hV := p2C_V_ne_zero L
  refine ⟨?_, ?_, fun n ↦ ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h1, PowerSeries.coeff_mk, ite_eq_left rfl]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h2, PowerSeries.coeff_mk, ite_eq_left rfl]
  · rw [h1, h2, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    split_ifs with h
    · rw [mul_zero]
    · rfl
  · rw [p2C_FV_subst, smul_smul, ← neg_smul, mul_neg, neg_neg,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero hV), one_smul]

/-! ### Audit S4.23: the logarithm of `Q_V` (eq:fold-log) -/

/-- **Audit S4.23, Theorem `thm:fold`, (eq:fold-log).** For every torus, after the substitution
`ξ = (1 - y) t/(1 + t)²`, as formal power series in `t` over `E`:
`V⁻¹ log Q_V(t, y) = log(1 + t) - 𝓕_V(ξ, y)`. -/
theorem p2C_fold_log (L : ℕ) [NeZero L] :
    ((L : RatFunc ℚ) ^ 3)⁻¹ •
        PowerSeries.logOf ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) =
      PowerSeries.log (RatFunc ℚ) - ((p2C_FV L).subst p2C_xiE : (RatFunc ℚ)⟦X⟧) := by
  have hV := p2C_V_ne_zero L
  have c1 : -(2 * (L : RatFunc ℚ) ^ 3)⁻¹ * 2 = -((L : RatFunc ℚ) ^ 3)⁻¹ := by
    rw [mul_inv, neg_mul, mul_right_comm, inv_mul_cancel₀ two_ne_zero, one_mul]
  have c2 : -(2 * (L : RatFunc ℚ) ^ 3)⁻¹ * (2 * (L : RatFunc ℚ) ^ 3) = -1 := by
    rw [neg_mul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hV)]
  rw [p2C_FV_subst, smul_sub, smul_smul, smul_smul, c1, c2, neg_smul, neg_smul, one_smul]
  abel

/-- A matrix over `E` whose reverse characteristic polynomial is `Q_V` has the power sums
`Tr(Mᵐ) = -H_m[Q_V]`, `m ≥ 1`. -/
theorem p2C_trace_pow_of_charpolyRev (L : ℕ) [NeZero L] {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (RatFunc ℚ)) (hM : M.charpolyRev = p2C_QE L) (m : ℕ) (hm : 1 ≤ m) :
    (M ^ m).trace = -p2C_H L m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h := p2C_mx_trace_log M
  rw [hM] at h
  have hc : PowerSeries.constantCoeff ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, p2C_QE_coeff_zero]
    exact one_ne_zero
  have hinv := PowerSeries.mul_inv_cancel _ hc
  have e : PowerSeries.X * d⁄dX ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) *
      ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧)⁻¹ =
      -(PowerSeries.X * PowerSeries.mk fun k ↦ (M ^ (k + 1)).trace) := by
    rw [h]
    linear_combination (-(PowerSeries.X * PowerSeries.mk fun k ↦ (M ^ (k + 1)).trace)) * hinv
  rw [p2C_H, e, map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, neg_neg]

/-- The reverse characteristic polynomial of the matrix of the multiplication by `Z⁻¹` is `Q_V`
(the zeros of `Q_V` are stable under inversion). -/
theorem p2C_mat_Zinv_charpolyRev (L : ℕ) [NeZero L] :
    (p2C_mat L (p2C_Zinv L)).charpolyRev = p2C_QE L := by
  have hmul : p2C_mat L (p2C_Z L) * p2C_mat L (p2C_Zinv L) = 1 := by
    rw [← map_mul, (p2C_Z_invertible L).2.2.1, map_one]
  have hu : IsUnit (p2C_mat L (p2C_Z L)) := IsUnit.of_mul_eq_one _ hmul
  have hinv : (p2C_mat L (p2C_Z L))⁻¹ = p2C_mat L (p2C_Zinv L) := Matrix.inv_eq_right_inv hmul
  have h := Matrix.charpoly_inv (p2C_mat L (p2C_Z L)) hu
  have hs : ((-1 : (RatFunc ℚ)[X]) ^ L ^ 3) *
      C (Ring.inverse ((-1 : RatFunc ℚ) ^ L ^ 3)) = 1 := by
    rw [Ring.inverse_eq_inv', ← inv_pow, inv_neg_one, map_pow, map_neg, map_one, ← mul_pow,
      neg_one_mul, neg_neg, one_pow]
  have hcard : Fintype.card (Fin (p2C_pb L).dim) = L ^ 3 := by
    rw [Fintype.card_fin, p2C_pb_dim]
  rw [hinv, p2C_mat_Z_charpolyRev, p2C_mat_Z_det, hcard, hs, one_mul] at h
  rw [← Matrix.reverse_charpoly, h, p2C_QE_reverse]

/-! ### Audit S4.35: the traces of the powers of `Z` (eq:finite-powers) -/

/-- The coefficient `H_m[Q_V]` in terms of the library: `H_m[Q_V](y) = -V q_{L,m}(y)`, where
`q_{L,m} = exAH_qL L m ∈ ℚ[y]` is the normalised power sum of the torus (for `2m ≤ L`,
`m ≥ 1`, it is the paper's `G_m`, `exAH_torus_stab`). -/
theorem p2C_H_eq_qL (L : ℕ) [NeZero L] (m : ℕ) :
    p2C_H L m = -((L : RatFunc ℚ) ^ 3 * p2C_iotaQ (exAH_qL L m)) := by
  have hV := p2C_V_ne_zero L
  set Qz : (ℤ[X])⟦X⟧ := ((exAH_Q L : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) with hQz
  have hmapQ : PowerSeries.map p2C_iota Qz = ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) := by
    rw [hQz, ← Polynomial.polynomial_map_coe, p2C_QE]
  have hc : PowerSeries.constantCoeff ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, p2C_QE_coeff_zero]
    exact one_ne_zero
  have hQz1 : PowerSeries.constantCoeff Qz = ((1 : (ℤ[X])ˣ) : ℤ[X]) := by
    rw [hQz, Polynomial.constantCoeff_coe, exAH_Q_coeff_zero, Units.val_one]
  have hinv : PowerSeries.map p2C_iota (PowerSeries.invOfUnit Qz 1) =
      ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧)⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one hc, ← hmapQ, ← map_mul,
      PowerSeries.invOfUnit_mul _ _ hQz1, map_one]
  have hnum : PowerSeries.map p2C_iota (((X * derivative (exAH_Q L) : (ℤ[X])[X]) : (ℤ[X])⟦X⟧)) =
      PowerSeries.X * d⁄dX ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) := by
    rw [← Polynomial.polynomial_map_coe, Polynomial.map_mul, Polynomial.map_X,
      ← Polynomial.derivative_map, Polynomial.coe_mul, Polynomial.coe_X,
      PowerSeries.derivative_coe, p2C_QE]
  have hH : p2C_H L m = p2C_iota (PowerSeries.coeff m
      (((X * derivative (exAH_Q L) : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) * PowerSeries.invOfUnit Qz 1)) := by
    rw [← PowerSeries.coeff_map, map_mul, hnum, hinv, p2C_H]
  rw [hH, exAH_qL, map_neg, ← hQz]
  have hsm : ∀ (c : ℚ) (p : ℚ[X]), p2C_iotaQ (c • p) = (c : RatFunc ℚ) * p2C_iotaQ p := by
    intro c p
    rw [Polynomial.smul_eq_C_mul, map_mul]
    congr 1
    rw [p2C_iotaQ, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, eq_ratCast]
  rw [hsm, p2C_iota, RingHom.comp_apply]
  push_cast
  rw [Polynomial.coe_mapRingHom]
  have hL0 := p2C_L_ne_zero L
  field_simp

/-- **Audit S4.35, (eq:finite-powers).** For every torus and every `m ≥ 1`:
`Tr_{A_V/E}(Zᵐ) = Tr_{A_V/E}(Z⁻ᵐ) = -H_m[Q_V](y)`. The middle term `Σ_j r_j⁻ᵐ` of the paper is
`p2C_finite_powers_roots` (file `P2CRoots.lean`). -/
theorem p2C_finite_powers (L : ℕ) [NeZero L] (m : ℕ) (hm : 1 ≤ m) :
    Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_Z L ^ m) =
        Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_Zinv L ^ m) ∧
      Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_Zinv L ^ m) = -p2C_H L m := by
  have h1 : Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_Z L ^ m) = -p2C_H L m := by
    rw [p2C_trace_eq_mat, map_pow]
    exact p2C_trace_pow_of_charpolyRev L _ (p2C_mat_Z_charpolyRev L) m hm
  have h2 : Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_Zinv L ^ m) = -p2C_H L m := by
    rw [p2C_trace_eq_mat, map_pow]
    exact p2C_trace_pow_of_charpolyRev L _ (p2C_mat_Zinv_charpolyRev L) m hm
  exact ⟨h1.trans h2.symm, h2⟩

/-- **(eq:trace-to-torus).** For every torus and every `n` (the paper has `n ≥ 1`; for `n = 0`
both sides are `½`):
`(1 - y)ⁿ B_{V,n} = (1 - y)ⁿ (2V)⁻¹ Tr(αⁿ) = ½ binom(2n, n) - V⁻¹ Σ_{m=1}^n binom(2n, n+m)
H_m[Q_V](y)`; in terms of the library's normalised power sums `q_{L,m}` the right side is
`½ binom(2n, n) + Σ_{m=1}^n binom(2n, n+m) q_{L,m}(y)`. -/
theorem p2C_trace_to_torus (L : ℕ) [NeZero L] (n : ℕ) :
    (1 - RatFunc.X : RatFunc ℚ) ^ n * p2C_BV L n =
        (Nat.centralBinom n : RatFunc ℚ) / 2 - ((L : RatFunc ℚ) ^ 3)⁻¹ *
          ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : RatFunc ℚ) * p2C_H L m ∧
      (1 - RatFunc.X : RatFunc ℚ) ^ n * p2C_BV L n =
        (Nat.centralBinom n : RatFunc ℚ) / 2 +
          ∑ m ∈ Finset.Icc 1 n,
            (Nat.choose (2 * n) (n + m) : RatFunc ℚ) * p2C_iotaQ (exAH_qL L m) := by
  have hV := p2C_V_ne_zero L
  have h1 : (1 - RatFunc.X : RatFunc ℚ) ^ n * p2C_BV L n =
      (Nat.centralBinom n : RatFunc ℚ) / 2 - ((L : RatFunc ℚ) ^ 3)⁻¹ *
        ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : RatFunc ℚ) * p2C_H L m := by
    have hpow : (1 - RatFunc.X : RatFunc ℚ) ^ n • p2C_alpha L ^ n =
        (2 + p2C_Z L + p2C_Zinv L) ^ n := by
      rw [← _root_.smul_pow, (p2C_alpha_spec L).1]
    have htr1 : Algebra.trace (RatFunc ℚ) (p2C_A L) 1 = (L : RatFunc ℚ) ^ 3 := by
      rw [p2C_trace_eq_mat, map_one, Matrix.trace_one, Fintype.card_fin, p2C_pb_dim]
      push_cast
      rfl
    have htr : (1 - RatFunc.X : RatFunc ℚ) ^ n *
        Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_alpha L ^ n) =
        (Nat.centralBinom n : RatFunc ℚ) * (L : RatFunc ℚ) ^ 3 -
          2 * ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : RatFunc ℚ) * p2C_H L m := by
      rw [← smul_eq_mul, ← map_smul, hpow,
        p2C_binomial_fold _ _ (p2C_Z_invertible L).2.2.1, map_add, map_sum]
      have hcb : ((Nat.centralBinom n : ℕ) : p2C_A L) =
          (Nat.centralBinom n : RatFunc ℚ) • (1 : p2C_A L) := by
        rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
      have hsum : ∑ m ∈ Finset.Icc 1 n, Algebra.trace (RatFunc ℚ) (p2C_A L)
          ((((2 * n).choose (n + m) : ℕ) : p2C_A L) * (p2C_Z L ^ m + p2C_Zinv L ^ m)) =
          -(2 * ∑ m ∈ Finset.Icc 1 n,
            (Nat.choose (2 * n) (n + m) : RatFunc ℚ) * p2C_H L m) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm1 := (Finset.mem_Icc.1 hm).1
        obtain ⟨ha, hb⟩ := p2C_finite_powers L m hm1
        have hcm : (((2 * n).choose (n + m) : ℕ) : p2C_A L) *
            (p2C_Z L ^ m + p2C_Zinv L ^ m) =
            ((2 * n).choose (n + m) : RatFunc ℚ) • (p2C_Z L ^ m + p2C_Zinv L ^ m) := by
          rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
        rw [hcm, map_smul, map_add, ha, hb, smul_eq_mul]
        ring
      rw [hcb, map_smul, htr1, smul_eq_mul, hsum]
      ring
    have hL0 := p2C_L_ne_zero L
    rw [p2C_BV, mul_left_comm, htr]
    field_simp
  refine ⟨h1, ?_⟩
  rw [h1, sub_eq_add_neg, ← mul_neg, ← Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hL0 := p2C_L_ne_zero L
  rw [p2C_H_eq_qL]
  field_simp

/-! ### Audit S6.04: the normalized trace of the resolvent (eq:response-trace) -/

/-- **Audit S6.04, (eq:response-trace).** `𝒯_V(ξ, y) = V⁻¹ Tr((1 - ξ α)⁻¹) = 1 + 2 𝓑_V(ξ, y)`,
and its term of order `n ≥ 1` is determined by `H_1[Q_V], …, H_n[Q_V]`:
`(1 - y)ⁿ [ξⁿ] 𝒯_V = binom(2n, n) - 2 V⁻¹ Σ_{m=1}^n binom(2n, n+m) H_m[Q_V](y)`. -/
theorem p2C_response_trace (L : ℕ) [NeZero L] :
    p2C_TV L = 1 + (2 : RatFunc ℚ) • p2C_BVser L ∧
      ∀ n : ℕ, 1 ≤ n →
        (1 - RatFunc.X : RatFunc ℚ) ^ n * PowerSeries.coeff n (p2C_TV L) =
          (Nat.centralBinom n : RatFunc ℚ) - 2 * ((L : RatFunc ℚ) ^ 3)⁻¹ *
            ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : RatFunc ℚ) * p2C_H L m := by
  have hV := p2C_V_ne_zero L
  obtain ⟨-, hB, -⟩ := p2C_foldseries L
  have h1 : p2C_TV L = 1 + (2 : RatFunc ℚ) • p2C_BVser L := by
    set w := Ring.inverse (p2C_foldElt L (RatFunc ℚ)⟦X⟧ PowerSeries.X) with hw
    have hmul : p2C_foldElt L (RatFunc ℚ)⟦X⟧ PowerSeries.X * w = 1 :=
      Ring.mul_inverse_cancel _ (p2C_foldElt_series_isUnit L)
    have h := (p2C_resolvent_trace L (RatFunc ℚ)⟦X⟧ PowerSeries.X w hmul).2
    have hL : ((L : (RatFunc ℚ)⟦X⟧) ^ 3) = ((L : RatFunc ℚ) ^ 3) • (1 : (RatFunc ℚ)⟦X⟧) := by
      rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
    have c : (2 : RatFunc ℚ) * (2 * (L : RatFunc ℚ) ^ 3)⁻¹ = ((L : RatFunc ℚ) ^ 3)⁻¹ := by
      rw [mul_inv, mul_inv_cancel_left₀ two_ne_zero]
    rw [p2C_TV, p2C_BVser, ← hw, h, hL, smul_add, smul_smul, inv_mul_cancel₀ hV, one_smul,
      smul_smul, c]
  refine ⟨h1, fun n hn ↦ ?_⟩
  have hn0 : n ≠ 0 := by omega
  have h2 := (p2C_trace_to_torus L n).1
  rw [h1, map_add, PowerSeries.coeff_one, ite_eq_right hn0, zero_add, PowerSeries.coeff_smul, hB,
    PowerSeries.coeff_mk, ite_eq_right hn0, smul_eq_mul]
  linear_combination 2 * h2

end

end Ising3D
