import Ising.PaperII.Moments.Transforms.Main
import Ising.PaperII.Pressure.Uniqueness.Moment

/-!
# Paper II, stage P2D: the extraction formula (eq:universal-rows) for formal power series

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), section 6.3
(`sections/06-magnetic-field.tex`), Theorem `thm:pressure-uniqueness`, second paragraph, and the
step of its proof at l.165-168.

Over a field `𝕜` of characteristic zero and for `c ∈ 𝕜` (the paper's `1 - y`):

* `p2D_xiSer c` is the series `ξ = c t/(1+t)²` in `t`, with linear coefficient `c`;
* `p2D_tinv c` is the series `t_c(ξ)`; for `c ≠ 0` it is the unique series with
  `c t_c = ξ (1 + t_c)²`, and the compositional inverse of `p2D_xiSer c` (`p2D_tinv_spec`); for
  `c = 0` the coordinate `ξ` degenerates and has no inverse (`p2D_xiSer_degenerate`);
* `p2D_extract c F n = n [ξ^n] {log(1 + t_c(ξ)) - F(t_c(ξ))}` is the extraction functional of
  (eq:universal-rows) applied to a formal series `F`.

Results:

* `p2D_extract_generic`: for ANY sequence `G_m`, the series `F = -Σ_m G_m t^m/m` has
  `p2D_extract c F n = c^{-n} (½ binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m) G_m)`;
* `p2D_extract_of_ftransform`: the proof step "(eq:ftransform) gives (eq:universal-rows)";
* `p2D_fser y`, the series `f(t, y) = -Σ_{m ≥ 1} G_m(y) t^m/m` of (eq:newton) at a real `y`;
* `p2D_universal_rows`: **(eq:universal-rows)** `B_n(y) = n [ξ^n] {log(1 + t_y(ξ)) -
  f_y(t_y(ξ))}` for every real `y ≠ 1` and `n ≥ 1`;
* `p2D_ftransform`: (eq:ftransform) at every real `y ≠ 1`, as an identity of series in `t`;
* `p2D_coeff_determine`: the coefficients `[t^m] f_y`, `m ≤ N`, determine
  `C_1(y), …, C_N(y)` and conversely (section 6.3, l.190-192).

That `p2D_fser y` is the Taylor series at `0` of the analytic germ `f_y`, for `0 < y ≤ 1`, is
`P2DGerm.p2D_taylor_f`.
-/

open scoped Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries

/-- The coordinate `ξ = c t/(1+t)²` as a power series in `t` (the paper's `c` is `1 - y`). -/
def p2D_xiSer {𝕜 : Type*} [Field 𝕜] (c : 𝕜) : 𝕜⟦X⟧ :=
  PowerSeries.C c * exAA_xi.map (Int.castRingHom 𝕜)

/-- The series `t_c(ξ)`, the local inverse of `ξ = c t/(1+t)²` with `t_c(0) = 0`: the Catalan
series in the variable `ξ/c`. It is the inverse for `c ≠ 0` (`p2D_tinv_spec`). -/
def p2D_tinv {𝕜 : Type*} [Field 𝕜] (c : 𝕜) : 𝕜⟦X⟧ :=
  rescale c⁻¹ (exAA_catR 𝕜)

/-- The extraction functional of (eq:universal-rows) on a formal series `F` in `t`:
`n [ξ^n] {log(1 + t_c(ξ)) - F(t_c(ξ))}`. -/
def p2D_extract {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] (c : 𝕜) (F : 𝕜⟦X⟧) (n : ℕ) : 𝕜 :=
  (n : 𝕜) * coeff n (((PowerSeries.log 𝕜).subst (p2D_tinv c) : 𝕜⟦X⟧) -
    (F.subst (p2D_tinv c) : 𝕜⟦X⟧))

/-- The series `f(t, y) = -Σ_{m ≥ 1} G_m(y) t^m / m` of (eq:newton) at a real `y`, with
`G_m = exAE_q m` (the term `m = 0` is `0`). -/
def p2D_fser (y : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun m ↦ -(Polynomial.aeval y (exAE_q m)) / (m : ℝ)

/-- `ξ (1+t)² = c t`, `ξ(0) = 0`, and "the derivative of `ξ` at `t = 0` is `1 - y`"
(section 6.3, l.165): the linear coefficient of `ξ = c t/(1+t)²` is `c`. -/
theorem p2D_xiSer_spec {𝕜 : Type*} [Field 𝕜] (c : 𝕜) :
    p2D_xiSer c * (1 + X) ^ 2 = PowerSeries.C c * X ∧ constantCoeff (p2D_xiSer c) = 0 ∧
      coeff 1 (p2D_xiSer c) = c := by
  have hmul : (exAA_xi.map (Int.castRingHom 𝕜)) * (1 + X) ^ 2 = (X : 𝕜⟦X⟧) := by
    have h := congrArg (PowerSeries.map (Int.castRingHom 𝕜)) exAA_xi_mul
    rw [map_mul, map_pow, map_add, map_one, PowerSeries.map_X] at h
    exact h
  have h1 : coeff 1 exAA_xi = 1 := by
    unfold exAA_xi
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_invOfUnit]
    simp
  refine ⟨?_, ?_, ?_⟩
  · unfold p2D_xiSer
    rw [mul_assoc, hmul]
  · unfold p2D_xiSer
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_C_mul, coeff_map,
      coeff_zero_eq_constantCoeff_apply, exAA_xi_constantCoeff, map_zero, mul_zero]
  · unfold p2D_xiSer
    rw [coeff_C_mul, coeff_map, h1, map_one, mul_one]

/-- The derivative of the function `ξ(t) = (1-y) t/(1+t)²` at `t = 0` is `1 - y`
(section 6.3, l.165), for every real `y`. -/
theorem p2D_xi_hasDerivAt (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - y) * t / (1 + t) ^ 2) (1 - y) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 - y) * t) (1 - y) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 - y)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2) 2 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow 2
    simpa using this
  have h := h1.div h2 (by norm_num)
  convert h using 1
  norm_num

/-- `t_c(0) = 0`, for every `c`. -/
theorem p2D_tinv_constantCoeff {𝕜 : Type*} [Field 𝕜] (c : 𝕜) :
    constantCoeff (p2D_tinv c) = 0 := by
  unfold p2D_tinv
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply, exAA_catR_constantCoeff]

/-- The functional equation `c t_c = ξ (1 + t_c)²`, for `c ≠ 0`. -/
theorem p2D_tinv_eq {𝕜 : Type*} [Field 𝕜] (c : 𝕜) (hc : c ≠ 0) :
    PowerSeries.C c * p2D_tinv c = X * (1 + p2D_tinv c) ^ 2 := by
  have h := congrArg (rescale c⁻¹) (exAA_catR_eq 𝕜)
  rw [map_mul, map_pow, map_add, map_one, rescale_X] at h
  have hcc : (PowerSeries.C c : 𝕜⟦X⟧) * PowerSeries.C c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  unfold p2D_tinv
  linear_combination (PowerSeries.C c : 𝕜⟦X⟧) * h +
    (X * (1 + rescale c⁻¹ (exAA_catR 𝕜)) ^ 2) * hcc

/-- Uniqueness of the solution of `c T = ξ (1 + T)²`, for `c ≠ 0`. -/
theorem p2D_tinv_unique {𝕜 : Type*} [Field 𝕜] (c : 𝕜) (hc : c ≠ 0) (T : 𝕜⟦X⟧)
    (hT : PowerSeries.C c * T = X * (1 + T) ^ 2) : T = p2D_tinv c := by
  have hcc : (PowerSeries.C c⁻¹ : 𝕜⟦X⟧) * PowerSeries.C c = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  have h0 := p2D_tinv_eq c hc
  refine exAA_cat_unique (PowerSeries.C c⁻¹ * X) T (p2D_tinv c) (by simp) ?_ ?_
  · linear_combination (PowerSeries.C c⁻¹ : 𝕜⟦X⟧) * hT - T * hcc
  · linear_combination (PowerSeries.C c⁻¹ : 𝕜⟦X⟧) * h0 - (p2D_tinv c) * hcc

/-- Substituting a series `T` without constant term into `ξ (1+t)² = c t`:
`ξ(T) (1 + T)² = c T`. -/
theorem p2D_xiSer_subst_mul {𝕜 : Type*} [Field 𝕜] (c : 𝕜) (T : 𝕜⟦X⟧)
    (hT : constantCoeff T = 0) :
    ((p2D_xiSer c).subst T : 𝕜⟦X⟧) * (1 + T) ^ 2 = PowerSeries.C c * T := by
  have hs : HasSubst T := HasSubst.of_constantCoeff_zero' hT
  have h := congrArg (substAlgHom hs) (p2D_xiSer_spec c).1
  rw [map_mul, map_pow, map_add, map_one, map_mul, coe_substAlgHom, subst_X hs, subst_C] at h
  exact h

/-- **The local inverse** (Theorem `thm:pressure-uniqueness`, "with `t_y(ξ)` the local inverse
satisfying `t_y(0) = 0`"). For `c ≠ 0`: `t_c(0) = 0`, `c t_c = ξ (1 + t_c)²`, the series `t_c`
and `ξ = c t/(1+t)²` are inverse to each other under substitution, and `t_c` is the only
solution of the functional equation and the only right inverse of `ξ` without constant term. -/
theorem p2D_tinv_spec {𝕜 : Type*} [Field 𝕜] (c : 𝕜) (hc : c ≠ 0) :
    constantCoeff (p2D_tinv c) = 0 ∧
      PowerSeries.C c * p2D_tinv c = X * (1 + p2D_tinv c) ^ 2 ∧
      (p2D_xiSer c).subst (p2D_tinv c) = X ∧ (p2D_tinv c).subst (p2D_xiSer c) = X ∧
      (∀ T : 𝕜⟦X⟧, PowerSeries.C c * T = X * (1 + T) ^ 2 → T = p2D_tinv c) ∧
      ∀ T : 𝕜⟦X⟧, constantCoeff T = 0 → (p2D_xiSer c).subst T = X → T = p2D_tinv c := by
  have h0 := p2D_tinv_constantCoeff c
  have heq := p2D_tinv_eq c hc
  have hs : HasSubst (p2D_tinv c) := HasSubst.of_constantCoeff_zero' h0
  have hξ0 : constantCoeff (p2D_xiSer c) = 0 := (p2D_xiSer_spec c).2.1
  have hsξ : HasSubst (p2D_xiSer c) := HasSubst.of_constantCoeff_zero' hξ0
  have hcc : (PowerSeries.C c⁻¹ : 𝕜⟦X⟧) * PowerSeries.C c = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  refine ⟨h0, heq, ?_, ?_, p2D_tinv_unique c hc, ?_⟩
  · have h := p2D_xiSer_subst_mul c (p2D_tinv c) h0
    have hunit : IsUnit ((1 + p2D_tinv c) ^ 2) := by
      rw [isUnit_iff_constantCoeff]
      simp [h0]
    have h2 : (1 + p2D_tinv c) ^ 2 * (((p2D_xiSer c).subst (p2D_tinv c) : 𝕜⟦X⟧) - X) = 0 := by
      linear_combination h + heq
    exact sub_eq_zero.1 ((hunit.mul_right_eq_zero).1 h2)
  · have h := congrArg (substAlgHom hsξ) heq
    rw [map_mul, map_mul, map_pow, map_add, map_one, coe_substAlgHom, subst_X hsξ, subst_C]
      at h
    have h : PowerSeries.C c * ((p2D_tinv c).subst (p2D_xiSer c) : 𝕜⟦X⟧) =
        p2D_xiSer c * (1 + ((p2D_tinv c).subst (p2D_xiSer c) : 𝕜⟦X⟧)) ^ 2 := h
    have hspec := (p2D_xiSer_spec c).1
    refine exAA_cat_unique (PowerSeries.C c⁻¹ * p2D_xiSer c) _ X (by simp [hξ0]) ?_ ?_
    · linear_combination (PowerSeries.C c⁻¹ : 𝕜⟦X⟧) * h -
        ((p2D_tinv c).subst (p2D_xiSer c) : 𝕜⟦X⟧) * hcc
    · linear_combination (-(PowerSeries.C c⁻¹ : 𝕜⟦X⟧)) * hspec - X * hcc
  · intro T hT0 hT
    have h := p2D_xiSer_subst_mul c T hT0
    rw [hT] at h
    exact p2D_tinv_unique c hc T h.symm

/-- **At `y = 1` the coordinate `ξ` degenerates** (section 6.3, l.196): for `c = 0` the series
`ξ = c t/(1+t)²` is zero and has no compositional inverse. -/
theorem p2D_xiSer_degenerate {𝕜 : Type*} [Field 𝕜] :
    p2D_xiSer (0 : 𝕜) = 0 ∧
      ¬ ∃ T : 𝕜⟦X⟧, constantCoeff T = 0 ∧ (p2D_xiSer (0 : 𝕜)).subst T = X := by
  have h0 : p2D_xiSer (0 : 𝕜) = 0 := by
    unfold p2D_xiSer
    rw [map_zero, zero_mul]
  refine ⟨h0, ?_⟩
  rintro ⟨T, hT0, hT⟩
  have hs : HasSubst T := HasSubst.of_constantCoeff_zero' hT0
  rw [h0, ← coe_substAlgHom hs, map_zero] at hT
  exact X_ne_zero hT.symm

/-- Substitution of `t_c` and of the Catalan series: `[ξ^n] H(t_c(ξ)) = c^{-n} [ξ^n] H(ζ(ξ))`,
for every series `H` and every `c`. -/
theorem p2D_coeff_subst_tinv {𝕜 : Type*} [Field 𝕜] (c : 𝕜) (H : 𝕜⟦X⟧) (n : ℕ) :
    coeff n (H.subst (p2D_tinv c) : 𝕜⟦X⟧) =
      c⁻¹ ^ n * coeff n (H.subst (exAA_catR 𝕜) : 𝕜⟦X⟧) := by
  rw [exAA_coeff_subst (p2D_tinv c) H (p2D_tinv_constantCoeff c) n n le_rfl,
    exAA_coeff_subst (exAA_catR 𝕜) H (exAA_catR_constantCoeff 𝕜) n n le_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  unfold p2D_tinv
  rw [← map_pow, coeff_rescale]
  ring

/-- **The Euler-operator step behind (eq:universal-rows).** For any sequence `G_m` over a field
of characteristic zero and `n ≥ 1`, with `F(t) = -Σ_m G_m t^m/m` and `ζ(ξ)` the Catalan series
(`ζ = ξ (1+ζ)²`): `n [ξ^n] {log(1 + ζ) - F(ζ)} = ½ binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m)
G_m`. -/
theorem p2D_euler_coeff {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] (G : ℕ → 𝕜) (n : ℕ)
    (hn : 1 ≤ n) :
    (n : 𝕜) * coeff n (((PowerSeries.log 𝕜 -
      (PowerSeries.mk fun m ↦ -(G m) / (m : 𝕜))).subst (exAA_catR 𝕜)) : 𝕜⟦X⟧) =
        p2D_fwd G n := by
  have hs := exAA_catR_hasSubst 𝕜
  have hchar : CharZero 𝕜 := algebraRat.charZero 𝕜
  have hXF : X * d⁄dX (PowerSeries.mk fun m ↦ -(G m) / (m : 𝕜)) =
      -(PowerSeries.mk fun m ↦ if m = 0 then 0 else G m) := by
    ext m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [coeff_succ_X_mul, coeff_derivative, map_neg, coeff_mk, coeff_mk]
      have hk : ((k : 𝕜) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      push_cast
      field_simp
  have hXlog : X * d⁄dX (PowerSeries.log 𝕜) * (1 + X) = X := by
    rw [mul_assoc, derivative_log_mul_one_add_X, mul_one]
  have hlogs : ((X * d⁄dX (PowerSeries.log 𝕜)).subst (exAA_catR 𝕜) : 𝕜⟦X⟧) *
      (1 + exAA_catR 𝕜) = exAA_catR 𝕜 := by
    have h := congrArg (substAlgHom hs) hXlog
    rw [map_mul, map_add, map_one, coe_substAlgHom, subst_X hs] at h
    exact h
  have heuler := exAA_euler_transport
    (PowerSeries.log 𝕜 - (PowerSeries.mk fun m ↦ -(G m) / (m : 𝕜)))
  have hsplit : X * d⁄dX (PowerSeries.log 𝕜 - (PowerSeries.mk fun m ↦ -(G m) / (m : 𝕜))) =
      X * d⁄dX (PowerSeries.log 𝕜) + (PowerSeries.mk fun m ↦ if m = 0 then 0 else G m) := by
    rw [map_sub, mul_sub, hXF]
    ring
  rw [hsplit, subst_add hs] at heuler
  have hinv := exAA_catInvR_mul 𝕜
  have hmain : X * d⁄dX (((PowerSeries.log 𝕜 -
      (PowerSeries.mk fun m ↦ -(G m) / (m : 𝕜))).subst (exAA_catR 𝕜)) : 𝕜⟦X⟧) =
      exAA_catR 𝕜 * exAA_catInvR 𝕜 + (1 + exAA_catR 𝕜) * exAA_catInvR 𝕜 *
        ((PowerSeries.mk fun m ↦ if m = 0 then 0 else G m).subst (exAA_catR 𝕜) : 𝕜⟦X⟧) := by
    linear_combination (exAA_catInvR 𝕜) * heuler -
      (X * d⁄dX (((PowerSeries.log 𝕜 -
        (PowerSeries.mk fun m ↦ -(G m) / (m : 𝕜))).subst (exAA_catR 𝕜)) : 𝕜⟦X⟧)) * hinv +
      (exAA_catInvR 𝕜) * hlogs
  have hc := exAA_C_transform G n hn
  rw [← hmain] at hc
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [coeff_succ_X_mul, coeff_derivative] at hc
  unfold p2D_fwd
  rw [← hc]
  push_cast
  ring

/-- **The extraction formula for an arbitrary sequence.** Over a field of characteristic zero,
for any sequence `G_m` and `n ≥ 1`: with `F(t) = -Σ_m G_m t^m / m`,
`n [ξ^n] {log(1 + t_c(ξ)) - F(t_c(ξ))} = c^{-n} (½ binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m)
G_m)`. The right side is `c^{-n}` times the moment transform (eq:moment) of `G`. (The statement
has content for `c ≠ 0`, where `t_c` is the inverse series; for `c = 0` both sides are `0`, by
the convention `0⁻¹ = 0`.) -/
theorem p2D_extract_generic {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] (c : 𝕜)
    (G : ℕ → 𝕜) (n : ℕ) (hn : 1 ≤ n) :
    p2D_extract c (PowerSeries.mk fun m ↦ -(G m) / (m : 𝕜)) n = c⁻¹ ^ n * p2D_fwd G n := by
  unfold p2D_extract
  rw [← subst_sub (HasSubst.of_constantCoeff_zero' (p2D_tinv_constantCoeff c)),
    p2D_coeff_subst_tinv, ← p2D_euler_coeff G n hn]
  ring

/-- **"The germ identity (eq:ftransform) therefore gives (eq:universal-rows)"** (section 6.3,
l.166-167). If `f(t) = log(1+t) - 𝓕(c t/(1+t)²)` as formal series and `c ≠ 0`, then
`log(1 + t_c(ξ)) - f(t_c(ξ)) = 𝓕(ξ)`, so the extraction functional returns `n [ξ^n] 𝓕`. -/
theorem p2D_extract_of_ftransform {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] (c : 𝕜) (hc : c ≠ 0)
    (f 𝓕 : 𝕜⟦X⟧)
    (h : f = PowerSeries.log 𝕜 - (𝓕.subst (p2D_xiSer c) : 𝕜⟦X⟧)) :
    ((PowerSeries.log 𝕜).subst (p2D_tinv c) : 𝕜⟦X⟧) - (f.subst (p2D_tinv c) : 𝕜⟦X⟧) = 𝓕 ∧
      ∀ n : ℕ, p2D_extract c f n = (n : 𝕜) * coeff n 𝓕 := by
  have h0 := p2D_tinv_constantCoeff c
  have hs : HasSubst (p2D_tinv c) := HasSubst.of_constantCoeff_zero' h0
  have hsξ : HasSubst (p2D_xiSer c) :=
    HasSubst.of_constantCoeff_zero' (p2D_xiSer_spec c).2.1
  have hmain : ((PowerSeries.log 𝕜).subst (p2D_tinv c) : 𝕜⟦X⟧) -
      (f.subst (p2D_tinv c) : 𝕜⟦X⟧) = 𝓕 := by
    rw [h, subst_sub hs, subst_comp_subst_apply hsξ hs, (p2D_tinv_spec c hc).2.2.1, X_subst]
    exact sub_sub_cancel _ _
  refine ⟨hmain, fun n ↦ ?_⟩
  unfold p2D_extract
  rw [hmain]

/-- The coefficients of `f(t, y)`: `[t^m] f_y = -G_m(y)/m`, and `[t^0] f_y = 0`. -/
theorem p2D_fser_coeff (y : ℝ) (m : ℕ) :
    coeff m (p2D_fser y) = -(Polynomial.aeval y (exAE_q m)) / (m : ℝ) ∧
      constantCoeff (p2D_fser y) = 0 := by
  refine ⟨by rw [p2D_fser, coeff_mk], ?_⟩
  rw [← coeff_zero_eq_constantCoeff_apply, p2D_fser, coeff_mk]
  simp

/-- The moment transform commutes with evaluation: `(p2D_fwd G)(y)` is the transform of the
values `G_m(y)`. -/
theorem p2D_fwd_aeval (y : ℝ) (G : ℕ → ℤ[X]) (n : ℕ) :
    Polynomial.aeval y (p2D_fwd G n) = p2D_fwd (fun m ↦ Polynomial.aeval y (G m)) n := by
  unfold p2D_fwd
  rw [map_add, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, map_natCast]

/-- The extraction functional on (eq:newton) at a real `y`:
`n [ξ^n] {log(1 + t_y(ξ)) - f_y(t_y(ξ))} = C_n(y)/(1-y)^n` (for `y = 1` both sides are `0`, by
the convention `0⁻¹ = 0`). -/
theorem p2D_extract_fser (y : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    p2D_extract (1 - y) (p2D_fser y) n = (1 - y)⁻¹ ^ n * Polynomial.aeval y (exAE_C n) := by
  rw [p2D_C_eq_fwd, p2D_fwd_aeval]
  exact p2D_extract_generic (1 - y) (fun m ↦ Polynomial.aeval y (exAE_q m)) n hn

/-- **(eq:universal-rows), formal form.** For every real `y ≠ 1` (in particular `0 < y < 1`)
and every `n ≥ 1`,
`B_n(y) = n [ξ^n] {log(1 + t_y(ξ)) - f_y(t_y(ξ))}`, where `f_y = p2D_fser y` is the series
(eq:newton) and `t_y = p2D_tinv (1 - y)` the inverse series of `ξ = (1-y) t/(1+t)²`. -/
theorem p2D_universal_rows (y : ℝ) (hy : y ≠ 1) (n : ℕ) (hn : 1 ≤ n) :
    p2D_extract (1 - y) (p2D_fser y) n = Polynomial.aeval y (exAE_B n) := by
  have hc : (1 - y) ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  rw [p2D_extract_fser y n hn, p2D_C_eval y n hn, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hc, one_pow, one_mul]

/-- **(eq:ftransform) at a real `y ≠ 1`**, as an identity of power series in `t`:
`f(t, y) = log(1+t) - 𝓕((1-y) t/(1+t)², y)` with `𝓕(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n / n`
(eq:Bndef). -/
theorem p2D_ftransform (y : ℝ) (hy : y ≠ 1) :
    p2D_fser y = PowerSeries.log ℝ -
      ((PowerSeries.mk fun n ↦ Polynomial.aeval y (exAE_B n) / (n : ℝ)).subst
        (p2D_xiSer (1 - y)) : ℝ⟦X⟧) := by
  have hc : (1 - y) ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have h0 := p2D_tinv_constantCoeff (1 - y)
  have hs : HasSubst (p2D_tinv (1 - y)) := HasSubst.of_constantCoeff_zero' h0
  have hsξ : HasSubst (p2D_xiSer (1 - y)) :=
    HasSubst.of_constantCoeff_zero' (p2D_xiSer_spec (1 - y)).2.1
  have hΨ : ((PowerSeries.log ℝ).subst (p2D_tinv (1 - y)) : ℝ⟦X⟧) -
      ((p2D_fser y).subst (p2D_tinv (1 - y)) : ℝ⟦X⟧) =
      PowerSeries.mk fun n ↦ Polynomial.aeval y (exAE_B n) / (n : ℝ) := by
    ext n
    rw [coeff_mk]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [map_sub, exAA_coeff_subst _ _ h0 0 0 le_rfl, exAA_coeff_subst _ _ h0 0 0 le_rfl]
      simp [(p2D_fser_coeff y 0).2]
    · have h := p2D_universal_rows y hy n hn
      unfold p2D_extract at h
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← h]
      field_simp
  have h := congrArg (fun Ψ : ℝ⟦X⟧ ↦ (Ψ.subst (p2D_xiSer (1 - y)) : ℝ⟦X⟧)) hΨ
  rw [subst_sub hsξ, subst_comp_subst_apply hs hsξ, subst_comp_subst_apply hs hsξ,
    (p2D_tinv_spec (1 - y) hc).2.2.2.1, X_subst, X_subst] at h
  rw [← h]
  exact (sub_sub_cancel _ _).symm

/-- **The coefficients `[t^m] f_y` for `1 ≤ m ≤ N` determine `C_1(y), …, C_N(y)` and
conversely** (section 6.3, l.190-192). For every real `y`, every candidate sequence `b` of
coefficients and every `N`: `b_m = [t^m] f_y` for `1 ≤ m ≤ N` if and only if the moment
transform of `-m b_m` reproduces `C_n(y)` for `1 ≤ n ≤ N`. -/
theorem p2D_coeff_determine (y : ℝ) (b : ℕ → ℝ) (N : ℕ) :
    (∀ m : ℕ, 1 ≤ m → m ≤ N → b m = coeff m (p2D_fser y)) ↔
      ∀ n : ℕ, 1 ≤ n → n ≤ N →
        p2D_fwd (fun m ↦ -(m : ℝ) * b m) n = Polynomial.aeval y (exAE_C n) := by
  have hC : ∀ n : ℕ, Polynomial.aeval y (exAE_C n) =
      p2D_fwd (fun m ↦ Polynomial.aeval y (exAE_q m)) n := by
    intro n
    rw [p2D_C_eq_fwd, p2D_fwd_aeval]
  simp only [hC]
  rw [← p2D_fwd_determines]
  refine forall_congr' fun m ↦ forall_congr' fun hm ↦ forall_congr' fun _ ↦ ?_
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [(p2D_fser_coeff y m).1]
  constructor
  · intro h
    rw [h]
    field_simp
  · intro h
    rw [← h]
    field_simp

end

end Ising3D
