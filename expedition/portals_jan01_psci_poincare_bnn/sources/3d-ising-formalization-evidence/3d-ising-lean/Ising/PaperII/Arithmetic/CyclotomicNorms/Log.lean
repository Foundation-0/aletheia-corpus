import Ising.PaperII.Arithmetic.CyclotomicNorms.Definitions

set_option autoImplicit false

/-!
# Paper II, stage P2B: the coefficients `H_m[Q]` and the formal logarithm (eq:Hdef)

Source: `sections/03-galois-construction.tex`, l.342-347 (eq:Hdef), `sections/02-model.tex`,
l.233-242 (eq:model-extract), and the proof of Corollary `cor:Hrec`
(`appendices/A-finite-lattice.tex`, l.35-44) of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`.

For a polynomial `Q` over a commutative ring `R` with `Q(0) = 1`:

* `p2B_logDer_spec`, `p2B_logDer_unique`: the series `p2B_logDer Q = Σ_m H_m[Q] t^m` is the
  quotient `(t ∂_t Q)/Q` in `R⟦t⟧`, i.e. the unique series `S` with `Q · S = t ∂_t Q`
  (first display in the proof of `cor:Hrec`);
* `p2B_newton`, `p2B_H_rec`: `m Q_m = H_m + Σ_{j=1}^{m-1} Q_j H_{m-j}` and the same solved for
  `H_m` ("the recursion involves no division");
* `p2B_log_eq`, `p2B_coeff_log`: `log Q = Σ_{m ≥ 1} H_m[Q]/m · t^m` for the formal logarithm,
  over any `ℚ`-algebra (eq:Hdef);
* `p2B_H_map`, `p2B_logDer_mul`, `p2B_logDer_prod`, `p2B_H_comp_C_mul_X`: functoriality, the
  logarithmic derivative of a product, and `H_m[Q(a t)] = a^m H_m[Q]`;
* `p2B_qL_eq`, `p2B_H_torus`, `p2B_model_extract`: the torus polynomial `Q_V` of the library:
  `H_m[Q_V] = -V q_{L,m}`, its value `-V G_m` for `L ≥ 2m`, and (eq:model-extract).
-/

open Polynomial

namespace Ising3D

section ring

variable {R : Type*} [CommRing R]

/-- The series `p2B_logDer Q` has the coefficients `H_m[Q]`. -/
theorem p2B_logDer_eq_mk (Q : R[X]) : p2B_logDer Q = PowerSeries.mk (p2B_H Q) := by
  ext m
  rw [PowerSeries.coeff_mk]
  rfl

/-- **(eq:Hdef), first display of the proof of `cor:Hrec`.** For `Q(0) = 1`,
`t ∂_t Q = Q · Σ_{s} H_s[Q] t^s` in `R⟦t⟧`: the series `p2B_logDer Q` is the quotient `DQ/Q`. -/
theorem p2B_logDer_spec (Q : R[X]) (hQ : Q.coeff 0 = 1) :
    (Q : PowerSeries R) * p2B_logDer Q = ((X * derivative Q : R[X]) : PowerSeries R) := by
  have h : (Q : PowerSeries R) * PowerSeries.invOfUnit (Q : PowerSeries R) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hQ]
      rfl)
  rw [p2B_logDer, mul_left_comm, h, mul_one]

/-- The quotient `DQ/Q` is unique: a series `S` with `Q · S = t ∂_t Q` is `p2B_logDer Q`. -/
theorem p2B_logDer_unique (Q : R[X]) (hQ : Q.coeff 0 = 1) (S : PowerSeries R)
    (hS : (Q : PowerSeries R) * S = ((X * derivative Q : R[X]) : PowerSeries R)) :
    S = p2B_logDer Q := by
  have h : (Q : PowerSeries R) * PowerSeries.invOfUnit (Q : PowerSeries R) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hQ]
      rfl)
  calc S = ((Q : PowerSeries R) * PowerSeries.invOfUnit (Q : PowerSeries R) 1) * S := by
        rw [h, one_mul]
    _ = ((Q : PowerSeries R) * S) * PowerSeries.invOfUnit (Q : PowerSeries R) 1 := by ring
    _ = p2B_logDer Q := by rw [hS, p2B_logDer]

/-- `H_0[Q] = 0`: the series `DQ/Q` has no constant term. -/
theorem p2B_H_zero (Q : R[X]) : p2B_H Q 0 = 0 := by
  rw [p2B_H, p2B_logDer, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply (R := R), Polynomial.coeff_coe,
    mul_coeff_zero, coeff_X_zero, zero_mul, zero_mul]

/-- `H_m[1] = 0` (the degenerate case `Q = 1`). -/
theorem p2B_H_one (m : ℕ) : p2B_H (1 : R[X]) m = 0 := by
  simp [p2B_H, p2B_logDer]

/-- **Second display of the proof of `cor:Hrec`.** For `Q = Σ_j Q_j t^j` with `Q_0 = 1`,
`m Q_m = H_m[Q] + Σ_{j=1}^{m-1} Q_j H_{m-j}[Q]`, over any commutative ring. -/
theorem p2B_newton (Q : R[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) :
    (m : R) * Q.coeff m = p2B_H Q m + ∑ j ∈ Finset.Ico 1 m, Q.coeff j * p2B_H Q (m - j) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [p2B_H_zero]
  have h := congrArg (PowerSeries.coeff m) (p2B_logDer_spec Q hQ)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (Q : PowerSeries R) * PowerSeries.coeff j (p2B_logDer Q)),
    Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm] at h
  simp only [Polynomial.coeff_coe, Nat.sub_zero, Nat.sub_self, hQ, one_mul, zero_add] at h
  have h0 : PowerSeries.coeff 0 (p2B_logDer Q) = 0 := p2B_H_zero Q
  have h1 : (X * derivative Q).coeff m = (m : R) * Q.coeff m := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring
  rw [h0, mul_zero, add_zero, h1] at h
  exact h.symm

/-- **The logarithmic recursion for `H_m` (proof of `cor:Hrec`).**
`H_m[Q] = m Q_m - Σ_{j=1}^{m-1} Q_j H_{m-j}[Q]`; the coefficient of `H_m[Q]` is `Q_0 = 1`, so the
recursion involves no division and holds over any commutative ring. -/
theorem p2B_H_rec (Q : R[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) :
    p2B_H Q m = (m : R) * Q.coeff m - ∑ j ∈ Finset.Ico 1 m, Q.coeff j * p2B_H Q (m - j) := by
  rw [p2B_newton Q hQ m]
  ring

/-- `H_m` is compatible with ring maps: `H_m[φ(Q)] = φ(H_m[Q])`. -/
theorem p2B_H_map {S : Type*} [CommRing S] (φ : R →+* S) (Q : R[X]) (hQ : Q.coeff 0 = 1)
    (m : ℕ) : p2B_H (Q.map φ) m = φ (p2B_H Q m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hQ' : (Q.map φ).coeff 0 = 1 := by rw [coeff_map, hQ, map_one]
    rw [p2B_H_rec _ hQ', p2B_H_rec Q hQ, map_sub, map_mul, map_natCast, map_sum, coeff_map]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [map_mul, coeff_map, ih (m - j) (by omega)]

/-- The logarithmic derivative of a product is the sum of the logarithmic derivatives. -/
theorem p2B_logDer_mul (P Q : R[X]) (hP : P.coeff 0 = 1) (hQ : Q.coeff 0 = 1) :
    p2B_logDer (P * Q) = p2B_logDer P + p2B_logDer Q := by
  symm
  apply p2B_logDer_unique (P * Q) (by rw [mul_coeff_zero, hP, hQ, mul_one])
  have h1 := p2B_logDer_spec P hP
  have h2 := p2B_logDer_spec Q hQ
  calc ((P * Q : R[X]) : PowerSeries R) * (p2B_logDer P + p2B_logDer Q)
      = (Q : PowerSeries R) * ((P : PowerSeries R) * p2B_logDer P) +
        (P : PowerSeries R) * ((Q : PowerSeries R) * p2B_logDer Q) := by
        rw [Polynomial.coe_mul]
        ring
    _ = _ := by
        rw [h1, h2, ← Polynomial.coe_mul, ← Polynomial.coe_mul, ← Polynomial.coe_add]
        congr 1
        rw [derivative_mul]
        ring

/-- The logarithmic derivative of a finite product. -/
theorem p2B_logDer_prod {ι : Type*} (s : Finset ι) (f : ι → R[X])
    (hf : ∀ i ∈ s, (f i).coeff 0 = 1) :
    p2B_logDer (∏ i ∈ s, f i) = ∑ i ∈ s, p2B_logDer (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [p2B_logDer]
  | insert a s ha ih =>
    have h1 : (∏ i ∈ s, f i).coeff 0 = 1 := by
      rw [coeff_zero_prod]
      exact Finset.prod_eq_one fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, p2B_logDer_mul _ _
      (hf a (Finset.mem_insert_self a s)) h1, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- `D` commutes with the substitutions `t ↦ a t` (§3.2): `H_m[Q(a t)] = a^m H_m[Q]`. -/
theorem p2B_H_comp_C_mul_X (Q : R[X]) (hQ : Q.coeff 0 = 1) (a : R) (m : ℕ) :
    p2B_H (Q.comp (C a * X)) m = a ^ m * p2B_H Q m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hQ' : (Q.comp (C a * X)).coeff 0 = 1 := by
      rw [comp_C_mul_X_coeff, hQ, pow_zero, mul_one]
    rw [p2B_H_rec _ hQ', p2B_H_rec Q hQ, mul_sub, Finset.mul_sum, comp_C_mul_X_coeff]
    congr 1
    · ring
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [comp_C_mul_X_coeff, ih (m - j) (by omega)]
    have h : a ^ m = a ^ j * a ^ (m - j) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h]
    ring

end ring

/-- **(eq:Hdef), coefficientwise.** `m · [t^m] log Q = H_m[Q]` for every `m`. -/
theorem p2B_coeff_log {R : Type*} [CommRing R] [Algebra ℚ R] (Q : R[X]) (hQ : Q.coeff 0 = 1)
    (m : ℕ) :
    (m : ℚ) • PowerSeries.coeff m (PowerSeries.logOf (Q : PowerSeries R)) = p2B_H Q m := by
  have h0 : PowerSeries.constantCoeff (Q : PowerSeries R) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hQ]
  have hg : PowerSeries.constantCoeff ((Q : PowerSeries R) - 1) = 0 := by
    rw [map_sub, h0, map_one, sub_self]
  have h := quickLc_derivative_log_subst_mul hg
  have h1 : (1 : PowerSeries R) + ((Q : PowerSeries R) - 1) = (Q : PowerSeries R) := by ring
  have h2 : PowerSeries.derivative (R := R) ((Q : PowerSeries R) - 1) =
      ((derivative Q : R[X]) : PowerSeries R) := by
    rw [map_sub, PowerSeries.derivative_coe]
    simp
  rw [h1, h2] at h
  have key : PowerSeries.X *
      PowerSeries.derivative (R := R) (PowerSeries.logOf (Q : PowerSeries R)) =
        p2B_logDer Q := by
    apply p2B_logDer_unique Q hQ
    rw [PowerSeries.logOf_eq, mul_left_comm, mul_comm (Q : PowerSeries R), h, Polynomial.coe_mul,
      Polynomial.coe_X]
  rw [p2B_H, ← key, Algebra.smul_def, map_natCast]
  rcases m with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- **(eq:Hdef), the formal logarithm.** For `Q(0) = 1` over a `ℚ`-algebra,
`log Q = Σ_{m ≥ 1} H_m[Q]/m · t^m`; `PowerSeries.logOf f` is the series `log(1 + X)` evaluated at
`f - 1`, and the coefficient of `t^0` on the right is `0`. -/
theorem p2B_log_eq {R : Type*} [CommRing R] [Algebra ℚ R] (Q : R[X]) (hQ : Q.coeff 0 = 1) :
    PowerSeries.logOf (Q : PowerSeries R) =
      PowerSeries.mk fun m ↦ ((m : ℚ)⁻¹) • p2B_H Q m := by
  ext m
  rw [PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : PowerSeries.constantCoeff (Q : PowerSeries R) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hQ]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_logOf h0]
    simp
  · have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [← p2B_coeff_log Q hQ m, inv_smul_smul₀ hm0]

/-! ### The torus polynomial -/

/-- The library's `q_{L,m} = -[t^m] t ∂_t Q_L/(N_L Q_L)` is `-H_m[Q_V]/V`. -/
theorem p2B_qL_eq (L : ℕ) [NeZero L] (m : ℕ) :
    exAH_qL L m = -(((L : ℚ) ^ 3)⁻¹ • (p2B_H (exAH_Q L) m).map (Int.castRingHom ℚ)) := by
  rfl

/-- For `m ≥ 1` and `L ≥ 2m`, `H_m[Q_V] = -V G_m` in `ℤ[y]`, `G_m = exAE_q m` being the
normalized Newton sum (the library's stabilisation theorem `exAH_torus_euler_coeff`). -/
theorem p2B_H_torus (L : ℕ) [NeZero L] (m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) :
    p2B_H (exAH_Q L) m = -((L : ℤ[X]) ^ 3 * exAE_q m) := by
  exact exAH_torus_euler_coeff L m hm hL

/-- **(eq:model-extract).** `V⁻¹ [t^m] (t ∂_t Q_V)/Q_V = (m/V) [t^m] log Q_V` in `ℚ[y]`, for
every `m` and every torus; `exAH_Qser L` is `Q_V` as a power series over `ℚ[y]`. -/
theorem p2B_model_extract (L : ℕ) [NeZero L] (m : ℕ) :
    ((L : ℚ) ^ 3)⁻¹ • (p2B_H (exAH_Q L) m).map (Int.castRingHom ℚ) =
      ((m : ℚ) / (L : ℚ) ^ 3) • PowerSeries.coeff m (PowerSeries.logOf (exAH_Qser L)) := by
  have hQ : (exAH_Q L).coeff 0 = 1 := by
    have h := exAH_Q_constantCoeff L
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe] at h
  have hQ' : ((exAH_Q L).map (mapRingHom (Int.castRingHom ℚ))).coeff 0 = 1 := by
    rw [coeff_map, hQ, map_one]
  have hser : exAH_Qser L =
      (((exAH_Q L).map (mapRingHom (Int.castRingHom ℚ)) : (ℚ[X])[X]) : PowerSeries ℚ[X]) := by
    rw [exAH_Qser, Polynomial.polynomial_map_coe]
  have h := p2B_coeff_log _ hQ' m
  rw [p2B_H_map _ _ hQ] at h
  rw [hser, div_eq_inv_mul, ← smul_smul, h]
  rfl

end Ising3D
