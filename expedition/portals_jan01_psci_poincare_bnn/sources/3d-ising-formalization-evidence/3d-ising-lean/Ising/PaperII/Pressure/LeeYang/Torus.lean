import Ising.PaperII.Pressure.LeeYang.Definitions

/-!
# Stage P2E: the torus polynomial at `y = 1`, its first coefficient and the invariant ratio

Paper II, section 4.1 (`04-coefficient-reconstruction.tex`, lines 36-56), section 5.2
(`05-zero-field.tex`, lines 187-207) and section 7.1 (`07-yang-lee.tex`, lines 33-39, 101).

* `p2E_Q_at_one`, `p2E_QF_one`, `p2E_QR_zero_coupling`: `Q_V(t, 1) = (1 + t)^V` (independent
  spins), as a polynomial identity over `ℤ`, over any commutative ring and for the real
  polynomial at `K = 0`;
* `p2E_QF_reciprocity`, `p2E_ratio_invariant`, `p2E_QF_eq_W`: (eq:reciprocity) at the points
  of any field, the invariance of `Q_V(t, y)/(1 + t)^V` under `t ↦ t⁻¹`, and
  `Q_V(t, y)/(1 + t)^V = W_V(y, t/(1 + t)²)` (eq:invariant-ratio);
* `p2E_Q_coeff_one`, `p2E_Q_first_order`: `Q_V(t, y) = 1 + V t y³ + O(t²)` for `L ≥ 2`;
* `p2E_W_coeff_one`, `p2E_one_spin_normalization`: (eq:one-spin-normalization),
  `[s](-V⁻¹ log(Q_V/(1 + t)^V)) = 1 - y³`;
* `p2E_zeros_zero_coupling`, `p2E_mom_zero_coupling`: at `y = 1` all zeros equal `-1` and all
  moments of positive order vanish;
* `p2E_qL_at_one`, `p2E_H_at_one`, `p2E_bracket_at_one`, `p2E_mom_bracket`:
  `H_m[Q_V](1) = (-1)^{m-1} V`, the vanishing of the bracket of (eq:fourier-moment) at `y = 1`,
  and the paper's defining expression of `m_{V,n}(y)`.

For `L = 1` the torus of the library has one site carrying three loops, `Q_V = 1 + t` for every
`y`, and the coefficient of `t` is `1`, not `y³`: the statements on the first coefficient need
`L ≥ 2` (the paper assumes `L ≥ 3`).
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### Independent spins: `y = 1` -/

/-- **`Q_V(t, 1) = (1 + t)^V`** (independent spins; `04`, line 36) over any commutative ring. -/
theorem p2E_QF_one {F : Type*} [CommRing F] (L : ℕ) [NeZero L] :
    p2E_QF L (1 : F) = (1 + X) ^ (L ^ 3) := by
  have h := Finset.sum_pow_mul_eq_add_pow (X : F[X]) 1 (Finset.univ : Finset (InfraSite L))
  rw [Finset.card_univ, exAH_pt_card_site, Finset.powerset_univ] at h
  rw [p2E_QF, exAH_Q, Polynomial.map_sum, add_comm, ← h]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Polynomial.map_monomial, coe_eval₂RingHom, eval₂_X_pow, one_pow, one_pow, mul_one,
    X_pow_eq_monomial]

/-- **`Q_V(t, 1) = (1 + t)^V`** as an identity in `ℤ[t]`: the coefficients of `exAH_Q L`,
polynomials in `y`, are evaluated at `y = 1`. -/
theorem p2E_Q_at_one (L : ℕ) [NeZero L] :
    (exAH_Q L).map (evalRingHom (1 : ℤ)) = (1 + X) ^ (L ^ 3) := by
  have h := Finset.sum_pow_mul_eq_add_pow (X : ℤ[X]) 1 (Finset.univ : Finset (InfraSite L))
  rw [Finset.card_univ, exAH_pt_card_site, Finset.powerset_univ] at h
  rw [exAH_Q, Polynomial.map_sum, add_comm, ← h]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Polynomial.map_monomial, coe_evalRingHom, eval_pow, eval_X, one_pow, one_pow, mul_one,
    X_pow_eq_monomial]

/-- **`Q_V(t, 1) = (1 + t)^V`** for the real polynomial of the library at `K = 0`
(`y = e^{0} = 1`); `07`, line 38. -/
theorem p2E_QR_zero_coupling (L : ℕ) [NeZero L] : exAH_QR L 0 = (1 + X) ^ (L ^ 3) := by
  have h : exAE_y 0 = 1 := by simp [exAE_y]
  rw [← p2E_QF_real, h, p2E_QF_one]

/-! ### Reciprocity and the invariant ratio at the points of a field -/

/-- **(eq:reciprocity)** at the points of a field: `Q_V(t, y) = t^V Q_V(t⁻¹, y)` for
`t ≠ 0`. -/
theorem p2E_QF_reciprocity {F : Type*} [Field F] (L : ℕ) [NeZero L] (y t : F) (ht : t ≠ 0) :
    (p2E_QF L y).eval t = t ^ (L ^ 3) * (p2E_QF L y).eval t⁻¹ := by
  have hrefl : (p2E_QF L y).reflect (L ^ 3) = p2E_QF L y := by
    rw [p2E_QF, reflect_map, exAH_Q_reflect]
  have hdeg : (p2E_QF L y).natDegree ≤ L ^ 3 :=
    natDegree_map_le.trans (exAH_Q_natDegree L).le
  let _i : Invertible t := invertibleOfNonzero ht
  have h := eval₂_reflect_mul_pow (RingHom.id F) t (L ^ 3) (p2E_QF L y) hdeg
  rw [hrefl, invOf_eq_inv, eval₂_id, eval₂_id] at h
  rw [← h, mul_comm]

/-- **The ratio `Q_V(t, y)/(1 + t)^V` is invariant under `t ↦ t⁻¹`** (`04`, lines 37-38), at
the points `y`, `t ≠ 0` of any field (at `t = -1` both sides are `0` by the convention
`x/0 = 0`). The paper's statement in `E(t)`, `E = ℚ(y)`, is the case `F = E(t)` with `y` and `t`
the two generators. -/
theorem p2E_ratio_invariant {F : Type*} [Field F] (L : ℕ) [NeZero L] (y t : F) (ht : t ≠ 0) :
    (p2E_QF L y).eval t⁻¹ / (1 + t⁻¹) ^ (L ^ 3) = (p2E_QF L y).eval t / (1 + t) ^ (L ^ 3) := by
  have h1 : (1 + t) = t * (1 + t⁻¹) := by
    field_simp
    ring
  rw [p2E_QF_reciprocity L y t ht, h1, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ ht)]

/-- **(eq:invariant-ratio)** at the points of a field: `Q_V(t, y) = (1 + t)^V W_V(y, s)` with
`s = t/(1 + t)²`, i.e. `R_V = W_V(y, s)` is a polynomial in the invariant `s`. -/
theorem p2E_QF_eq_W {F : Type*} [Field F] (L : ℕ) [NeZero L] (y t : F) (ht1 : 1 + t ≠ 0) :
    (p2E_QF L y).eval t = (1 + t) ^ (L ^ 3) * (p2E_WF L y).eval (t / (1 + t) ^ 2) := by
  obtain ⟨hdeg, -, hQ⟩ := exAH_W_spec L
  set φ : ℤ[X] →+* F := eval₂RingHom (Int.castRingHom F) y with hφ
  have h1 : (p2E_QF L y).eval t = ∑ j ∈ Finset.range (L ^ 3 / 2 + 1),
      φ ((exAH_W L).coeff j) * t ^ j * (1 + t) ^ (L ^ 3 - 2 * j) := by
    rw [p2E_QF]
    conv_lhs => rw [hQ]
    rw [Polynomial.map_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
      map_X, map_C, eval_mul, eval_pow, eval_add, eval_one, eval_X, eval_C]
    rfl
  have h2 : (p2E_WF L y).eval (t / (1 + t) ^ 2) = ∑ j ∈ Finset.range (L ^ 3 / 2 + 1),
      φ ((exAH_W L).coeff j) * (t / (1 + t) ^ 2) ^ j := by
    rw [p2E_WF, eval_eq_sum_range'
      (lt_of_le_of_lt (natDegree_map_le.trans hdeg) (Nat.lt_succ_self _))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_map]
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : 2 * j ≤ L ^ 3 := by
    have := Finset.mem_range.1 hj
    omega
  have h3 : (1 + t) ^ (L ^ 3) = (1 + t) ^ (L ^ 3 - 2 * j) * ((1 + t) ^ 2) ^ j := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [h3, div_pow]
  field_simp

/-! ### The first coefficient -/

/-- For `L ≥ 2` a single site of the torus spans no bond: `e({x}) = 0`. -/
theorem p2E_torusBonds_singleton (L : ℕ) [NeZero L] (hL : 2 ≤ L) (x : InfraSite L) :
    exAH_torusBonds L {x} = ∅ := by
  have : Fact (1 < L) := ⟨by omega⟩
  rw [exAH_torusBonds, Finset.filter_eq_empty_iff]
  intro b hb hmem
  rw [Finset.mem_product, Finset.mem_singleton] at hb
  rw [Finset.mem_singleton, hb.1] at hmem
  have h0 : infraUnit L b.2 = 0 := by
    have h1 : x + infraUnit L b.2 = x + 0 := by rw [hmem, add_zero]
    exact add_left_cancel h1
  have h1 := congrFun h0 b.2
  simp [infraUnit] at h1

/-- The subsets of cardinality one of a finite type are as many as its elements. -/
theorem p2E_card_filter_card_one (α : Type*) [Fintype α] [DecidableEq α] :
    ((Finset.univ : Finset (Finset α)).filter fun S ↦ S.card = 1).card = Fintype.card α := by
  have h : ((Finset.univ : Finset (Finset α)).filter fun S ↦ S.card = 1) =
      Finset.powersetCard 1 Finset.univ := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [h, Finset.card_powersetCard, Finset.card_univ, Nat.choose_one_right]

/-- The constant term of `exAH_recW N P` is the constant term of `P`. -/
theorem p2E_recW_coeff_zero {R : Type*} [CommRing R] (N : ℕ) (P : R[X]) :
    (exAH_recW N P).coeff 0 = P.coeff 0 := by
  match N with
  | 0 => simp [exAH_recW]
  | 1 => simp [exAH_recW]
  | N + 2 => simp [exAH_recW]

/-- The coefficient of `s` in the expansion of `P` in the reciprocal basis
`t^j (1 + t)^{N + 2 - 2j}` is `[t] P - (N + 2) [t^0] P`. -/
theorem p2E_recW_coeff_one {R : Type*} [CommRing R] (N : ℕ) (P : R[X]) :
    (exAH_recW (N + 2) P).coeff 1 = P.coeff 1 - P.coeff 0 * ((N + 2 : ℕ) : R) := by
  rw [exAH_recW, coeff_add, coeff_C_of_ne_zero one_ne_zero, zero_add, coeff_X_mul,
    p2E_recW_coeff_zero, coeff_divX, coeff_sub, coeff_C_mul, coeff_one_add_X_pow,
    Nat.choose_one_right]

/-- **`[t] Q_V = V y³`** for `L ≥ 2`: there are `V` ways of reversing a single spin, each with
weight `t y³` (`04`, lines 50-52). -/
theorem p2E_Q_coeff_one (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    (exAH_Q L).coeff 1 = ((L ^ 3 : ℕ) : ℤ[X]) * X ^ 3 := by
  have h1 : ∀ S : Finset (InfraSite L),
      (monomial S.card ((X : ℤ[X]) ^ (3 * S.card - (exAH_torusBonds L S).card))).coeff 1 =
        if S.card = 1 then (X : ℤ[X]) ^ 3 else 0 := by
    intro S
    rw [coeff_monomial_apply]
    split_ifs with hS
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hS
      rw [p2E_torusBonds_singleton L hL x]
      simp
    · rfl
  rw [exAH_Q, finsetSum_coeff, Finset.sum_congr rfl fun S _ ↦ h1 S, ← Finset.sum_filter,
    Finset.sum_const, p2E_card_filter_card_one, exAH_pt_card_site, nsmul_eq_mul]

/-- **`Q_V(t, y) = 1 + V t y³ + O(t²)`** for `L ≥ 2` (`04`, line 52): the remainder is a
multiple of `t²`. -/
theorem p2E_Q_first_order (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    ∃ R : (ℤ[X])[X],
      exAH_Q L = 1 + C (((L ^ 3 : ℕ) : ℤ[X]) * X ^ 3) * X + X ^ 2 * R := by
  have hdvd : (X : (ℤ[X])[X]) ^ 2 ∣
      exAH_Q L - (1 + C (((L ^ 3 : ℕ) : ℤ[X]) * X ^ 3) * X) := by
    rw [X_pow_dvd_iff]
    intro d hd
    have hd' : d = 0 ∨ d = 1 := by omega
    rcases hd' with rfl | rfl
    · simp [exAH_Q_coeff_zero]
    · rw [coeff_sub, coeff_add, p2E_Q_coeff_one L hL, coeff_one, coeff_C_mul, coeff_X_one]
      simp
  obtain ⟨R, hR⟩ := hdvd
  exact ⟨R, by rw [← hR]; ring⟩

/-- The coefficient of `s` in `R_V = W_V(y, s)` is `V (y³ - 1)`, for `L ≥ 2`. -/
theorem p2E_W_coeff_one (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    (exAH_W L).coeff 1 = ((L ^ 3 : ℕ) : ℤ[X]) * (X ^ 3 - 1) := by
  obtain ⟨N, hN⟩ : ∃ N, L ^ 3 = N + 2 := by
    have h8 : 2 ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left hL 3
    exact ⟨L ^ 3 - 2, by omega⟩
  have hW : exAH_W L = exAH_recW (N + 2) (exAH_Q L) := by rw [exAH_W, hN]
  rw [hW, p2E_recW_coeff_one, p2E_Q_coeff_one L hL, exAH_Q_coeff_zero, ← hN]
  ring

/-- **(eq:one-spin-normalization).** `[s](-V⁻¹ log(Q_V(t, y)/(1 + t)^V)) = 1 - y³` for
`L ≥ 2`: the ratio is the polynomial `W_V(y, s)` in `s = t/(1 + t)²`, a power series in `s`
over `ℚ[y]` with constant term one, and `log` is the formal logarithm. -/
theorem p2E_one_spin_normalization (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    PowerSeries.coeff 1 (-(((L : ℚ) ^ 3)⁻¹ • ((PowerSeries.log ℚ[X]).subst
      (PowerSeries.map (mapRingHom (Int.castRingHom ℚ))
        ((exAH_W L : (ℤ[X])[X]) : PowerSeries ℤ[X]) - 1) : PowerSeries ℚ[X]))) =
      1 - X ^ 3 := by
  set q : PowerSeries ℤ[X] := ((exAH_W L : (ℤ[X])[X]) : PowerSeries ℤ[X]) - 1 with hq
  have hW0 : (exAH_W L).coeff 0 = 1 := (exAH_W_spec L).2.1
  have hq0 : PowerSeries.constantCoeff q = 0 := by
    rw [hq, map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, hW0, sub_self]
  have hmap : PowerSeries.map (mapRingHom (Int.castRingHom ℚ)) q =
      PowerSeries.map (mapRingHom (Int.castRingHom ℚ))
        ((exAH_W L : (ℤ[X])[X]) : PowerSeries ℤ[X]) - 1 := by
    rw [hq, map_sub, map_one]
  have h := quickLc_coeff_log_subst_map (mapRingHom (Int.castRingHom ℚ)) hq0 0
  rw [hmap] at h
  have hc : PowerSeries.coeff 0 (PowerSeries.derivative q * PowerSeries.invOfUnit (1 + q) 1) =
      ((L ^ 3 : ℕ) : ℤ[X]) * (X ^ 3 - 1) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_invOfUnit,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative, hq,
      map_sub, Polynomial.coeff_coe, p2E_W_coeff_one L hL]
    simp
  rw [hc] at h
  have hL0 : (L : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  simp only [Nat.cast_zero, zero_add, mul_one] at h
  rw [map_neg, PowerSeries.coeff_smul, h]
  simp only [coe_mapRingHom, Polynomial.map_mul, Polynomial.map_natCast, Polynomial.map_sub,
    Polynomial.map_pow, map_X, Polynomial.map_one]
  rw [smul_eq_C_mul]
  have hC : (((L ^ 3 : ℕ) : ℚ[X])) = C ((L : ℚ) ^ 3) := by simp
  rw [hC, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hL0, C_1]
  ring

/-! ### The zeros and the moments at `y = 1` -/

/-- **At `y = 1` all zeros equal `-1`** (`07`, line 101): the `V` zeros of
`Q_V(t, 1) = (1 + t)^V`. -/
theorem p2E_zeros_zero_coupling (L : ℕ) [NeZero L] :
    exAH_zeros L 0 = Multiset.replicate (L ^ 3) (-1) := by
  have h : (1 + X : ℝ[X]) = X - C (-1) := by
    rw [C_neg, C_1]
    ring
  rw [exAH_zeros, p2E_QR_zero_coupling, aroots_pow, h, aroots_X_sub_C,
    Multiset.nsmul_singleton]
  simp

/-- **At `y = 1` all moments of positive order vanish** (`05`, line 207; `07`, line 101):
`m_{V,n}(1) = 0` for `n ≥ 1`, without any division by `1 - y`. -/
theorem p2E_mom_zero_coupling (L : ℕ) [NeZero L] (n : ℕ) (hn : 1 ≤ n) : p2E_mom L 0 n = 0 := by
  have h : exAH_fold (-1) = 0 := by simp [exAH_fold]
  rw [p2E_mom, p2E_zeros_zero_coupling, Multiset.map_replicate, h, zero_pow (by omega),
    Multiset.sum_replicate, smul_zero, zero_div]

/-- `q_{V,m}(y) = (-1)^m` at `y = e^{0} = 1`, for `m ≥ 1`: the inverse power sums of the zeros,
all equal to `-1`. -/
theorem p2E_qL_aeval_zero_coupling (L : ℕ) [NeZero L] (m : ℕ) (hm : 1 ≤ m) :
    aeval (exAE_y 0) (exAH_qL L m) = (-1 : ℝ) ^ m := by
  have h := exAH_power_sums L 0 le_rfl m hm
  rw [p2E_zeros_zero_coupling, Multiset.map_replicate, Multiset.sum_replicate] at h
  have hL0 : (L : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have h2 : ((L : ℝ) ^ 3 * (-1) ^ m : ℝ) = (L : ℝ) ^ 3 * aeval (exAE_y 0) (exAH_qL L m) := by
    have h3 : (((L : ℝ) ^ 3 * (-1) ^ m : ℝ) : ℂ) =
        (((L : ℝ) ^ 3 * aeval (exAE_y 0) (exAH_qL L m) : ℝ) : ℂ) := by
      rw [← h]
      simp
    exact_mod_cast h3
  exact (mul_left_cancel₀ hL0 h2).symm

/-- `q_{V,m}(1) = (-1)^m` for `m ≥ 1`, where `q_{V,m} = -H_m[Q_V]/V` is the polynomial
`exAH_qL L m` of the library. -/
theorem p2E_qL_at_one (L : ℕ) [NeZero L] (m : ℕ) (hm : 1 ≤ m) :
    (exAH_qL L m).eval 1 = (-1) ^ m := by
  have h := p2E_qL_aeval_zero_coupling L m hm
  have h1 : exAE_y 0 = 1 := by simp [exAE_y]
  rw [h1, aeval_def, eval₂_at_one] at h
  have h2 : (((exAH_qL L m).eval 1 : ℚ) : ℝ) = (((-1 : ℚ) ^ m : ℚ) : ℝ) := by
    rw [eq_ratCast] at h
    rw [h]
    norm_num
  exact_mod_cast h2

/-- **`H_m[Q_V](1) = (-1)^{m-1} V`** for `m ≥ 1` (`05`, lines 200-201), where
`H_m[Q_V] = [t^m] t ∂_t Q_V / Q_V ∈ ℤ[y]` (the quotient is computed in `(ℤ[y])⟦t⟧`). -/
theorem p2E_H_at_one (L : ℕ) [NeZero L] (m : ℕ) (hm : 1 ≤ m) :
    (PowerSeries.coeff m
      (((X * derivative (exAH_Q L) : (ℤ[X])[X]) : PowerSeries ℤ[X]) *
        PowerSeries.invOfUnit ((exAH_Q L : (ℤ[X])[X]) : PowerSeries ℤ[X]) 1)).eval 1 =
      (-1) ^ (m - 1) * (L : ℤ) ^ 3 := by
  have h := p2E_qL_at_one L m hm
  have hL0 : (L : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  rw [exAH_qL, eval_neg, eval_smul, eval_map, eval₂_at_one, smul_eq_mul] at h
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h2 : ((((PowerSeries.coeff (k + 1)
      (((X * derivative (exAH_Q L) : (ℤ[X])[X]) : PowerSeries ℤ[X]) *
        PowerSeries.invOfUnit ((exAH_Q L : (ℤ[X])[X]) : PowerSeries ℤ[X]) 1)).eval 1 : ℤ)) : ℚ) =
      (((-1) ^ k * (L : ℤ) ^ 3 : ℤ) : ℚ) := by
    have h3 : ∀ a : ℚ, -(((L : ℚ) ^ 3)⁻¹ * a) = (-1) ^ (k + 1) → a = (-1) ^ k * (L : ℚ) ^ 3 := by
      intro a ha
      have h5 : ((L : ℚ) ^ 3)⁻¹ * a = -(-1) ^ (k + 1) := by linarith
      have h6 : a = (L : ℚ) ^ 3 * (((L : ℚ) ^ 3)⁻¹ * a) := by
        rw [← mul_assoc, mul_inv_cancel₀ hL0, one_mul]
      rw [h6, h5, pow_succ]
      ring
    rw [eq_intCast] at h
    have h4 := h3 _ h
    rw [h4]
    simp
  rw [Nat.add_sub_cancel]
  exact_mod_cast h2

/-- **The bracket of (eq:fourier-moment) vanishes at `y = 1`, `ρ = 1`** (`05`, lines 202-206):
`binom(2n, n) + 2 Σ_{m=1}^n (-1)^m binom(2n, n+m) = (-1)^n (1 - 1)^{2n} = 0` for `n ≥ 1`. -/
theorem p2E_bracket_at_one (n : ℕ) (hn : 1 ≤ n) :
    (Nat.centralBinom n : ℤ) +
      2 * ∑ m ∈ Finset.Icc 1 n, (-1) ^ m * (Nat.choose (2 * n) (n + m) : ℤ) = 0 := by
  have h := exAH_torus_moment_qL 1 0 le_rfl n
  rw [← p2E_mom_eq_integral, p2E_mom_zero_coupling 1 n hn, mul_zero] at h
  have h2 : ∑ m ∈ Finset.Icc 1 n,
      (Nat.choose (2 * n) (n + m) : ℝ) * aeval (exAE_y 0) (exAH_qL 1 m) =
      ∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * (Nat.choose (2 * n) (n + m) : ℝ) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [p2E_qL_aeval_zero_coupling 1 m (Finset.mem_Icc.1 hm).1, mul_comm]
  rw [h2] at h
  have h3 : (((Nat.centralBinom n : ℤ) +
      2 * ∑ m ∈ Finset.Icc 1 n, (-1) ^ m * (Nat.choose (2 * n) (n + m) : ℤ) : ℤ) : ℝ) = 0 := by
    push_cast
    linarith
  exact_mod_cast h3

/-- **The paper's defining expression of `m_{V,n}(y)`** ((eq:fourier-moment) at `ρ = 1`): for
`K ≥ 0`, every `L` and every `n`,
`m_{V,n}(y) = 4^{-n} [binom(2n, n) + 2 Σ_{m=1}^n binom(2n, n+m) q_{V,m}(y)]` with
`q_{V,m} = -H_m[Q_V]/V`. -/
theorem p2E_mom_bracket (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    p2E_mom L K n = (1 / 4 ^ n) * ((Nat.centralBinom n : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 n,
      (Nat.choose (2 * n) (n + m) : ℝ) * aeval (exAE_y K) (exAH_qL L m)) := by
  have h := exAH_torus_moment_qL L K hK n
  rw [← p2E_mom_eq_integral] at h
  rw [← h]
  field_simp

end

end Ising3D
