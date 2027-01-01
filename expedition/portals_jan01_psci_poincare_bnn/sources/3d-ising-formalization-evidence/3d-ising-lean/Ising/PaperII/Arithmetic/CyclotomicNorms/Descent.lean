import Ising.PaperII.Arithmetic.CyclotomicNorms.Cyclic

set_option autoImplicit false

/-!
# Paper II, stage P2B: spin reversal and the magnetic coordinates (§4.1 before `thm:fixed`)

Source: `sections/04-coefficient-reconstruction.tex`, l.19-88, and
`sections/06-magnetic-field.tex`, l.31-42 (§6.1: the field derivative `∂_h`), of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`.

The field-theoretic statements are for an arbitrary field `K` (the paper's `E = ℚ(y)`) and a
parameter `c ∈ K` (the paper's `1 - y`), with `σ = p2B_sigma K` (`t ↦ t⁻¹`),
`u = p2B_u K = (1 - t)/(1 + t)`, `s = p2B_s K = t/(1 + t)²`, `ξ = p2B_xi c = c s`,
`D = p2B_euler K = t ∂_t`, `∂_ξ = p2B_dxi c`, `∂_h = p2B_dh K = -2 t ∂_t`.

* tools: `p2B_deriv_C`, `p2B_deriv_one_add_X`, `p2B_deriv_u`, `p2B_deriv_s` (`∂_t` of the
  constants, of `1 + t`, of `u` and of `s`);
* `p2B_exponent_cut`, `p2B_QV_monic`, `p2B_sigma_algebraMap`, `p2B_reciprocity`
  (eq:reciprocity); `p2B_Q_eval_one`, `p2B_one_add_reflect`: `Q_V(t, 1) = (1 + t)^V`;
* `p2B_sigma_u`, `p2B_one_sub_u_sq`, `p2B_s_eq`, `p2B_s_expansion`: `σ(u) = -u`,
  `s = (1 - u²)/4 = t/(1 + t)²`, `s = t + O(t²)`;
* `p2B_Q_coeff_one`, `p2B_W_coeff_one`, `p2B_RV_eq_W`, `p2B_one_spin_normalization`
  (eq:one-spin-normalization);
* `p2B_xi_eq`, `p2B_adjoin_s`: `ξ = (1 - y) t/(1 + t)²`, `E(s) = E(ξ)`;
* `p2B_sigma_euler`, `p2B_sigma_euler_of_fixed`: `Dσ = -σD`;
* `p2B_dt_xi`, `p2B_dxi_xi`, `p2B_dxi_C`, `p2B_sigma_dxi`, `p2B_dxi_sigma_X`,
  `p2B_sigma_dxi_X` (eq:magnetic-derivation): `∂_ξ` and that it commutes with `σ`;
* §6.1: `p2B_dh_eq`, `p2B_sigma_dh`, `p2B_dh_xi`, `p2B_dh_u`, `p2B_dh_swap_even`,
  `p2B_dh_swap_odd`, `p2B_dh_eq_dxi`, `p2B_dh_u_mul` (eq:field-action).
-/

open Polynomial

namespace Ising3D

/-! ### Tools: derivatives of the basic functions -/

section tools

variable (K : Type*) [Field K]

/-- `∂_t` vanishes on the constants. -/
theorem p2B_deriv_C (a : K) : cubAX_abs_ratDeriv K (RatFunc.C a) = 0 := by
  rw [← RatFunc.algebraMap_eq_C, Derivation.map_algebraMap]

/-- `∂_t (1 + t) = 1`. -/
theorem p2B_deriv_one_add_X : cubAX_abs_ratDeriv K (1 + RatFunc.X) = 1 := by
  rw [map_add, Derivation.map_one_eq_zero, cubAX_abs_ratDeriv_X, zero_add]

/-- `∂_t u = -2/(1 + t)²` for `u = (1 - t)/(1 + t)`. -/
theorem p2B_deriv_u : cubAX_abs_ratDeriv K (p2B_u K) = -2 / (1 + RatFunc.X) ^ 2 := by
  have h1 := p2B_one_add_X_ne_zero K
  rw [p2B_u, Derivation.leibniz_div, map_sub, Derivation.map_one_eq_zero,
    cubAX_abs_ratDeriv_X, p2B_deriv_one_add_X]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- `∂_t s = (1 - t)/(1 + t)³` for `s = t/(1 + t)²`. -/
theorem p2B_deriv_s : cubAX_abs_ratDeriv K (p2B_s K) = (1 - RatFunc.X) / (1 + RatFunc.X) ^ 3 := by
  have h1 := p2B_one_add_X_ne_zero K
  rw [p2B_s, Derivation.leibniz_div, Derivation.leibniz_pow, cubAX_abs_ratDeriv_X,
    p2B_deriv_one_add_X]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

end tools

/-! ### Reciprocity (eq:reciprocity) and independent spins -/

/-- **`p_G(S) = 3|S| - e_G(S) = ½|∂_G S| = p_G(Λ_L \ S)`** on the torus (first display of §4.1):
twice the exponent of `y` is the number of bonds joining `S` to its complement, and `S` and its
complement have the same exponent. -/
theorem p2B_exponent_cut (L : ℕ) [NeZero L] (S : Finset (InfraSite L)) :
    2 * (3 * S.card - (exAH_torusBonds L S).card) =
        ((Finset.univ : Finset (InfraSite L × Fin 3)).filter fun b ↦
          ¬(b.1 ∈ S ↔ b.1 + infraUnit L b.2 ∈ S)).card ∧
      3 * (Finset.univ \ S).card - (exAH_torusBonds L (Finset.univ \ S)).card =
        3 * S.card - (exAH_torusBonds L S).card := by
  have h := exAH_cut_card L S
  exact ⟨by omega, exAH_pt_exponent_compl L S⟩

/-- **"`Q_V` is monic of degree `V` in `t` and has constant term one"**, in `E[t]`. -/
theorem p2B_QV_monic (L : ℕ) [NeZero L] :
    (p2B_QV L).Monic ∧ (p2B_QV L).natDegree = L ^ 3 ∧ (p2B_QV L).coeff 0 = 1 := by
  refine ⟨(exAH_Q_monic L).map p2B_iota, ?_, ?_⟩
  · rw [p2B_QV, (exAH_Q_monic L).natDegree_map, exAH_Q_natDegree]
  · rw [p2B_QV, coeff_map, exAH_Q_coeff_zero, map_one]

section field

variable {K : Type*} [Field K]

/-- The action of `σ` on a polynomial of degree at most `N`: `P(t⁻¹) t^N` is the reflected
polynomial. -/
theorem p2B_sigma_algebraMap (P : K[X]) (N : ℕ) (hdeg : P.natDegree ≤ N) :
    p2B_sigma K (algebraMap K[X] (RatFunc K) P) * RatFunc.X ^ N =
      algebraMap K[X] (RatFunc K) (P.reflect N) := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  let _ : Invertible (RatFunc.X : RatFunc K)⁻¹ := invertibleOfNonzero (inv_ne_zero hX)
  have h := eval₂_reflect_mul_pow (algebraMap K (RatFunc K)) (RatFunc.X : RatFunc K)⁻¹ N P hdeg
  rw [invOf_eq_inv, inv_inv] at h
  have h1 : p2B_sigma K (algebraMap K[X] (RatFunc K) P) = aeval (RatFunc.X : RatFunc K)⁻¹ P :=
    p2B_ratAut_algebraMap K _ _ _ P
  rw [h1, aeval_def, ← h, mul_assoc, ← mul_pow, inv_mul_cancel₀ hX, one_pow, mul_one,
    ← aeval_def, RatFunc.aeval_X_left_eq_algebraMap]

end field

/-- **(eq:reciprocity).** `Q_V(t, y) = t^V Q_V(t⁻¹, y)` in `E(t)`, `σ` being the substitution
`t ↦ t⁻¹`. -/
theorem p2B_reciprocity (L : ℕ) [NeZero L] :
    algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2B_QV L) =
      RatFunc.X ^ (L ^ 3) *
        p2B_sigma (RatFunc ℚ) (algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2B_QV L)) := by
  have hdeg : (p2B_QV L).natDegree ≤ L ^ 3 := by
    rw [p2B_QV]
    exact natDegree_map_le.trans (exAH_Q_natDegree L).le
  have hrefl : (p2B_QV L).reflect (L ^ 3) = p2B_QV L := by
    rw [p2B_QV, reflect_map, exAH_Q_reflect]
  have h := p2B_sigma_algebraMap (p2B_QV L) (L ^ 3) hdeg
  rw [hrefl] at h
  rw [mul_comm, h]

/-- **"For independent spins we have `Q_V(t, 1) = (1 + t)^V`."** -/
theorem p2B_Q_eval_one (L : ℕ) [NeZero L] :
    (exAH_Q L).map (evalRingHom (1 : ℤ)) = (1 + X) ^ (L ^ 3) := by
  have h := Fintype.sum_pow_mul_eq_add_pow (InfraSite L) (X : ℤ[X]) 1
  rw [exAH_pt_card_site] at h
  rw [add_comm, ← h, exAH_Q, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_monomial, coe_evalRingHom, eval_pow, eval_X, one_pow, one_pow, mul_one,
    monomial_one_right_eq_X_pow]

/-- **"This polynomial satisfies the same identity"**: `(1 + t)^N` is reciprocal of degree
`N`. -/
theorem p2B_one_add_reflect {R : Type*} [CommRing R] (N : ℕ) :
    ((1 + X : R[X]) ^ N).reflect N = (1 + X) ^ N := by
  ext k
  rw [coeff_reflect, coeff_one_add_X_pow, coeff_one_add_X_pow]
  rcases le_or_gt k N with hk | hk
  · rw [revAt_le hk, Nat.choose_symm hk]
  · rw [revAt_eq_self_of_lt hk]

/-! ### The variables `u` and `s` -/

section field

variable (K : Type*) [Field K]

/-- **`σ(u) = -u`** for `u = (1 - t)/(1 + t)`. -/
theorem p2B_sigma_u : p2B_sigma K (p2B_u K) = -p2B_u K := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have h1 := p2B_one_add_X_ne_zero K
  have h3 : (1 + (RatFunc.X : RatFunc K)⁻¹) = (1 + RatFunc.X) / RatFunc.X := by
    field_simp
    ring
  rw [p2B_u, map_div₀, map_sub, map_add, map_one, p2B_sigma_X, h3]
  field_simp
  ring

/-- `1 - u² = 4 t/(1 + t)² = 4 s`, in every characteristic. -/
theorem p2B_one_sub_u_sq : 1 - p2B_u K ^ 2 = 4 * p2B_s K := by
  have h1 := p2B_one_add_X_ne_zero K
  rw [p2B_u, p2B_s]
  field_simp
  ring

/-- **`s = (1 - u²)/4 = t/(1 + t)²`.** -/
theorem p2B_s_eq [CharZero K] :
    p2B_s K = (1 - p2B_u K ^ 2) / 4 ∧ p2B_s K = RatFunc.X / (1 + RatFunc.X) ^ 2 := by
  refine ⟨?_, rfl⟩
  rw [p2B_one_sub_u_sq]
  have h4 : (4 : RatFunc K) ≠ 0 := by norm_num
  field_simp

/-- **"`s = t + O(t²)` at `t = 0`"**: `s = t - t² (2 + t)/(1 + t)²`, the last factor being
regular at `t = 0`. -/
theorem p2B_s_expansion :
    p2B_s K = RatFunc.X - RatFunc.X ^ 2 * ((2 + RatFunc.X) / (1 + RatFunc.X) ^ 2) := by
  have h1 := p2B_one_add_X_ne_zero K
  rw [p2B_s]
  field_simp
  ring

end field

/-! ### The term of first order (eq:one-spin-normalization) -/

/-- **"`Q_V(t, y) = 1 + V t y³ + O(t²)`"**: the coefficient of `t` of the torus polynomial is
`V y³`, for `L ≥ 2` (for `L = 1` the single site is its own neighbour and the coefficient is
`1`). -/
theorem p2B_Q_coeff_one (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    (exAH_Q L).coeff 1 = C ((L : ℤ) ^ 3) * X ^ 3 := by
  have : Fact (1 < L) := ⟨hL⟩
  have hb : ∀ x : InfraSite L, exAH_torusBonds L {x} = ∅ := by
    intro x
    rw [exAH_torusBonds, Finset.filter_eq_empty_iff]
    rintro ⟨y, i⟩ hy h
    rw [Finset.mem_product, Finset.mem_singleton] at hy
    rw [Finset.mem_singleton] at h
    have hy1 : y = x := hy.1
    rw [hy1, add_eq_left] at h
    have h1 := congrFun h i
    simp [infraUnit] at h1
  have hfil : (Finset.univ.filter fun S : Finset (InfraSite L) ↦ S.card = 1) =
      Finset.univ.map ⟨_, Finset.singleton_injective⟩ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩
  rw [exAH_Q, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfil, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.card_singleton, hb, Finset.card_empty,
    Nat.sub_zero, mul_one]
  rw [Finset.sum_const, Finset.card_univ, exAH_pt_card_site, nsmul_eq_mul]
  simp

/-- The coefficient of `s` in `W_V(y, s) = Q_V(t, y)/(1 + t)^V` is `V (y³ - 1)`, for
`L ≥ 2`. -/
theorem p2B_W_coeff_one (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    (exAH_W L).coeff 1 = C ((L : ℤ) ^ 3) * (X ^ 3 - 1) := by
  obtain ⟨-, h0, hQ⟩ := exAH_W_spec L
  have hV : 2 ≤ L ^ 3 / 2 + 1 := by
    have h8 : 2 ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left hL 3
    omega
  have hzero : ∀ j ∈ Finset.range (L ^ 3 / 2 + 1), j ∉ Finset.range 2 →
      (C ((exAH_W L).coeff j) * X ^ j * (1 + X) ^ (L ^ 3 - 2 * j) : (ℤ[X])[X]).coeff 1 = 0 := by
    intro j _ hj
    have hj2 : ¬j ≤ 1 := by
      rw [Finset.mem_range] at hj
      omega
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    simp [hj2]
  have t0 : (C ((exAH_W L).coeff 0) * X ^ 0 * (1 + X) ^ (L ^ 3 - 2 * 0) : (ℤ[X])[X]).coeff 1 =
      ((L ^ 3 : ℕ) : ℤ[X]) := by
    rw [h0, pow_zero, C_1, one_mul, one_mul, coeff_one_add_X_pow]
    simp
  have t1 : (C ((exAH_W L).coeff 1) * X ^ 1 * (1 + X) ^ (L ^ 3 - 2 * 1) : (ℤ[X])[X]).coeff 1 =
      (exAH_W L).coeff 1 := by
    rw [mul_assoc, coeff_C_mul, pow_one, coeff_X_mul, coeff_one_add_X_pow]
    simp
  have h1 : (exAH_Q L).coeff 1 = (exAH_Q L).coeff 1 := rfl
  conv_rhs at h1 => rw [hQ]
  rw [p2B_Q_coeff_one L hL, finsetSum_coeff,
    ← Finset.sum_subset (Finset.range_mono hV) hzero, Finset.sum_range_succ,
    Finset.sum_range_one, t0, t1] at h1
  have h2 : (exAH_W L).coeff 1 = C ((L : ℤ) ^ 3) * X ^ 3 - ((L ^ 3 : ℕ) : ℤ[X]) := by
    rw [h1]
    ring
  rw [h2]
  simp only [Nat.cast_pow, map_pow, map_natCast]
  ring

/-- The ratio `R_V = Q_V/(1 + t)^V` is the polynomial `W_V(y, s)` of the library in
`s = t/(1 + t)²`: this is its expansion in powers of `s`. -/
theorem p2B_RV_eq_W (L : ℕ) [NeZero L] :
    p2B_RV L = aeval (p2B_s (RatFunc ℚ)) ((exAH_W L).map p2B_iota) := by
  obtain ⟨hdeg, -, hQ⟩ := exAH_W_spec L
  have h1 : (1 + RatFunc.X : RatFunc (RatFunc ℚ)) ≠ 0 := p2B_one_add_X_ne_zero _
  have hdeg' : ((exAH_W L).map p2B_iota).natDegree < L ^ 3 / 2 + 1 :=
    Nat.lt_succ_of_le (natDegree_map_le.trans hdeg)
  rw [aeval_eq_sum_range' hdeg', p2B_RV, p2B_QV, hQ, Polynomial.map_sum, map_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj2 : 2 * j ≤ L ^ 3 := by
    have hj' := Finset.mem_range.mp hj
    omega
  have hpow : (1 + RatFunc.X : RatFunc (RatFunc ℚ)) ^ (L ^ 3) =
      (1 + RatFunc.X) ^ (L ^ 3 - 2 * j) * ((1 + RatFunc.X) ^ 2) ^ j := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hpow, coeff_map, Algebra.smul_def, p2B_s, div_pow]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
    map_C, map_X, map_mul, map_pow, map_add, map_one, RatFunc.algebraMap_C,
    RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
  field_simp

/-- **(eq:one-spin-normalization).** `[s] (-V⁻¹ log (Q_V(t, y)/(1 + t)^V)) = 1 - y³`, for
`L ≥ 2`: the ratio is the polynomial `W_V(y, s)` (`p2B_RV_eq_W`), and the logarithm is the
formal logarithm of this polynomial in `s` over `ℚ[y]`. -/
theorem p2B_one_spin_normalization (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    PowerSeries.coeff 1 (-(((L : ℚ) ^ 3)⁻¹ • PowerSeries.logOf
      ((((exAH_W L).map (mapRingHom (Int.castRingHom ℚ)) : (ℚ[X])[X])) : PowerSeries ℚ[X]))) =
      1 - X ^ 3 := by
  have hQ0 : ((exAH_W L).map (mapRingHom (Int.castRingHom ℚ))).coeff 0 = 1 := by
    rw [coeff_map, (exAH_W_spec L).2.1, map_one]
  have hH : p2B_H ((exAH_W L).map (mapRingHom (Int.castRingHom ℚ))) 1 =
      ((exAH_W L).map (mapRingHom (Int.castRingHom ℚ))).coeff 1 := by
    rw [p2B_H_rec _ hQ0 1]
    simp
  have hlog := p2B_coeff_log _ hQ0 1
  rw [hH, Nat.cast_one, one_smul] at hlog
  have hL0 : ((L : ℚ) ^ 3) ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne L))
  rw [map_neg, map_rat_smul, hlog, coeff_map, p2B_W_coeff_one L hL, coe_mapRingHom,
    Polynomial.map_mul, map_C, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_one, smul_eq_C_mul, ← mul_assoc, ← C_mul]
  simp only [eq_intCast, Int.cast_pow, Int.cast_natCast]
  rw [inv_mul_cancel₀ hL0, C_1, one_mul, neg_sub]

/-! ### The variable `ξ` (eq:magnetic-coordinates) -/

section field

variable {K : Type*} [Field K]

/-- **(eq:magnetic-coordinates).** `ξ = (1 - y) s = (1 - y) t/(1 + t)²` (`c` is the paper's
`1 - y`). -/
theorem p2B_xi_eq (c : K) :
    p2B_xi c = RatFunc.C c * p2B_s K ∧
      p2B_xi c = RatFunc.C c * RatFunc.X / (1 + RatFunc.X) ^ 2 := by
  refine ⟨rfl, ?_⟩
  rw [p2B_xi, p2B_s, mul_div_assoc]

/-- **"The variables `s` and `ξ` generate the same field over `E`"** (`c ≠ 0`; for `c = 0`,
`ξ = 0` generates `E` only). -/
theorem p2B_adjoin_s (c : K) (hc : c ≠ 0) :
    IntermediateField.adjoin K {p2B_s K} = p2B_xiField c := by
  have hC : ∀ (a : K) (F : IntermediateField K (RatFunc K)), RatFunc.C a ∈ F := fun a F ↦ by
    rw [← RatFunc.algebraMap_eq_C]
    exact F.algebraMap_mem a
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h : p2B_s K = RatFunc.C c⁻¹ * p2B_xi c := by
      rw [p2B_xi, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    rw [h]
    exact mul_mem (hC _ _) (IntermediateField.mem_adjoin_simple_self K _)
  · rw [IntermediateField.adjoin_simple_le_iff, p2B_xi]
    exact mul_mem (hC _ _) (IntermediateField.mem_adjoin_simple_self K _)

/-! ### `D` and `∂_ξ` under spin reversal (eq:magnetic-derivation) -/

/-- **`Dσ = -σD`** for `D = t ∂_t`. -/
theorem p2B_sigma_euler (f : RatFunc K) :
    p2B_euler K (p2B_sigma K f) = -p2B_sigma K (p2B_euler K f) := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  rw [p2B_euler_apply, p2B_euler_apply, p2B_deriv_algEquiv, map_mul, p2B_sigma_X,
    Derivation.leibniz_inv, cubAX_abs_ratDeriv_X, smul_eq_mul]
  field_simp

/-- **"`D` takes an invariant function to one that changes sign."** -/
theorem p2B_sigma_euler_of_fixed (f : RatFunc K) (hf : p2B_sigma K f = f) :
    p2B_sigma K (p2B_euler K f) = -p2B_euler K f := by
  have h := p2B_sigma_euler f
  rw [hf] at h
  exact neg_eq_iff_eq_neg.mp h.symm

/-- **(eq:magnetic-derivation), first identity.** `∂_t ξ = (1 - y)(1 - t)/(1 + t)³`. -/
theorem p2B_dt_xi (c : K) :
    p2B_dt K (p2B_xi c) = RatFunc.C c * (1 - RatFunc.X) / (1 + RatFunc.X) ^ 3 := by
  have h1 := p2B_one_add_X_ne_zero K
  rw [p2B_dt_apply, p2B_xi, cubAX_abs_ratDeriv_mul, p2B_deriv_C, p2B_deriv_s, mul_zero,
    add_zero, mul_div_assoc]

/-- **(eq:magnetic-derivation), second identity**: the derivation
`(1 + t)³/((1 - y)(1 - t)) ∂_t` is the derivative with respect to `ξ`: `∂_ξ ξ = 1`
(`c = 1 - y ≠ 0`). -/
theorem p2B_dxi_xi (c : K) (hc : c ≠ 0) : p2B_dxi c (p2B_xi c) = 1 := by
  have h1 := p2B_one_add_X_ne_zero K
  have h2 := p2B_one_sub_X_ne_zero K
  have hC : RatFunc.C c ≠ 0 := by
    rwa [Ne, map_eq_zero]
  have h := p2B_dt_xi c
  rw [p2B_dt_apply] at h
  rw [p2B_dxi_apply, h]
  field_simp

/-- `∂_ξ` vanishes on `E` ("at fixed `y`"). -/
theorem p2B_dxi_C (c a : K) : p2B_dxi c (RatFunc.C a) = 0 := by
  rw [p2B_dxi_apply, p2B_deriv_C, mul_zero]

/-- **"This derivation commutes with `σ`."** -/
theorem p2B_sigma_dxi (c : K) (f : RatFunc K) :
    p2B_dxi c (p2B_sigma K f) = p2B_sigma K (p2B_dxi c f) := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have h1 := p2B_one_add_X_ne_zero K
  have h2 := p2B_one_sub_X_ne_zero K
  have h3 : (1 + (RatFunc.X : RatFunc K)⁻¹) = (1 + RatFunc.X) / RatFunc.X := by
    field_simp
    ring
  have h4 : (1 - (RatFunc.X : RatFunc K)⁻¹) = -(1 - RatFunc.X) / RatFunc.X := by
    field_simp
    ring
  rw [p2B_dxi_apply, p2B_dxi_apply, p2B_deriv_algEquiv, map_mul, map_div₀, map_pow, map_mul,
    map_add, map_sub, map_one, p2B_sigma_X, p2B_sigma_C, Derivation.leibniz_inv,
    cubAX_abs_ratDeriv_X, smul_eq_mul, h3, h4]
  by_cases hc : c = 0
  · simp [hc]
  · have hC : RatFunc.C c ≠ 0 := by
      rwa [Ne, map_eq_zero]
    field_simp

/-- **"`∂_ξ σ` … sends `t` to `-(1 + t)³/((1 - y) t² (1 - t))`."** -/
theorem p2B_dxi_sigma_X (c : K) :
    p2B_dxi c (p2B_sigma K RatFunc.X) =
      -(1 + RatFunc.X) ^ 3 / (RatFunc.C c * RatFunc.X ^ 2 * (1 - RatFunc.X)) := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have h1 := p2B_one_add_X_ne_zero K
  have h2 := p2B_one_sub_X_ne_zero K
  rw [p2B_dxi_apply, p2B_sigma_X, Derivation.leibniz_inv, cubAX_abs_ratDeriv_X, smul_eq_mul]
  by_cases hc : c = 0
  · simp [hc]
  · have hC : RatFunc.C c ≠ 0 := by
      rwa [Ne, map_eq_zero]
    field_simp

/-- **"`σ ∂_ξ` … sends `t` to `-(1 + t)³/((1 - y) t² (1 - t))`."** -/
theorem p2B_sigma_dxi_X (c : K) :
    p2B_sigma K (p2B_dxi c RatFunc.X) =
      -(1 + RatFunc.X) ^ 3 / (RatFunc.C c * RatFunc.X ^ 2 * (1 - RatFunc.X)) := by
  rw [← p2B_sigma_dxi, p2B_dxi_sigma_X]

/-! ### The field derivative `∂_h = -2 t ∂_t` (§6.1) -/

/-- `∂_h = -2D`. -/
theorem p2B_dh_eq (f : RatFunc K) : p2B_dh K f = -2 * p2B_euler K f := by
  rw [p2B_dh_apply, p2B_euler_apply]
  ring

/-- **"The field derivative `∂_h = -2 t ∂_t` satisfies `∂_h σ = -σ ∂_h`."** -/
theorem p2B_sigma_dh (f : RatFunc K) :
    p2B_dh K (p2B_sigma K f) = -p2B_sigma K (p2B_dh K f) := by
  rw [p2B_dh_eq, p2B_dh_eq, p2B_sigma_euler, map_mul, map_neg, map_ofNat]
  ring

/-- **"and hence maps each eigenspace into the other"**, the invariant functions. -/
theorem p2B_dh_swap_even (f : RatFunc K) (hf : p2B_sigma K f = f) :
    p2B_sigma K (p2B_dh K f) = -p2B_dh K f := by
  have h := p2B_sigma_dh f
  rw [hf] at h
  exact neg_eq_iff_eq_neg.mp h.symm

/-- **"and hence maps each eigenspace into the other"**, the functions that change sign. -/
theorem p2B_dh_swap_odd (f : RatFunc K) (hf : p2B_sigma K f = -f) :
    p2B_sigma K (p2B_dh K f) = p2B_dh K f := by
  have h := p2B_sigma_dh f
  have h1 : p2B_dh K (-f) = -p2B_dh K f := by
    rw [p2B_dh_apply, p2B_dh_apply, map_neg, mul_neg]
  rw [hf, h1, neg_inj] at h
  exact h.symm

/-- **`∂_h ξ = -2uξ`.** -/
theorem p2B_dh_xi (c : K) : p2B_dh K (p2B_xi c) = -2 * p2B_u K * p2B_xi c := by
  have h1 := p2B_one_add_X_ne_zero K
  have h := p2B_dt_xi c
  rw [p2B_dt_apply] at h
  rw [p2B_dh_apply, h, p2B_u, p2B_xi, p2B_s]
  field_simp

/-- **`∂_h u = w`**, `w = 1 - u²`. -/
theorem p2B_dh_u : p2B_dh K (p2B_u K) = 1 - p2B_u K ^ 2 := by
  have h1 := p2B_one_add_X_ne_zero K
  rw [p2B_dh_apply, p2B_deriv_u, p2B_one_sub_u_sq, p2B_s]
  field_simp
  ring

/-- **(eq:field-action), first identity.** `∂_h a = -2uξ ∂_ξ a`; the paper states it for
`a ∈ E(ξ)`, it holds for every `a ∈ E(t)` (`c = 1 - y ≠ 0`). -/
theorem p2B_dh_eq_dxi (c : K) (hc : c ≠ 0) (a : RatFunc K) :
    p2B_dh K a = -2 * p2B_u K * p2B_xi c * p2B_dxi c a := by
  have h1 := p2B_one_add_X_ne_zero K
  have h2 := p2B_one_sub_X_ne_zero K
  have hC : RatFunc.C c ≠ 0 := by
    rwa [Ne, map_eq_zero]
  rw [p2B_dh_apply, p2B_dxi_apply, p2B_u, p2B_xi, p2B_s]
  field_simp

/-- **(eq:field-action), second identity.** `∂_h (u b) = w b - 2u²ξ ∂_ξ b`, `w = 1 - u²`; the
paper states it for `b ∈ E(ξ)`, it holds for every `b ∈ E(t)` (`c = 1 - y ≠ 0`). -/
theorem p2B_dh_u_mul (c : K) (hc : c ≠ 0) (b : RatFunc K) :
    p2B_dh K (p2B_u K * b) =
      (1 - p2B_u K ^ 2) * b - 2 * p2B_u K ^ 2 * p2B_xi c * p2B_dxi c b := by
  have h3 : p2B_dh K (p2B_u K * b) = p2B_u K * p2B_dh K b + b * p2B_dh K (p2B_u K) := by
    rw [p2B_dh_apply, p2B_dh_apply, p2B_dh_apply, cubAX_abs_ratDeriv_mul]
    ring
  rw [h3, p2B_dh_u, p2B_dh_eq_dxi c hc b]
  ring

end field

end Ising3D
