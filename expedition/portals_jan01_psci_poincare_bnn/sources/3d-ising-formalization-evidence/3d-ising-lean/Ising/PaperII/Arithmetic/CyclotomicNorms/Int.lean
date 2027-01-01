import Ising.PaperII.Arithmetic.CyclotomicNorms.Cyclo

set_option autoImplicit false

/-!
# Paper II, stage P2B: integrality, specialization, and the torus polynomial

Source: `sections/03-galois-construction.tex`, l.437-466 (the paragraphs after the proof of
`thm:cyclo`) and l.662-668 (eq:bulk-galois, the norm half), and
`sections/04-coefficient-reconstruction.tex`, l.507-517 (eq:thermal-numerator), of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`.

A polynomial `Q ∈ ℤ[t, y]` is an element of `(ℤ[X])[X]` (a polynomial in `t` with coefficients
in `ℤ[y]`, the convention of `exAH_Q`); `p2B_iota : ℤ[y] → ℚ(y) = E`.

* `p2B_cycPoly_int`, `p2B_cycPoly_int_expand`, `p2B_H_int`: for `Q ∈ ℤ[t, y]` with
  `Q(0, y) = 1`, `𝒞_m[Q] ∈ ℤ[y][t^m]` and `H_m[Q] ∈ ℤ[y]`;
* `p2B_eval_H`, `p2B_eval_normPoly`, `p2B_eval_cyclo`, `p2B_eval_rotProd`: evaluation at an
  integer `M` commutes with the product and with the coefficient extraction,
  `H_m[Q](M) = [t^m] 𝒞_m[Q](t, M) = [t^m] ∏_{j<m} Q(ζ_m^j t, M)`;
* `p2B_truncated_product_paper`: the truncated product formula for `Q ∈ E[t]`, `ζ_m ∈ Ē`;
* `p2B_QV_coeff_zero`, `p2B_cyclo_QV`, `p2B_cyclo_QV_int`: the formula for `Q = Q_V` (the
  library's torus polynomial `exAH_Q L`), for every `m ≥ 1` (also if `7 ∣ m`, and if `m > V`);
* `p2B_bulk_galois_norm`, `p2B_bulk_galois_norm_int` (eq:bulk-galois, norm half):
  `G_m = -V⁻¹ [t^m] 𝒞_m[Q_V]` on one cube of side `L > 2N`, `1 ≤ m ≤ N`, the division by `V`
  being exact in `ℤ[y]`;
* `p2B_thermal_numerator` (eq:thermal-numerator).
-/

open Polynomial

namespace Ising3D

/-! ### Integrality -/

/-- The inclusion `ℤ[y] → ℚ(y)` is injective. -/
theorem p2B_iota_injective : Function.Injective p2B_iota := by
  intro a b h
  simp only [p2B_iota, RingHom.comp_apply, coe_mapRingHom] at h
  exact Polynomial.map_injective _ (RingHom.injective_int _) (RatFunc.algebraMap_injective ℚ h)

/-- **`𝒞_m[Q] ∈ ℤ[y][t]` for `Q ∈ ℤ[t, y]`.** The polynomial `𝒞_m[Q]`, formed over `E = ℚ(y)`
by the cyclotomic norms, is the image of `p2B_normPoly Q m ∈ ℤ[y][t]`. -/
theorem p2B_cycPoly_int (Q : (ℤ[X])[X]) (m : ℕ) (hm : 1 ≤ m) :
    p2B_cycPoly (RatFunc ℚ) (Q.map p2B_iota) m = (p2B_normPoly Q m).map p2B_iota := by
  rw [p2B_cycPoly_eq_normPoly _ m hm
    fun d hd ↦ p2B_cyclotomic_irreducible d (Nat.pos_of_mem_divisors hd),
    p2B_normPoly_map _ Q m hm]

/-- **`𝒞_m[Q](t, y) ∈ ℤ[y][t^m]`** for `Q ∈ ℤ[t, y]` with `Q(0, y) = 1` (first half of the
display after the truncated product). -/
theorem p2B_cycPoly_int_expand (Q : (ℤ[X])[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ P : (ℤ[X])[X],
      p2B_cycPoly (RatFunc ℚ) (Q.map p2B_iota) m = (expand ℤ[X] m P).map p2B_iota := by
  obtain ⟨P, hP⟩ := p2B_normPoly_expand Q hQ m hm
  exact ⟨P, by rw [p2B_cycPoly_int Q m hm, hP]⟩

/-- **`H_m[Q](y) ∈ ℤ[y]`** for `Q ∈ ℤ[t, y]` with `Q(0, y) = 1` (second half of the same
display): `H_m` of the image of `Q` in `E[t]` is the image of `H_m[Q]`, computed in `ℤ[y]`. -/
theorem p2B_H_int (Q : (ℤ[X])[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) :
    p2B_H (Q.map p2B_iota) m = p2B_iota (p2B_H Q m) := by
  exact p2B_H_map p2B_iota Q hQ m

/-- The boxed identity of (eq:cyclo) in `ℤ[y]` ("the polynomial identity holds before any
specialization of `y`"): `H_m[Q] = [t^m] 𝒞_m[Q]` for `Q ∈ ℤ[t, y]`, `Q(0, y) = 1`. -/
theorem p2B_cyclo_int (Q : (ℤ[X])[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 1 ≤ m) :
    (p2B_normPoly Q m).coeff m = p2B_H Q m := by
  exact p2B_normPoly_coeff Q hQ m hm

/-! ### Specialization of `y` -/

/-- Evaluation at an integer `M` commutes with the coefficient extraction:
`H_m[Q](M) = H_m[Q(·, M)]`. -/
theorem p2B_eval_H (Q : (ℤ[X])[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (M : ℤ) :
    (p2B_H Q m).eval M = p2B_H (Q.map (evalRingHom M)) m := by
  exact (p2B_H_map (evalRingHom M) Q hQ m).symm

/-- Evaluation at an integer `M` commutes with the product: `𝒞_m[Q](t, M) = 𝒞_m[Q(·, M)](t)`. -/
theorem p2B_eval_normPoly (Q : (ℤ[X])[X]) (m : ℕ) (hm : 1 ≤ m) (M : ℤ) :
    (p2B_normPoly Q m).map (evalRingHom M) = p2B_normPoly (Q.map (evalRingHom M)) m := by
  exact p2B_normPoly_map (evalRingHom M) Q m hm

/-- **`H_m[Q](M) = [t^m] 𝒞_m[Q](t, M)`** for `Q ∈ ℤ[t, y]`, `Q(0, y) = 1`, and every integer
`M` (first equality of the last display of §3.2). -/
theorem p2B_eval_cyclo (Q : (ℤ[X])[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 1 ≤ m) (M : ℤ) :
    (p2B_H Q m).eval M = ((p2B_normPoly Q m).map (evalRingHom M)).coeff m := by
  rw [coeff_map, p2B_normPoly_coeff Q hQ m hm]
  rfl

/-- **`[t^m] 𝒞_m[Q](t, M) = [t^m] ∏_{j<m} Q(ζ_m^j t, M)`** (second equality of the last display
of §3.2): in a field `F` of characteristic zero with a primitive `m`-th root of unity `ζ_m`,
`𝒞_m[Q](t, M) = ∏_{j<m} Q(ζ_m^j t, M)`, and its coefficient of `t^m` is `H_m[Q](M)`. -/
theorem p2B_eval_rotProd (Q : (ℤ[X])[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 1 ≤ m) (M : ℤ)
    {F : Type*} [Field F] [CharZero F] {ζ : F} (hζ : IsPrimitiveRoot ζ m) :
    ((p2B_normPoly Q m).map (evalRingHom M)).map (Int.castRingHom F) =
        p2B_rotProd ((Q.map (evalRingHom M)).map (Int.castRingHom F)) ζ m ∧
      (((p2B_H Q m).eval M : ℤ) : F) =
        (p2B_rotProd ((Q.map (evalRingHom M)).map (Int.castRingHom F)) ζ m).coeff m := by
  have h1 : ((p2B_normPoly Q m).map (evalRingHom M)).map (Int.castRingHom F) =
      p2B_rotProd ((Q.map (evalRingHom M)).map (Int.castRingHom F)) ζ m := by
    rw [p2B_normPoly_map _ Q m hm, p2B_normPoly_map _ _ m hm,
      p2B_normPoly_eq_rotProd _ m hm hζ]
  refine ⟨h1, ?_⟩
  rw [← h1, coeff_map, coeff_map, p2B_normPoly_coeff Q hQ m hm]
  simp

/-- **Truncated product formula for `Q ∈ E[t]`** (display after the proof of `thm:cyclo`): with
`ζ_m` a primitive `m`-th root of unity in an extension field `C` of `E = ℚ(y)` (for instance an
algebraic closure), `H_m[Q] = [t^m] ∏_{j<m} (Σ_{s=0}^{m} Q_s ζ_m^{js} t^s)`. -/
theorem p2B_truncated_product_paper (Q : (RatFunc ℚ)[X]) (hQ : Q.coeff 0 = 1) (m : ℕ)
    (hm : 1 ≤ m) {C : Type*} [Field C] [Algebra (RatFunc ℚ) C] {ζ : C}
    (hζ : IsPrimitiveRoot ζ m) :
    algebraMap (RatFunc ℚ) C (p2B_H Q m) = (∏ j ∈ Finset.range m,
      ∑ s ∈ Finset.range (m + 1),
        Polynomial.C (algebraMap (RatFunc ℚ) C (Q.coeff s) * ζ ^ (j * s)) * X ^ s).coeff m := by
  have hchar : CharZero C :=
    charZero_of_injective_algebraMap (algebraMap (RatFunc ℚ) C).injective
  have hQ' : (Q.map (algebraMap (RatFunc ℚ) C)).coeff 0 = 1 := by
    rw [coeff_map, hQ, map_one]
  have h := p2B_truncated_product (Q.map (algebraMap (RatFunc ℚ) C)) hQ' m hm hζ
  rw [p2B_H_map _ Q hQ] at h
  rw [h]
  simp only [coeff_map]

/-! ### The torus polynomial `Q_V` -/

/-- `Q_V(0, y) = 1` in `E[t]`. -/
theorem p2B_QV_coeff_zero (L : ℕ) [NeZero L] : (p2B_QV L).coeff 0 = 1 := by
  rw [p2B_QV, coeff_map, exAH_Q_coeff_zero, map_one]

/-- **The norm formula for `Q = Q_V`**, for every `m ≥ 1`: no relation between `m` and `V` is
needed ("it also applies when `m > V`"), and `7 ∣ m` is allowed ("the argument applies even if
`7 ∣ m`"). -/
theorem p2B_cyclo_QV (L : ℕ) [NeZero L] (m : ℕ) (hm : 1 ≤ m) :
    (p2B_cycPoly (RatFunc ℚ) (p2B_QV L) m).coeff m = p2B_H (p2B_QV L) m := by
  exact p2B_cyclo_paper (p2B_QV L) (p2B_QV_coeff_zero L) m hm

/-- The norm formula for `Q_V` in `ℤ[y]`: `H_m[Q_V] = [t^m] 𝒞_m[Q_V]` with
`𝒞_m[Q_V] ∈ ℤ[y][t]`, for every `m ≥ 1`. -/
theorem p2B_cyclo_QV_int (L : ℕ) [NeZero L] (m : ℕ) (hm : 1 ≤ m) :
    (p2B_normPoly (exAH_Q L) m).coeff m = p2B_H (exAH_Q L) m ∧
      p2B_cycPoly (RatFunc ℚ) (p2B_QV L) m = (p2B_normPoly (exAH_Q L) m).map p2B_iota := by
  exact ⟨p2B_normPoly_coeff (exAH_Q L) (exAH_Q_coeff_zero L) m hm,
    p2B_cycPoly_int (exAH_Q L) m hm⟩

/-- **(eq:bulk-galois), norm half, in `ℤ[y]`.** On one periodic cube of side `L > 2N`, for
`1 ≤ m ≤ N`: `[t^m] 𝒞_m[Q_V] = -V G_m`, so "the division by `V` is exact in `ℤ[y]`"; `G_m` is
the library's `exAE_q m`. -/
theorem p2B_bulk_galois_norm_int (L : ℕ) [NeZero L] (N m : ℕ) (hL : 2 * N < L) (hm : 1 ≤ m)
    (hmN : m ≤ N) :
    (p2B_normPoly (exAH_Q L) m).coeff m = -((L : ℤ[X]) ^ 3 * exAE_q m) := by
  rw [p2B_normPoly_coeff (exAH_Q L) (exAH_Q_coeff_zero L) m hm]
  exact p2B_H_torus L m hm (by omega)

/-- **(eq:bulk-galois), norm half.** On one periodic cube of side `L > 2N`, for `1 ≤ m ≤ N`:
`G_m(y) = -V⁻¹ [t^m] 𝒞_m[Q_V](t, y) = -V⁻¹ [t^m] ∏_{d ∣ m} Nm_{E(t)(ζ_d)/E(t)} Q_V(ζ_d t, y)`,
`V = L³`, in `E = ℚ(y)`. -/
theorem p2B_bulk_galois_norm (L : ℕ) [NeZero L] (N m : ℕ) (hL : 2 * N < L) (hm : 1 ≤ m)
    (hmN : m ≤ N) :
    p2B_iota (exAE_q m) =
      -(((L : RatFunc ℚ) ^ 3)⁻¹ * (p2B_cycPoly (RatFunc ℚ) (p2B_QV L) m).coeff m) := by
  have hL0 : (L : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h1 : (p2B_cycPoly (RatFunc ℚ) (p2B_QV L) m).coeff m =
      p2B_iota (-((L : ℤ[X]) ^ 3 * exAE_q m)) := by
    rw [p2B_QV, p2B_cycPoly_int _ m hm, coeff_map, p2B_bulk_galois_norm_int L N m hL hm hmN]
  rw [h1, map_neg, map_mul, map_pow, map_natCast, mul_neg, neg_neg, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 3 hL0), one_mul]

/-- **(eq:thermal-numerator).** For `n ≥ 1` and one periodic cube of side `L > 2n`:
`C_n(y) = ½ binom(2n, n) - V⁻¹ Σ_{m=1}^{n} binom(2n, n+m) [t^m] 𝒞_m[Q_V](t, y)` in `E = ℚ(y)`,
`C_n` being the library's `exAE_C n`. -/
theorem p2B_thermal_numerator (L : ℕ) [NeZero L] (n : ℕ) (hn : 1 ≤ n) (hL : 2 * n < L) :
    p2B_iota (exAE_C n) = ((Nat.choose (2 * n) n : ℕ) : RatFunc ℚ) / 2 -
      ((L : RatFunc ℚ) ^ 3)⁻¹ * ∑ m ∈ Finset.Icc 1 n,
        ((Nat.choose (2 * n) (n + m) : ℕ) : RatFunc ℚ) *
          (p2B_cycPoly (RatFunc ℚ) (p2B_QV L) m).coeff m := by
  have hiotaC : ∀ k : ℤ, p2B_iota (C k) = (k : RatFunc ℚ) := by
    intro k
    simp [p2B_iota]
  have hcb : ((Nat.centralBinom n / 2 : ℕ) : RatFunc ℚ) =
      ((Nat.choose (2 * n) n : ℕ) : RatFunc ℚ) / 2 := by
    obtain ⟨k, hk⟩ := Nat.two_dvd_centralBinom_of_one_le hn
    rw [← Nat.centralBinom_eq_two_mul_choose, hk, Nat.mul_div_cancel_left k (by norm_num)]
    push_cast
    ring
  rw [exAE_C, map_add, map_sum, hiotaC, Int.cast_natCast, hcb, sub_eq_add_neg]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [map_mul, hiotaC, Int.cast_natCast, p2B_bulk_galois_norm L n m hL hm.1 hm.2]
  ring

end Ising3D
