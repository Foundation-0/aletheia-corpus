import Ising.PaperII.Arithmetic.CyclotomicNorms.Cyclic
import Ising.PaperII.Moments.Heights.Main
import Ising.PaperII.ClosedForms.Moments.Definitions

/-!
# Stage P2H, part 1: the trace formula in `y` for the coefficients `a_{n,k}`

Section 4.4 of Paper II ("A trace formula for the expansion coefficients",
`sections/04-coefficient-reconstruction.tex`, lines 520-566) and the corresponding sentence of
the introduction (`sections/01-introduction.tex`, lines 64-66); audit entries S4.53-S4.56 and
X1.01.

* `a_{n,k} = [y^k] B_n` is the library's `exAR_arr n k`; `B_n = exAE_B n`, `C_n = exAE_C n`,
  polynomials in `y` with integer coefficients, `C_n = (1 - y)^n B_n`, `deg B_n ≤ 2n` for
  `n ≥ 1`.
* `F` is a field of characteristic zero that contains a primitive `q`-th root of unity `ζ`,
  `q = 2n + 1`. The paper's choice is `F = K_q = ℚ(ζ_q)`, Mathlib's `CyclotomicField q ℚ`; the
  statements at this field are the ones whose name ends in `_cyclotomic`.
* `F(y)` is `RatFunc F`, `y = RatFunc.X`; `δ = y ∂_y` is stage P2B's `p2B_euler F`; the subfield
  `F(y^q)` is `p2B_powField F q`; the rotation `y ↦ ζ^ℓ y` is `p2B_rot (ζ ^ ℓ)`. The trace is
  Mathlib's `Algebra.trace`.
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

/-! ### (eq:row-polynomial) and (eq:direct-coefficient) -/

/-- **(eq:row-polynomial).** `B_n(y) = Σ_{k=0}^{2n} a_{n,k} y^k` for `n ≥ 1`. -/
theorem p2H_row_polynomial (n : ℕ) (hn : 1 ≤ n) :
    exAE_B n = ∑ k ∈ Finset.range (2 * n + 1), C (exAR_arr n k) * X ^ k := by
  have h := (exAE_main_J36 n hn).2.2
  conv_lhs => rw [(exAE_B n).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h)]
  rfl

/-- **Audit S4.53, (eq:direct-coefficient).** For `n ≥ 1`,
`a_{n,k} = Σ_{j=0}^{k} binom(n+k-j-1, k-j) [y^j] C_n(y)`. The paper states it for
`0 ≤ k ≤ 2n`; it holds for every `k` (both sides vanish for `k > 2n`). -/
theorem p2H_direct_coefficient (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    exAR_arr n k = ∑ j ∈ Finset.range (k + 1),
      ((n + k - j - 1).choose (k - j) : ℤ) * (exAE_C n).coeff j := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have h1 := (exAE_main_J36 (d + 1) hn).2.1
  have h2 := PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℤ d
  have h3 : ((exAE_B (d + 1) : ℤ[X]) : PowerSeries ℤ) =
      ((exAE_C (d + 1) : ℤ[X]) : PowerSeries ℤ) *
        PowerSeries.mk fun m ↦ (Nat.choose (d + m) d : ℤ) := by
    rw [h1, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X]
    linear_combination (-(exAE_B (d + 1) : PowerSeries ℤ)) * h2
  rw [exAR_arr, ← Polynomial.coeff_coe, h3, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [Polynomial.coeff_coe, PowerSeries.coeff_mk, mul_comm]
  congr 2
  rw [show d + 1 + k - j - 1 = d + (k - j) by omega]
  exact Nat.choose_symm_add

/-! ### The cyclic extension `K_q(y)/K_q(y^q)` -/

/-- **Audit S4.54.** Let `F` be a field of characteristic zero with a primitive `q`-th root of
unity `ζ`, `q = 2n + 1`, and `δ = y ∂_y` on `F(y)`. Then `y` solves `δY = Y`; `F(y)/F(y^q)` is a
Picard–Vessiot extension for this equation; `y` satisfies `X^q - y^q = 0` over the base, and the
degree is `q`; the `q` rotations `y ↦ ζ^ℓ y` fix `F(y^q)` pointwise and commute with `δ`; they
are the full differential Galois group (which is also the full Galois group), cyclic of order
`q`; and the constants of both fields are `F`. -/
theorem p2H_rotation_extension {F : Type*} [Field F] [CharZero F] (n : ℕ) {ζ : F}
    (hζ : IsPrimitiveRoot ζ (2 * n + 1)) :
    p2B_euler F RatFunc.X = RatFunc.X ∧
    p2PV_IsPicardVessiot (p2B_powField F (2 * n + 1)) (fun _ : Unit ↦ p2B_euler F)
      (fun _ : Unit ↦ (1 : Matrix Unit Unit (p2B_powField F (2 * n + 1)))) ∧
    aeval (RatFunc.X : RatFunc F) (X ^ (2 * n + 1) -
      C (IntermediateField.AdjoinSimple.gen F ((RatFunc.X : RatFunc F) ^ (2 * n + 1))) :
        (p2B_powField F (2 * n + 1))[X]) = 0 ∧
    Module.finrank (p2B_powField F (2 * n + 1)) (RatFunc F) = 2 * n + 1 ∧
    (∀ ℓ : ℕ, (∀ x : p2B_powField F (2 * n + 1), p2B_rot (ζ ^ ℓ) (x : RatFunc F) = x) ∧
      ∀ f : RatFunc F, p2B_euler F (p2B_rot (ζ ^ ℓ) f) = p2B_rot (ζ ^ ℓ) (p2B_euler F f)) ∧
    p2PV_dGal (p2B_powField F (2 * n + 1)) (fun _ : Unit ↦ p2B_euler F) = ⊤ ∧
    (∀ τ ∈ p2PV_dGal (p2B_powField F (2 * n + 1)) (fun _ : Unit ↦ p2B_euler F),
      ∃! ℓ : ℕ, ℓ < 2 * n + 1 ∧ ∀ f : RatFunc F, τ f = p2B_rot (ζ ^ ℓ) f) ∧
    IsCyclic (p2PV_dGal (p2B_powField F (2 * n + 1)) (fun _ : Unit ↦ p2B_euler F)) ∧
    Nat.card (p2PV_dGal (p2B_powField F (2 * n + 1)) (fun _ : Unit ↦ p2B_euler F)) =
      2 * n + 1 ∧
    p2PV_constants (fun _ : Unit ↦ p2B_euler F) = (algebraMap F (RatFunc F)).fieldRange ∧
    ∀ x : p2B_powField F (2 * n + 1),
      p2B_euler F (x : RatFunc F) = 0 ↔ ∃ c : F, (x : RatFunc F) = RatFunc.C c := by
  have hq : 0 < 2 * n + 1 := Nat.succ_pos _
  have hpow : ∀ ℓ : ℕ, (ζ ^ ℓ) ^ (2 * n + 1) = 1 := fun ℓ ↦ by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  refine ⟨p2B_euler_X F, p2B_cyclic_isPicardVessiot F _, p2B_cyclic_root F _,
    p2B_cyclic_finrank F _, fun ℓ ↦ ⟨p2B_rot_powField _ _ (hpow ℓ), p2B_rot_euler _⟩,
    p2B_cyclic_dGal_eq_top F _ hq, fun τ _ ↦ ?_, (p2B_cyclic_dGal hq hζ).1,
    (p2B_cyclic_dGal hq hζ).2, p2B_constants_euler F, p2B_constants_powField F _⟩
  obtain ⟨η, hη, h⟩ := p2B_cyclic_gal_rot F _ hq τ
  obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hη
  refine ⟨i, ⟨hi, h⟩, ?_⟩
  rintro ℓ ⟨hℓ, hf⟩
  have hζ0 : ∀ j : ℕ, ζ ^ j ≠ 0 := fun j ↦ pow_ne_zero j (hζ.ne_zero hq.ne')
  have h1 := (hf RatFunc.X).symm.trans (h RatFunc.X)
  rw [p2B_rot_X _ (hζ0 _), p2B_rot_X _ (hζ0 _)] at h1
  exact hζ.pow_inj hℓ hi (RatFunc.C_injective (mul_right_cancel₀ RatFunc.X_ne_zero h1))

/-- **Audit S4.54 for the paper's field `K_q = ℚ(ζ_q)`**, `q = 2n + 1`: the field contains a
primitive `q`-th root of unity; `K_q(y)/K_q(y^q)` is a Picard–Vessiot extension for `δY = Y`; for
every primitive `q`-th root of unity `ζ` its differential Galois group consists of the rotations
`y ↦ ζ^ℓ y`, `0 ≤ ℓ < q`; the group is cyclic of order `q`, and the constants are `K_q`. -/
theorem p2H_rotation_extension_cyclotomic (n : ℕ) :
    (∃ ζ : CyclotomicField (2 * n + 1) ℚ, IsPrimitiveRoot ζ (2 * n + 1)) ∧
    p2PV_IsPicardVessiot (p2B_powField (CyclotomicField (2 * n + 1) ℚ) (2 * n + 1))
      (fun _ : Unit ↦ p2B_euler (CyclotomicField (2 * n + 1) ℚ))
      (fun _ : Unit ↦ (1 : Matrix Unit Unit
        (p2B_powField (CyclotomicField (2 * n + 1) ℚ) (2 * n + 1)))) ∧
    (∀ ζ : CyclotomicField (2 * n + 1) ℚ, IsPrimitiveRoot ζ (2 * n + 1) →
      ∀ τ ∈ p2PV_dGal (p2B_powField (CyclotomicField (2 * n + 1) ℚ) (2 * n + 1))
        (fun _ : Unit ↦ p2B_euler (CyclotomicField (2 * n + 1) ℚ)),
      ∃! ℓ : ℕ, ℓ < 2 * n + 1 ∧ ∀ f : RatFunc (CyclotomicField (2 * n + 1) ℚ),
        τ f = p2B_rot (ζ ^ ℓ) f) ∧
    IsCyclic (p2PV_dGal (p2B_powField (CyclotomicField (2 * n + 1) ℚ) (2 * n + 1))
      (fun _ : Unit ↦ p2B_euler (CyclotomicField (2 * n + 1) ℚ))) ∧
    Nat.card (p2PV_dGal (p2B_powField (CyclotomicField (2 * n + 1) ℚ) (2 * n + 1))
      (fun _ : Unit ↦ p2B_euler (CyclotomicField (2 * n + 1) ℚ))) = 2 * n + 1 ∧
    p2PV_constants (fun _ : Unit ↦ p2B_euler (CyclotomicField (2 * n + 1) ℚ)) =
      (algebraMap (CyclotomicField (2 * n + 1) ℚ)
        (RatFunc (CyclotomicField (2 * n + 1) ℚ))).fieldRange := by
  have hex : ∃ ζ : CyclotomicField (2 * n + 1) ℚ, IsPrimitiveRoot ζ (2 * n + 1) := by
    have h := CyclotomicField.isCyclotomicExtension (2 * n + 1) ℚ
    exact h.exists_isPrimitiveRoot rfl (Nat.succ_ne_zero _)
  obtain ⟨ζ, hζ⟩ := hex
  have h := p2H_rotation_extension n hζ
  exact ⟨⟨ζ, hζ⟩, h.2.1, fun ζ' hζ' ↦ (p2H_rotation_extension n hζ').2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩

/-! ### The normalized trace of a monomial -/

/-- The rotation `y ↦ a y` on an integer power of `y`: `(a y)^z = a^z y^z`. -/
theorem p2H_rot_zpow {F : Type*} [Field F] (a : F) (ha : a ≠ 0) (z : ℤ) :
    p2B_rot a ((RatFunc.X : RatFunc F) ^ z) = RatFunc.C (a ^ z) * RatFunc.X ^ z := by
  rw [map_zpow₀, p2B_rot_X a ha, mul_zpow, map_zpow₀]

/-- The sum of the `z`-th powers of the `q`-th roots of unity: `Σ_{ℓ<q} ζ^{ℓ z}` is `q` for
`z = 0` and `0` for `0 < |z| < q`. -/
theorem p2H_root_sum {F : Type*} [Field F] {q : ℕ} {ζ : F} (hζ : IsPrimitiveRoot ζ q) (z : ℤ)
    (hz : |z| < q) :
    ∑ ℓ ∈ Finset.range q, ζ ^ ((ℓ : ℤ) * z) = if z = 0 then (q : F) else 0 := by
  split_ifs with h
  · simp [h]
  · have hq : q ≠ 0 := by
      rintro rfl
      exact absurd hz (by simp)
    have hζ0 : ζ ≠ 0 := hζ.ne_zero hq
    have h1 : ζ ^ z ≠ 1 := fun h1 ↦ by
      have h2 := (hζ.zpow_eq_one_iff_dvd z).1 h1
      exact h (Int.eq_zero_of_abs_lt_dvd h2 hz)
    have h2 : (ζ ^ z) ^ q = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    have h3 : ∀ ℓ : ℕ, ζ ^ ((ℓ : ℤ) * z) = (ζ ^ z) ^ ℓ := fun ℓ ↦ by
      rw [← zpow_natCast, ← zpow_mul, mul_comm]
    simp only [h3]
    have h4 := geom_sum_mul (ζ ^ z) q
    rw [h2, sub_self] at h4
    exact (mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 h1)

/-- The normalized trace of `F(y)/F(y^q)` in `F(y)`: the average over the `q` rotations. -/
theorem p2H_normalized_trace {F : Type*} [Field F] {q : ℕ} (hq : 0 < q) {ζ : F}
    (hζ : IsPrimitiveRoot ζ q) (f : RatFunc F) :
    algebraMap (p2B_powField F q) (RatFunc F) (((q : ℕ) : p2B_powField F q)⁻¹ *
        Algebra.trace (p2B_powField F q) (RatFunc F) f) =
      ((q : ℕ) : RatFunc F)⁻¹ * ∑ ℓ ∈ Finset.range q, p2B_rot (ζ ^ ℓ) f := by
  rw [map_mul, map_inv₀, map_natCast, p2B_cyclic_trace hq hζ]

/-- **Audit S4.55.** For `0 ≤ j, k ≤ 2n` and `q = 2n + 1`,
`q⁻¹ Tr_{F(y)/F(y^q)}(y^{j-k}) = (y^{j-k}/q) Σ_{ℓ<q} ζ^{ℓ(j-k)}`, which is `1` for `j = k` and
`0` for `j ≠ k`. The first equality is an identity in `F(y)`, the second in `F(y^q)`. -/
theorem p2H_trace_monomial {F : Type*} [Field F] [CharZero F] (n : ℕ) {ζ : F}
    (hζ : IsPrimitiveRoot ζ (2 * n + 1)) (j k : ℕ) (hj : j ≤ 2 * n) (hk : k ≤ 2 * n) :
    algebraMap (p2B_powField F (2 * n + 1)) (RatFunc F)
        (((2 * n + 1 : ℕ) : p2B_powField F (2 * n + 1))⁻¹ *
          Algebra.trace (p2B_powField F (2 * n + 1)) (RatFunc F)
            ((RatFunc.X : RatFunc F) ^ ((j : ℤ) - k))) =
      (RatFunc.X : RatFunc F) ^ ((j : ℤ) - k) / ((2 * n + 1 : ℕ) : RatFunc F) *
        ∑ ℓ ∈ Finset.range (2 * n + 1), RatFunc.C (ζ ^ ((ℓ : ℤ) * ((j : ℤ) - k))) ∧
    ((2 * n + 1 : ℕ) : p2B_powField F (2 * n + 1))⁻¹ *
        Algebra.trace (p2B_powField F (2 * n + 1)) (RatFunc F)
          ((RatFunc.X : RatFunc F) ^ ((j : ℤ) - k)) =
      if j = k then 1 else 0 := by
  have hq : 0 < 2 * n + 1 := Nat.succ_pos _
  have hζ0 : ∀ ℓ : ℕ, ζ ^ ℓ ≠ 0 := fun ℓ ↦ pow_ne_zero ℓ (hζ.ne_zero hq.ne')
  have h1 := p2H_normalized_trace hq hζ ((RatFunc.X : RatFunc F) ^ ((j : ℤ) - k))
  have h2 : ∀ ℓ : ℕ, p2B_rot (ζ ^ ℓ) ((RatFunc.X : RatFunc F) ^ ((j : ℤ) - k)) =
      RatFunc.C (ζ ^ ((ℓ : ℤ) * ((j : ℤ) - k))) * RatFunc.X ^ ((j : ℤ) - k) := fun ℓ ↦ by
    rw [p2H_rot_zpow _ (hζ0 ℓ), zpow_mul, zpow_natCast]
  simp only [h2] at h1
  rw [← Finset.sum_mul] at h1
  have h3 : algebraMap (p2B_powField F (2 * n + 1)) (RatFunc F)
        (((2 * n + 1 : ℕ) : p2B_powField F (2 * n + 1))⁻¹ *
          Algebra.trace (p2B_powField F (2 * n + 1)) (RatFunc F)
            ((RatFunc.X : RatFunc F) ^ ((j : ℤ) - k))) =
      (RatFunc.X : RatFunc F) ^ ((j : ℤ) - k) / ((2 * n + 1 : ℕ) : RatFunc F) *
        ∑ ℓ ∈ Finset.range (2 * n + 1), RatFunc.C (ζ ^ ((ℓ : ℤ) * ((j : ℤ) - k))) := by
    rw [h1]
    ring
  refine ⟨h3, ?_⟩
  apply (algebraMap (p2B_powField F (2 * n + 1)) (RatFunc F)).injective
  have hz : |(j : ℤ) - k| < (2 * n + 1 : ℕ) := by
    rw [abs_lt]
    push_cast
    constructor <;> omega
  have hq0 : ((2 * n + 1 : ℕ) : RatFunc F) ≠ 0 := by
    rw [← map_natCast (RatFunc.C : F →+* RatFunc F)]
    exact (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hq.ne')
  rw [h3, ← map_sum, p2H_root_sum hζ _ hz]
  by_cases hjk : j = k
  · subst hjk
    simp only [sub_self, ↓reduceIte, zpow_zero, map_one, map_natCast]
    field_simp
  · have h4 : (j : ℤ) - k ≠ 0 := by omega
    simp only [h4, hjk, ↓reduceIte, map_zero, mul_zero]

/-! ### The averaging formula and (eq:coefficients) -/

/-- **Audit X1.01** (`01`, lines 64-66). For `n ≥ 1` and `0 ≤ k ≤ 2n`, averaging `y^{-k} B_n(y)`
over the `2n + 1` rotations `y ↦ ζ^ℓ y` (they fix `y^{2n+1}`) gives the constant `a_{n,k}`. -/
theorem p2H_average_rotations {F : Type*} [Field F] [CharZero F] (n : ℕ) (hn : 1 ≤ n) {ζ : F}
    (hζ : IsPrimitiveRoot ζ (2 * n + 1)) (k : ℕ) (hk : k ≤ 2 * n) :
    (∀ ℓ : ℕ, p2B_rot (ζ ^ ℓ) ((RatFunc.X : RatFunc F) ^ (2 * n + 1)) =
      RatFunc.X ^ (2 * n + 1)) ∧
    (((2 * n + 1 : ℕ) : RatFunc F))⁻¹ * ∑ ℓ ∈ Finset.range (2 * n + 1),
        p2B_rot (ζ ^ ℓ) ((RatFunc.X : RatFunc F) ^ (-(k : ℤ)) *
          algebraMap F[X] (RatFunc F) ((exAE_B n).map (Int.castRingHom F))) =
      RatFunc.C ((exAR_arr n k : ℤ) : F) := by
  have hq : 0 < 2 * n + 1 := Nat.succ_pos _
  have hζ0 : ∀ ℓ : ℕ, ζ ^ ℓ ≠ 0 := fun ℓ ↦ pow_ne_zero ℓ (hζ.ne_zero hq.ne')
  refine ⟨fun ℓ ↦ p2B_rot_X_pow _ _ ?_, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hB : (RatFunc.X : RatFunc F) ^ (-(k : ℤ)) *
      algebraMap F[X] (RatFunc F) ((exAE_B n).map (Int.castRingHom F)) =
      ∑ j ∈ Finset.range (2 * n + 1),
        RatFunc.C ((exAR_arr n j : ℤ) : F) * RatFunc.X ^ ((j : ℤ) - k) := by
    rw [p2H_row_polynomial n hn, Polynomial.map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, map_mul,
      map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, sub_eq_neg_add,
      zpow_add₀ RatFunc.X_ne_zero, zpow_natCast]
    simp only [eq_intCast]
    ring
  have hrC : ∀ (ℓ : ℕ) (c : F), p2B_rot (ζ ^ ℓ) (RatFunc.C c) = RatFunc.C c := fun ℓ c ↦ by
    rw [← RatFunc.algebraMap_eq_C]
    exact (p2B_rot (ζ ^ ℓ)).commutes c
  have hq0 : ((2 * n + 1 : ℕ) : RatFunc F) ≠ 0 := by
    rw [← map_natCast (RatFunc.C : F →+* RatFunc F)]
    exact (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hq.ne')
  rw [hB]
  simp only [map_sum, map_mul, hrC]
  rw [Finset.sum_comm]
  have hj : ∀ j ∈ Finset.range (2 * n + 1), ∑ ℓ ∈ Finset.range (2 * n + 1),
      RatFunc.C ((exAR_arr n j : ℤ) : F) *
        p2B_rot (ζ ^ ℓ) ((RatFunc.X : RatFunc F) ^ ((j : ℤ) - k)) =
      if j = k then ((2 * n + 1 : ℕ) : RatFunc F) * RatFunc.C ((exAR_arr n k : ℤ) : F) else 0 := by
    intro j hj
    have hj' : j ≤ 2 * n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h2 := (p2H_trace_monomial n hζ j k hj' hk).2
    have h3 := p2H_normalized_trace hq hζ ((RatFunc.X : RatFunc F) ^ ((j : ℤ) - k))
    rw [h2] at h3
    rw [← Finset.mul_sum]
    by_cases hjk : j = k
    · simp only [hjk, ↓reduceIte, map_one] at h3 ⊢
      have h4 := congrArg (fun x ↦ ((2 * n + 1 : ℕ) : RatFunc F) * x) h3
      simp only [mul_one, mul_inv_cancel_left₀ hq0] at h4
      rw [← h4, mul_comm]
    · simp only [hjk, ↓reduceIte, map_zero] at h3 ⊢
      rw [(mul_eq_zero.1 h3.symm).resolve_left (inv_ne_zero hq0), mul_zero]
  rw [Finset.sum_congr rfl hj, Finset.sum_ite_eq' (Finset.range (2 * n + 1)) k]
  simp only [Finset.mem_range, Nat.lt_succ_of_le hk, ↓reduceIte, inv_mul_cancel_left₀ hq0]

/-- **Audit S4.56, (eq:coefficients).** For `n ≥ 1`, `0 ≤ k ≤ 2n` and `q = 2n + 1`,
`a_{n,k} = q⁻¹ Tr_{F(y)/F(y^q)}(C_n(y)/(y^k (1 - y)^n))`, an identity in the base field
`F(y^q)`. -/
theorem p2H_coefficients {F : Type*} [Field F] [CharZero F] (n : ℕ) (hn : 1 ≤ n) {ζ : F}
    (hζ : IsPrimitiveRoot ζ (2 * n + 1)) (k : ℕ) (hk : k ≤ 2 * n) :
    ((exAR_arr n k : ℤ) : p2B_powField F (2 * n + 1)) =
      ((2 * n + 1 : ℕ) : p2B_powField F (2 * n + 1))⁻¹ *
        Algebra.trace (p2B_powField F (2 * n + 1)) (RatFunc F)
          (algebraMap F[X] (RatFunc F) ((exAE_C n).map (Int.castRingHom F)) /
            (RatFunc.X ^ k * (1 - RatFunc.X) ^ n)) := by
  have hq : 0 < 2 * n + 1 := Nat.succ_pos _
  apply (algebraMap (p2B_powField F (2 * n + 1)) (RatFunc F)).injective
  have h1 : (1 - RatFunc.X : RatFunc F) ≠ 0 := p2B_one_sub_X_ne_zero F
  have h2 : algebraMap F[X] (RatFunc F) ((exAE_C n).map (Int.castRingHom F)) /
      (RatFunc.X ^ k * (1 - RatFunc.X) ^ n) = (RatFunc.X : RatFunc F) ^ (-(k : ℤ)) *
        algebraMap F[X] (RatFunc F) ((exAE_B n).map (Int.castRingHom F)) := by
    rw [(exAE_main_J36 n hn).2.1, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_X, map_mul, map_pow, map_sub, map_one,
      RatFunc.algebraMap_X, zpow_neg, zpow_natCast]
    have h3 : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.X_ne_zero
    field_simp
  rw [h2, p2H_normalized_trace hq hζ, (p2H_average_rotations n hn hζ k hk).2, map_intCast,
    map_intCast]

/-- **(eq:coefficients) for the paper's field `K_q = ℚ(ζ_q)`**, `q = 2n + 1`:
`a_{n,k} = q⁻¹ Tr_{K_q(y)/K_q(y^q)}(C_n(y)/(y^k (1 - y)^n))` for `0 ≤ k ≤ 2n`. -/
theorem p2H_coefficients_cyclotomic (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ 2 * n) :
    ((exAR_arr n k : ℤ) : p2B_powField (CyclotomicField (2 * n + 1) ℚ) (2 * n + 1)) =
      ((2 * n + 1 : ℕ) : p2B_powField (CyclotomicField (2 * n + 1) ℚ) (2 * n + 1))⁻¹ *
        Algebra.trace (p2B_powField (CyclotomicField (2 * n + 1) ℚ) (2 * n + 1))
          (RatFunc (CyclotomicField (2 * n + 1) ℚ))
          (algebraMap (CyclotomicField (2 * n + 1) ℚ)[X] (RatFunc (CyclotomicField (2 * n + 1) ℚ))
              ((exAE_C n).map (Int.castRingHom (CyclotomicField (2 * n + 1) ℚ))) /
            (RatFunc.X ^ k * (1 - RatFunc.X) ^ n)) := by
  obtain ⟨ζ, hζ⟩ := (p2H_rotation_extension_cyclotomic n).1
  exact p2H_coefficients n hn hζ k hk

end Ising3D
