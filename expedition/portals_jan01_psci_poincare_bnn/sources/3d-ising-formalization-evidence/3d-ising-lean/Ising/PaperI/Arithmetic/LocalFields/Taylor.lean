import Ising.PaperI.Arithmetic.Ramification.LocalHasse
import Ising.PaperI.Arithmetic.LocalFields.SeriesInverse

/-!
# Taylor expansions in a local uniformiser (audit LOp1, LOp3: definitions and first facts)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:local`, l.3178-3181 and
l.3207-3210. For a finite separable extension `E` of `𝕃 = 𝔽₂((w))`, `w = 1/x`, with place `P`,
valuation `v` and a uniformiser `t`, the manuscript writes `w = t^e ε(t)` and

`B(T) = w(t(1 + T))/w(t) - 1 = Σ_{i ≥ 1} b_i T^i`,
`h(t(1 + T))/h(t) = Σ_{i ≥ 0} h_i T^i`, `v(h_i) ≥ 0`.

The manuscript reads these expansions in `E ≅ k((t))` (Cohen structure theorem). Here they are
encoded without that isomorphism, in the style of `combRD_IsTaylor`: a *Taylor homomorphism at
a coordinate `c ∈ E`* is a ring homomorphism `ρ : E → E⟦T⟧` with `ρ h ≡ h (mod T)` and
`ρ c = c + T` (`combQX_IsTaylorAt`), i.e. `ρ h = h(c + T) = Σ_i D_c^{[i]} h T^i`; then
`h(c(1 + T)) = rescale c (ρ h)` (`combQX_normTaylor`) and
`B(T) = w⁻¹ · w(t(1 + T)) - 1` (`combQX_locB`). The library's `combRD_IsTaylor E τ` is the
case `c = x` (`combQX_isTaylorAt_x`).

Proved here:
* `combQX_loc_w_eq`: `w = t^e ε` with `v(ε) = 0` (l.3178);
* `combQX_taylorAt_coeff_one`: `d(a² + b² c)/dc = b²` in characteristic two, so for
  `w = a² + b² t` the derivative `dw/dt` of l.3189 is `b²`;
* `combQX_taylorAt_val_le`: `v(t^i D_t^{[i]} g) ≥ v(g)`, i.e. `v(h_i) ≥ 0` (l.3209) and
  `v(b_i) ≥ 0` (l.3193), by induction through the `p`-basis `E = E² ⊕ E² t`;
* `combQX_locB_constantCoeff`, `combQX_locB_coeff`: `B(0) = 0` and
  `b_i = t^i D_t^{[i]} w / w`; `combQX_locB_coeff_one`: `b_1 = (t/w) dw/dt` (l.3193).

Existence and uniqueness of Taylor homomorphisms and the substitution identity of l.3213 are
proved in `CombQXLocTaylorEx.lean`; the upper bound `δ ≤ v(dw/dt)` is in
`CombQXLocDiff.lean`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries

local notation "𝕃" => LaurentSeries (ZMod 2)
local notation "𝕆" => PowerSeries (ZMod 2)

open IsDedekindDomain

/-- A **Taylor homomorphism at the coordinate `c`** of a field `E`: a ring homomorphism
`ρ : E → E⟦T⟧` with `ρ h ≡ h (mod T)` and `ρ c = c + T`. Its coefficients are the Hasse
derivatives with respect to `c`: `ρ h = Σ_i D_c^{[i]} h T^i = h(c + T)`. -/
def combQX_IsTaylorAt (E : Type*) [Field E] (c : E) (ρ : E →+* PowerSeries E) : Prop :=
  (∀ h : E, constantCoeff (ρ h) = h) ∧ ρ c = C c + X

/-- The normalised expansion `h(c(1 + T)) = Σ_i c^i D_c^{[i]} h T^i` (l.3180, l.3209). -/
def combQX_normTaylor {E : Type*} [Field E] (ρ : E →+* PowerSeries E) (c h : E) :
    PowerSeries E :=
  rescale c (ρ h)

/-- The series `B(T) = w(t(1 + T))/w(t) - 1` of l.3180, for a Taylor homomorphism `ρ` at
`t`. -/
def combQX_locB {E : Type*} [Field E] (ρ : E →+* PowerSeries E) (t w : E) : PowerSeries E :=
  C w⁻¹ * combQX_normTaylor ρ t w - 1

/-- The library's Taylor homomorphisms for the coordinate `x` are the Taylor homomorphisms at
`c = x`. -/
theorem combQX_isTaylorAt_x (E : Type*) [Field E] [Algebra 𝕃 E] (τ : E →+* PowerSeries E) :
    combRD_IsTaylor E τ ↔ combQX_IsTaylorAt E (algebraMap 𝕃 E combRD_xw) τ :=
  Iff.rfl

/-- The coefficients of the normalised expansion: `[T^i] h(c(1 + T)) = c^i D_c^{[i]} h`. -/
theorem combQX_normTaylor_coeff {E : Type*} [Field E] (ρ : E →+* PowerSeries E) (c h : E)
    (i : ℕ) : coeff i (combQX_normTaylor ρ c h) = c ^ i * coeff i (ρ h) := by
  rw [combQX_normTaylor, coeff_rescale]

/-- `B(0) = 0` (l.3180: the sum starts at `i = 1`). -/
theorem combQX_locB_constantCoeff {E : Type*} [Field E] (ρ : E →+* PowerSeries E) {t w : E}
    (hρ : combQX_IsTaylorAt E t ρ) (hw : w ≠ 0) : constantCoeff (combQX_locB ρ t w) = 0 := by
  rw [combQX_locB, map_sub, map_mul, constantCoeff_C, map_one,
    ← coeff_zero_eq_constantCoeff_apply, combQX_normTaylor_coeff, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply, hρ.1, inv_mul_cancel₀ hw, sub_self]

/-- `b_i = t^i D_t^{[i]} w / w` for `i ≥ 1` (l.3180). -/
theorem combQX_locB_coeff {E : Type*} [Field E] (ρ : E →+* PowerSeries E) (t w : E) {i : ℕ}
    (hi : 1 ≤ i) : coeff i (combQX_locB ρ t w) = w⁻¹ * (t ^ i * coeff i (ρ w)) := by
  have h1 : coeff i (1 : PowerSeries E) = 0 := by
    rw [coeff_one]
    simp only [show i ≠ 0 by omega, ↓reduceIte]
  rw [combQX_locB, map_sub, coeff_C_mul, combQX_normTaylor_coeff, h1, sub_zero]

/-- **`b_1 = (t/w) dw/dt`** (l.3193), with `dw/dt = D_t^{[1]} w`. -/
theorem combQX_locB_coeff_one {E : Type*} [Field E] (ρ : E →+* PowerSeries E) (t w : E) :
    coeff 1 (combQX_locB ρ t w) = t / w * coeff 1 (ρ w) := by
  rw [combQX_locB_coeff ρ t w le_rfl, pow_one]
  ring

/-- **The derivative in a `p`-basis** (l.3189, `dw/dt`): in characteristic two, a Taylor
homomorphism `ρ` at `c` has `D_c^{[1]}(a² + b² c) = b²`. -/
theorem combQX_taylorAt_coeff_one {E : Type*} [Field E] [CharP E 2] {c : E}
    (ρ : E →+* PowerSeries E) (hρ : combQX_IsTaylorAt E c ρ) (a b : E) :
    coeff 1 (ρ (a ^ 2 + b ^ 2 * c)) = b ^ 2 := by
  have h0 : coeff 0 (ρ b ^ 2) = b ^ 2 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, hρ.1]
  rw [map_add, map_mul, map_pow, map_pow, hρ.2, map_add, mul_add, map_add, coeff_mul_C,
    show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_mul_X, h0, combRD_coeff_sq, combRD_coeff_sq]
  simp

variable (E : Type*) [Field E] [Algebra 𝕃 E] [Algebra 𝕆 E] [IsScalarTower 𝕆 𝕃 E]
  [FiniteDimensional 𝕃 E] [Algebra.IsSeparable 𝕃 E]

/-- **`w = t^e ε` with `ε` a unit** (l.3178): for a uniformiser `t` of the place `P`,
`w = 1/x` is `t^e` times an element of valuation `1` (`e` the ramification index). -/
theorem combQX_loc_w_eq (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) :
    ∃ ε : E, algebraMap 𝕃 E combRD_ww = t ^ combRD_locE E P * ε ∧ P.valuation E ε = 1 := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at ht
    exact WithZero.exp_ne_zero ht.symm
  have hte : t ^ combRD_locE E P ≠ 0 := pow_ne_zero _ ht0
  refine ⟨algebraMap 𝕃 E combRD_ww / t ^ combRD_locE E P, by field_simp, ?_⟩
  rw [map_div₀, combRD_loc_val_w, map_pow, ht, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg,
    mul_one, div_self WithZero.exp_ne_zero]

/-- **`v(t^i D_t^{[i]} g) ≥ v(g)`** (l.3193 `v(b_i) ≥ 0`, l.3209 `v(h_i) ≥ 0`): for a
uniformiser `t` and a Taylor homomorphism `ρ` at `t`, `v(D_t^{[i]} g) ≤ v(g) · exp(i)`
(multiplicative notation). Induction on `i` through the `p`-basis `g = a² + b² t`. -/
theorem combQX_taylorAt_val_le (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (ρ : E →+* PowerSeries E)
    (hρ : combQX_IsTaylorAt E t ρ) (g : E) (i : ℕ) :
    P.valuation E (coeff i (ρ g)) ≤ P.valuation E g * WithZero.exp (i : ℤ) := by
  have : CharP E 2 := combRD_locDiff_charP E
  induction i using Nat.strong_induction_on generalizing g with
  | _ i IH =>
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [coeff_zero_eq_constantCoeff_apply, hρ.1]
    simp
  -- squares: `v([T^m] (ρ f)²) ≤ v(f)² exp(m)` for `m ≤ i`, using the levels `< i`
  have hsq : ∀ m, m ≤ i → ∀ f : E,
      P.valuation E (coeff m (ρ f ^ 2)) ≤ P.valuation E f ^ 2 * WithZero.exp (m : ℤ) := by
    intro m hm f
    rw [combRD_coeff_sq]
    split_ifs with he
    · obtain ⟨k, rfl⟩ := he
      rw [← two_mul, Nat.mul_div_cancel_left k two_pos, map_pow]
      calc P.valuation E (coeff k (ρ f)) ^ 2
          ≤ (P.valuation E f * WithZero.exp (k : ℤ)) ^ 2 := by
            gcongr
            exact IH k (by omega) f
        _ = P.valuation E f ^ 2 * WithZero.exp ((2 * k : ℕ) : ℤ) := by
            rw [mul_pow, ← WithZero.exp_nsmul]
            congr 2
    · rw [map_zero]
      exact zero_le
  obtain ⟨a, b, rfl⟩ := combRD_loc_pbasis E P ht g
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have e : coeff (j + 1) (ρ (a ^ 2 + b ^ 2 * t)) =
      coeff (j + 1) (ρ a ^ 2) + (coeff (j + 1) (ρ b ^ 2) * t + coeff j (ρ b ^ 2)) := by
    simp only [map_add, map_mul, map_pow, hρ.2, mul_add, coeff_mul_C, coeff_succ_mul_X]
  rw [combRD_loc_val_pbasis E P ht a b, e]
  refine Valuation.map_add_le _ ?_ (Valuation.map_add_le _ ?_ ?_)
  · exact (hsq (j + 1) le_rfl a).trans (mul_le_mul' (le_max_left _ _) le_rfl)
  · rw [map_mul]
    calc P.valuation E (coeff (j + 1) (ρ b ^ 2)) * P.valuation E t
        ≤ P.valuation E b ^ 2 * WithZero.exp ((j + 1 : ℕ) : ℤ) * P.valuation E t :=
          mul_le_mul' (hsq (j + 1) le_rfl b) le_rfl
      _ = P.valuation E b ^ 2 * P.valuation E t * WithZero.exp ((j + 1 : ℕ) : ℤ) := by
          rw [mul_right_comm]
      _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl
  · calc P.valuation E (coeff j (ρ b ^ 2))
        ≤ P.valuation E b ^ 2 * WithZero.exp (j : ℤ) := hsq j (by omega) b
      _ = P.valuation E b ^ 2 * P.valuation E t * WithZero.exp ((j + 1 : ℕ) : ℤ) := by
          rw [ht, mul_assoc, ← WithZero.exp_add]
          congr 2
          push_cast
          ring
      _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl

end

end Ising3D
