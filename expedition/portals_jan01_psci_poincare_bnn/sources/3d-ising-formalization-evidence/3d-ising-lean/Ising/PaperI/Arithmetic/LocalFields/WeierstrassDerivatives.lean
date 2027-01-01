import Ising.PaperI.Arithmetic.LocalFields.UniformizerSeries

/-!
# `dw/dt = W'(t)` (audit LOp1, l.3189)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:local`, l.3189:
`δ = v(Q_T(t)) = v(W'(t)) = v(dw/dt)`. In the library `dw/dt` is the first Hasse derivative
`D_t^{[1]} w = [T¹] ρ(w)` for the Taylor homomorphism `ρ` at `t` (`combQX_IsTaylorAt`,
`combQX_loc_dw_dt_val`), while `W'(t)` is the formal derivative of the expansion
`w = W(t)`, `W ∈ K₀⟦T⟧` (`CombQ2XWeierIso.lean`). This file proves that they coincide:

`combQ2X_we_D_expansion`: `D_t^{[1]}(Φ f) = Φ(f')` for every expansion homomorphism `Φ`
(`Φ(c) = c` on `K₀`, `Φ(T) = t`) and every `f ∈ K₀⟦T⟧`; hence `dw/dt = W'(t)`
(`combQ2X_we_dw_dt`).

## Proof
`D = [T¹] ∘ ρ` is a derivation of `E` (`combQ2X_we_D_mul`) with `D t = 1` and `D c = 0` on
`K₀` (every `c ∈ K₀` is a square, characteristic two), so `D(G(t)) = G'(t)` for polynomials
(`combQ2X_we_D_eval`). Write `Φ f = s_{N+1}(f) + t^{N+1} z`; then `D(s_{N+1}(f)) = s_N(f')`
(Mathlib's `PowerSeries.trunc_derivative`) and `v(D(t^{N+1} z)) ≤ exp(-N)` by the library's
bound `v(D_t^{[1]} g) ≤ v(g) exp(1)` (`combQX_taylorAt_val_le`), so
`v(D(Φ f) - Φ(f')) ≤ exp(-N)` for every `N`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries IsDedekindDomain

local notation "𝕃" => LaurentSeries (ZMod 2)
local notation "𝕆" => PowerSeries (ZMod 2)

/-- `D = [T¹] ∘ ρ` is a derivation: `D(a b) = a D(b) + D(a) b` for a Taylor homomorphism. -/
theorem combQ2X_we_D_mul {E : Type*} [Field E] {c : E} {ρ : E →+* PowerSeries E}
    (hρ : combQX_IsTaylorAt E c ρ) (a b : E) :
    coeff 1 (ρ (a * b)) = a * coeff 1 (ρ b) + coeff 1 (ρ a) * b := by
  rw [map_mul, coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp [coeff_zero_eq_constantCoeff_apply, hρ.1]

/-- `D(1) = 0`. -/
theorem combQ2X_we_D_one {E : Type*} [Field E] (ρ : E →+* PowerSeries E) :
    coeff 1 (ρ 1) = 0 := by
  rw [map_one, coeff_one]
  simp

/-- `D(c) = 0` at the coordinate: `D(c) = 1`. -/
theorem combQ2X_we_D_self {E : Type*} [Field E] {c : E} {ρ : E →+* PowerSeries E}
    (hρ : combQX_IsTaylorAt E c ρ) : coeff 1 (ρ c) = 1 := by
  rw [hρ.2, map_add, coeff_C, coeff_one_X]
  simp

/-- Power rule `D(cⁿ) = n c^{n-1}`. -/
theorem combQ2X_we_D_pow {E : Type*} [Field E] {c : E} {ρ : E →+* PowerSeries E}
    (hρ : combQX_IsTaylorAt E c ρ) (n : ℕ) :
    coeff 1 (ρ (c ^ n)) = n * c ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, combQ2X_we_D_mul hρ, ih, combQ2X_we_D_self hρ]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      ring

/-- `D` vanishes on squares (characteristic two). -/
theorem combQ2X_we_D_sq {E : Type*} [Field E] [CharP E 2] (ρ : E →+* PowerSeries E) (d : E) :
    coeff 1 (ρ (d ^ 2)) = 0 := by
  rw [map_pow, combRD_coeff_sq]
  simp

variable (E : Type*) [Field E] [Algebra 𝕃 E] [Algebra 𝕆 E] [IsScalarTower 𝕆 𝕃 E]
  [FiniteDimensional 𝕃 E] [Algebra.IsSeparable 𝕃 E]

/-- `D` vanishes on the coefficient field `K₀`. -/
theorem combQ2X_we_D_K (P : HeightOneSpectrum ↥(combRD_OE E)) (ρ : E →+* PowerSeries E)
    (c : ↥(combQ2X_we_K E P)) : coeff 1 (ρ (c : E)) = 0 := by
  have : CharP E 2 := combRD_locDiff_charP E
  obtain ⟨d, hd⟩ := combQ2X_we_K_sq E P c.2
  rw [hd, combQ2X_we_D_sq]

/-- `D(G(t)) = G'(t)` for polynomials `G ∈ K₀[T]`. -/
theorem combQ2X_we_D_eval (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) {ρ : E →+* PowerSeries E}
    (hρ : combQX_IsTaylorAt E t ρ) (G : Polynomial ↥(combQ2X_we_K E P)) :
    coeff 1 (ρ ((G.eval₂ (combQ2X_we_iota E P) (combQ2X_we_unif E P ht) : ↥(combRD_OE E)) : E))
      = ((G.derivative.eval₂ (combQ2X_we_iota E P) (combQ2X_we_unif E P ht) :
          ↥(combRD_OE E)) : E) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, Subalgebra.coe_add, map_add, map_add, hp, hq,
      Polynomial.derivative_add, Polynomial.eval₂_add, Subalgebra.coe_add]
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Polynomial.eval₂_monomial,
      Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_pow,
      combQ2X_we_iota_coe, combQ2X_we_iota_coe]
    change coeff 1 (ρ ((a : E) * t ^ n)) = ((a * (n : ↥(combQ2X_we_K E P)) :
      ↥(combQ2X_we_K E P)) : E) * t ^ (n - 1)
    rw [combQ2X_we_D_mul hρ, combQ2X_we_D_K E P ρ a, combQ2X_we_D_pow hρ]
    push_cast
    ring

/-- The valuation of a natural number in `E` is at most one. -/
theorem combQ2X_we_val_natCast_le (P : HeightOneSpectrum ↥(combRD_OE E)) (n : ℕ) :
    P.valuation E (n : E) ≤ 1 := by
  have h := P.valuation_le_one (K := E) (n : ↥(combRD_OE E))
  simpa using h

/-- `v(D(t^{N+1} z)) ≤ exp(-1)ᴺ` for `z ∈ O_E`. -/
theorem combQ2X_we_D_unif_mul (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) {ρ : E →+* PowerSeries E}
    (hρ : combQX_IsTaylorAt E t ρ) (N : ℕ) (z : ↥(combRD_OE E)) :
    P.valuation E (coeff 1 (ρ (t ^ (N + 1) * (z : E)))) ≤ WithZero.exp (-1) ^ N := by
  have hz : P.valuation E (z : E) ≤ 1 := P.valuation_le_one (K := E) z
  rw [combQ2X_we_D_mul hρ, combQ2X_we_D_pow hρ, Nat.add_sub_cancel]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [map_mul, map_pow, ht]
    calc WithZero.exp (-1) ^ (N + 1) * P.valuation E (coeff 1 (ρ (z : E)))
        ≤ WithZero.exp (-1) ^ (N + 1) * (P.valuation E (z : E) * WithZero.exp ((1 : ℕ) : ℤ)) :=
          mul_le_mul' le_rfl (combQX_taylorAt_val_le E P ht ρ hρ z 1)
      _ ≤ WithZero.exp (-1) ^ (N + 1) * (1 * WithZero.exp 1) := by
          gcongr
          simp
      _ = WithZero.exp (-1) ^ N := by
          rw [one_mul, pow_succ, mul_assoc, ← WithZero.exp_add]
          simp
  · rw [map_mul, map_mul, map_pow, ht]
    calc P.valuation E ((N + 1 : ℕ) : E) * WithZero.exp (-1) ^ N * P.valuation E (z : E)
        ≤ 1 * WithZero.exp (-1) ^ N * 1 := by
          gcongr
          exact combQ2X_we_val_natCast_le E P (N + 1)
      _ = WithZero.exp (-1) ^ N := by rw [one_mul, mul_one]

/-- `t`-adic separation in `E`: if `v(x - y) ≤ exp(-1)ᴺ` for every `N`, then `x = y`. -/
theorem combQ2X_we_eq_of_valE (P : HeightOneSpectrum ↥(combRD_OE E)) {x y : E}
    (h : ∀ N : ℕ, P.valuation E (x - y) ≤ WithZero.exp (-1) ^ N) : x = y := by
  by_contra hne
  have hv : P.valuation E (x - y) ≠ 0 := (Valuation.ne_zero_iff _).2 (sub_ne_zero.2 hne)
  obtain ⟨a, ha⟩ : ∃ a : ℤ, P.valuation E (x - y) = WithZero.exp a :=
    ⟨_, (WithZero.exp_log hv).symm⟩
  have h1 := h ((-a).toNat + 1)
  rw [ha, ← WithZero.exp_nsmul, WithZero.exp_le_exp, smul_neg, nsmul_eq_mul, mul_one] at h1
  omega

/-- **`D_t^{[1]}(Φ f) = Φ(f')`** for an expansion homomorphism `Φ : K₀⟦T⟧ → O_E` and the
Taylor homomorphism `ρ` at `t`: the Hasse derivative `d/dt` of `E` restricts on
`O_E = K₀⟦t⟧` to the formal derivative. -/
theorem combQ2X_we_D_expansion (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) {ρ : E →+* PowerSeries E}
    (hρ : combQX_IsTaylorAt E t ρ)
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    (hΦ : combQ2X_we_IsExpansion E P ht Φ) (f : PowerSeries ↥(combQ2X_we_K E P)) :
    coeff 1 (ρ (Φ f : E)) = (Φ (PowerSeries.derivative f) : E) := by
  apply combQ2X_we_eq_of_valE E P
  intro N
  obtain ⟨z, hz⟩ := combQ2X_we_expansion_approx E P ht hΦ (N + 1) f
  obtain ⟨z', hz'⟩ := combQ2X_we_expansion_approx E P ht hΦ N (PowerSeries.derivative f)
  have hD : coeff 1 (ρ (combQ2X_we_sN E P ht (N + 1) f : E)) =
      (combQ2X_we_sN E P ht N (PowerSeries.derivative f) : E) := by
    rw [combQ2X_we_sN, combQ2X_we_D_eval E P ht hρ, combQ2X_we_sN, trunc_derivative]
  have h1 : coeff 1 (ρ (Φ f : E)) - (Φ (PowerSeries.derivative f) : E) =
      coeff 1 (ρ (t ^ (N + 1) * (z : E))) + -(t ^ N * (z' : E)) := by
    rw [hz, hz', Subalgebra.coe_add, map_add, map_add, hD, Subalgebra.coe_add,
      Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_pow]
    change _ + coeff 1 (ρ (t ^ (N + 1) * (z : E))) - (_ + t ^ N * (z' : E)) = _
    ring
  rw [h1]
  refine Valuation.map_add_le _ (combQ2X_we_D_unif_mul E P ht hρ N z) ?_
  rw [Valuation.map_neg, map_mul, map_pow, ht]
  exact mul_le_of_le_one_right' (P.valuation_le_one (K := E) z')

/-- **`dw/dt = W'(t)`** (l.3189): if `Φ W = w` for an expansion homomorphism `Φ`, then the
Hasse derivative `D_t^{[1]} w` is `Φ(W')`. -/
theorem combQ2X_we_dw_dt (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) {ρ : E →+* PowerSeries E}
    (hρ : combQX_IsTaylorAt E t ρ)
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    (hΦ : combQ2X_we_IsExpansion E P ht Φ) {W : PowerSeries ↥(combQ2X_we_K E P)}
    (hW : (Φ W : E) = algebraMap 𝕃 E combRD_ww) :
    coeff 1 (ρ (algebraMap 𝕃 E combRD_ww)) = (Φ (PowerSeries.derivative W) : E) := by
  rw [← hW, combQ2X_we_D_expansion E P ht hρ hΦ]

end

end Ising3D
