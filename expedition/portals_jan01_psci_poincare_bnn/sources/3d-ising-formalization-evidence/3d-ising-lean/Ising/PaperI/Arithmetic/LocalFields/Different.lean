import Ising.PaperI.Arithmetic.Ramification.LocalDifferent

/-!
# The different exponent equals `v(dw/dt)` (audit LOp1, the missing inequality)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:local`, l.3187-3191:
`δ = v(Q_T(t)) = v(W'(t)) = v(dw/dt)`. For a finite separable extension `E` of `𝕃 = 𝔽₂((w))`
with place `P` and a uniformiser `t`, write `w = a² + b² t`; then `dw/dt = b²`
(`combQX_taylorAt_coeff_one`). The library has `δ ≥ v(dw/dt)`, i.e.
`exp(-δ) ≤ v_P(b²)` (`combRD_loc_delta_ge`).

Main statement: `combQX_loc_delta_le`, the reverse inequality `v_P(b²) ≤ exp(-δ)`. Together
they give `v(dw/dt) = δ` (`combQX_loc_delta_eq`).

## Proof (as formalised)

Truth: Stichtenoth, Remark 4.3.7 / Serre, *Local Fields*, III §6-7. `∂_t (a² + b² t) = b²` is
the derivation `combRD_locDiff_dt` (`CombRDLocDiffDer.lean`); `v = v_P`, `e = ord_P(w)`.
1. *Generator.* `combRD_locDiff_gen_unif` gives `θ ∈ O_E` and `m` with `v(θ^m - 1) = exp(-1)`
   whose powers cover the residue field; then `O_E = 𝕆[θ]` (`combRD_locDiff_approx`,
   `combRD_locDiff_adjoin_eq_top`) and `𝔇 = (Q'(θ))` for `Q = minpoly 𝕆 θ`
   (`combRD_loc_different_eq`), so `v(Q'(θ)) ≤ exp(-δ)`.
2. *Splitting.* `Q = A⁽²⁾ + w B⁽²⁾`, where `A⁽²⁾` squares the coefficients of `A`
   (even and odd parts of the coefficients, `combQX_ld_even_odd`). Squares are constants for
   `∂_t` and `∂_t w = b²`, so `0 = ∂_t (Q(θ)) = Q'(θ) ∂_t θ + b² B⁽²⁾(θ)`
   (`combQX_ld_dt_aeval`).
3. *`B⁽²⁾(θ)` is a unit* (`combQX_ld_unit`). Let `Q₀` be the reduction of `Q` modulo `w`
   (`combQX_ld_cst`). Since `A⁽²⁾ ≡ Q₀ (mod w²)`, `Q(θ) = 0` gives
   `Q₀(θ) = -w (B⁽²⁾(θ) + w A₁(θ))`; if `B⁽²⁾(θ) ∈ P` then `v(Q₀(θ)) ≤ exp(-e-1)`. But
   `G = X^m - 1` has constant coefficients and `v(G(θ)^e) = v(w)`, so `G(θ)^e = w s(θ)`,
   `Q ∣ G^e - w s`, and reducing modulo `w`, `G^e = Q₀ h₀`; hence
   `exp(-e) = v(G(θ)^e) ≤ v(Q₀(θ))`, a contradiction.
4. Hence `v(b²) = v(b² B⁽²⁾(θ)) = v(Q'(θ)) v(∂_t θ) ≤ v(Q'(θ)) ≤ exp(-δ)`
   (`∂_t O_E ⊆ O_E`, `combRD_locDiff_dt_mem`).
No Teichmüller lift and no degree count (`Ideal.sum_ramification_inertia`) is needed: the
residue generator of `combRD_locDiff_gen_unif` already makes `X^m - 1` a polynomial with
constant coefficients whose value at `θ` is a uniformiser.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

local notation "𝕃" => LaurentSeries (ZMod 2)
local notation "𝕆" => PowerSeries (ZMod 2)

open Polynomial IsDedekindDomain

/-! ## Squared coefficients and reduction modulo `w` -/

/-- The squaring endomorphism `q ↦ q²` of `𝔽₂[[w]]` (Frobenius in characteristic two). -/
def combQX_ld_sq : 𝕆 →+* 𝕆 :=
  haveI : CharP 𝕆 2 := bulkModTwo_charP
  haveI : ExpChar 𝕆 2 := ExpChar.prime Nat.prime_two
  frobenius 𝕆 2

/-- `combQX_ld_sq q = q²`. -/
theorem combQX_ld_sq_apply (q : 𝕆) : combQX_ld_sq q = q ^ 2 := rfl

/-- Reduction modulo `w`, `q ↦ q(0)`, as an endomorphism of `𝔽₂[[w]]`. -/
def combQX_ld_cst : 𝕆 →+* 𝕆 := PowerSeries.C.comp PowerSeries.constantCoeff

/-- `combQX_ld_cst q = q(0)`. -/
theorem combQX_ld_cst_apply (q : 𝕆) :
    combQX_ld_cst q = PowerSeries.C (PowerSeries.constantCoeff q) := rfl

/-- `w ↦ 0` under reduction modulo `w`. -/
theorem combQX_ld_cst_X : combQX_ld_cst PowerSeries.X = 0 := by
  simp [combQX_ld_cst_apply]

/-- Squaring commutes with reduction modulo `w`. -/
theorem combQX_ld_cst_comp_sq :
    combQX_ld_cst.comp combQX_ld_sq = combQX_ld_sq.comp combQX_ld_cst := by
  ext q : 1
  simp only [RingHom.comp_apply, combQX_ld_cst_apply, combQX_ld_sq_apply, map_pow]

/-- Every polynomial over `𝔽₂[[w]]` is `p = p₀ + w p₁`, `p₀` its reduction modulo `w`. -/
theorem combQX_ld_sub_cst (p : 𝕆[X]) :
    ∃ p₁ : 𝕆[X], p = p.map combQX_ld_cst + C PowerSeries.X * p₁ := by
  have h : C PowerSeries.X ∣ p - p.map combQX_ld_cst := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub, coeff_map, PowerSeries.X_dvd_iff, map_sub, combQX_ld_cst_apply,
      PowerSeries.constantCoeff_C, sub_self]
  obtain ⟨p₁, hp₁⟩ := h
  exact ⟨p₁, by rw [← hp₁]; ring⟩

/-- For squared coefficients the difference with the reduction modulo `w` is divisible by
`w²`. -/
theorem combQX_ld_sq_sub_cst (A : 𝕆[X]) : ∃ A₁ : 𝕆[X], A.map combQX_ld_sq =
    (A.map combQX_ld_sq).map combQX_ld_cst + C (PowerSeries.X ^ 2) * A₁ := by
  obtain ⟨p₁, hp₁⟩ := combQX_ld_sub_cst A
  refine ⟨p₁.map combQX_ld_sq, ?_⟩
  conv_lhs => rw [hp₁]
  rw [Polynomial.map_add, Polynomial.map_mul, map_C, combQX_ld_sq_apply, map_map, map_map,
    combQX_ld_cst_comp_sq]

/-- Even/odd splitting of a polynomial over `𝔽₂[[w]]`: `p = A⁽²⁾ + w B⁽²⁾`, where
`A⁽²⁾` squares the coefficients. -/
theorem combQX_ld_even_odd (p : 𝕆[X]) : ∃ A B : 𝕆[X],
    p = A.map combQX_ld_sq + C PowerSeries.X * B.map combQX_ld_sq := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A, B, hAB⟩ := hp
    obtain ⟨A', B', hAB'⟩ := hq
    exact ⟨A + A', B + B', by rw [Polynomial.map_add, Polynomial.map_add, hAB, hAB']; ring⟩
  | monomial n a =>
    refine ⟨monomial n (PowerSeries.mk fun i ↦ PowerSeries.coeff (2 * i) a),
      monomial n (PowerSeries.mk fun i ↦ PowerSeries.coeff (2 * i + 1) a), ?_⟩
    rw [map_monomial, map_monomial, C_mul_monomial, combQX_ld_sq_apply, combQX_ld_sq_apply,
      ← LinearMap.map_add]
    exact congrArg _ (combRD_locDiff_even_odd a)

/-! ## The derivation `∂_t` on polynomial values -/

variable (E : Type*) [Field E] [Algebra 𝕃 E] [Algebra 𝕆 E] [IsScalarTower 𝕆 𝕃 E]
  [FiniteDimensional 𝕃 E] [Algebra.IsSeparable 𝕃 E]

/-- `∂_t 0 = 0`. -/
theorem combQX_ld_dt_zero (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) : combRD_locDiff_dt E P ht 0 = 0 := by
  rw [combRD_locDiff_dt_eq E P ht (a := 0) (b := 0) (by ring)]
  ring

/-- Power rule for `∂_t`: `∂_t (x^n) = n x^(n-1) ∂_t x`. -/
theorem combQX_ld_dt_pow (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (x : E) (n : ℕ) :
    combRD_locDiff_dt E P ht (x ^ n) = n * x ^ (n - 1) * combRD_locDiff_dt E P ht x := by
  induction n with
  | zero => simp [combRD_locDiff_dt_one]
  | succ n ih =>
    rw [pow_succ, combRD_locDiff_dt_mul, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      ring

/-- Chain rule for polynomials with squared coefficients (squares are `∂_t`-constants):
`∂_t (A⁽²⁾(x)) = A⁽²⁾'(x) ∂_t x`. -/
theorem combQX_ld_dt_aeval_sq (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (x : E) (A : 𝕆[X]) :
    combRD_locDiff_dt E P ht (aeval x (A.map combQX_ld_sq)) =
      aeval x (derivative (A.map combQX_ld_sq)) * combRD_locDiff_dt E P ht x := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, combRD_locDiff_dt_add, hp, hq, derivative_add, map_add,
      add_mul]
  | monomial n a =>
    rw [map_monomial, aeval_monomial, derivative_monomial, aeval_monomial, combQX_ld_sq_apply,
      map_pow, combRD_locDiff_dt_sq_mul, combQX_ld_dt_pow, map_mul, map_pow, map_natCast]
    ring

/-- Differentiating `p(x)` for `p = A⁽²⁾ + w B⁽²⁾`, with `w = a² + b² t`:
`∂_t (p(x)) = p'(x) ∂_t x + b² B⁽²⁾(x)`. -/
theorem combQX_ld_dt_aeval (P : HeightOneSpectrum ↥(combRD_OE E)) {t a b : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    (hw : algebraMap 𝕃 E combRD_ww = a ^ 2 + b ^ 2 * t) (x : E) {p A B : 𝕆[X]}
    (hp : p = A.map combQX_ld_sq + C PowerSeries.X * B.map combQX_ld_sq) :
    combRD_locDiff_dt E P ht (aeval x p) = aeval x (derivative p) * combRD_locDiff_dt E P ht x +
      b ^ 2 * aeval x (B.map combQX_ld_sq) := by
  have hdw : combRD_locDiff_dt E P ht (algebraMap 𝕆 E PowerSeries.X) = b ^ 2 := by
    rw [combRD_locDiff_algebraMap_X]
    exact combRD_locDiff_dt_eq E P ht hw
  rw [hp, map_add, map_mul, aeval_C, combRD_locDiff_dt_add, combRD_locDiff_dt_mul,
    combQX_ld_dt_aeval_sq, combQX_ld_dt_aeval_sq, hdw, derivative_add, derivative_C_mul,
    map_add, map_mul, aeval_C]
  ring

/-! ## The `w`-derivative of the minimal polynomial is a unit -/

/-- **`B⁽²⁾(θ)` is a unit.** Let `θ ∈ O_E` with `O_E = 𝔽₂[[w]][θ]` and
`v_P(θ^m - 1) = exp(-1)`, and split its minimal polynomial as `Q = A⁽²⁾ + w B⁽²⁾`. Then
`B⁽²⁾(θ) ∉ P`: otherwise the reduction `Q₀` of `Q` modulo `w` would satisfy
`v(Q₀(θ)) ≤ exp(-e-1)`, while `Q₀` divides `(X^m - 1)^e` in `𝔽₂[[w]][X]` (reduce
`Q ∣ (X^m - 1)^e - w s` modulo `w`), which forces `v(Q₀(θ)) ≥ v(θ^m - 1)^e = exp(-e)`. -/
theorem combQX_ld_unit (P : HeightOneSpectrum ↥(combRD_OE E)) {θ : ↥(combRD_OE E)} {m : ℕ}
    (hπ : P.intValuation (θ ^ m - 1) = WithZero.exp (-1)) (hθ : Algebra.adjoin 𝕆 {θ} = ⊤)
    {A B : 𝕆[X]}
    (hQ : minpoly 𝕆 θ = A.map combQX_ld_sq + C PowerSeries.X * B.map combQX_ld_sq) :
    aeval θ (B.map combQX_ld_sq) ∉ P.asIdeal := by
  intro hB
  set w : ↥(combRD_OE E) := algebraMap 𝕆 ↥(combRD_OE E) PowerSeries.X with hw
  set e := combRD_locE E P
  have hvw : P.intValuation w = WithZero.exp (-1) ^ e := combRD_locDiff_intVal_X E P
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, map_zero] at hvw
    exact (pow_ne_zero _ WithZero.exp_ne_zero) hvw.symm
  have hwP : w ∈ P.asIdeal := by
    have hX : PowerSeries.X ∈ P.asIdeal.under 𝕆 := by
      rw [combRD_locPlace_under, combRD_locPlace_maximalIdeal]
      exact Ideal.mem_span_singleton_self _
    exact hX
  obtain ⟨A₁, hA₁⟩ := combQX_ld_sq_sub_cst A
  have hroot : aeval θ (A.map combQX_ld_sq) + w * aeval θ (B.map combQX_ld_sq) = 0 := by
    have := minpoly.aeval 𝕆 θ
    rwa [hQ, map_add, map_mul, aeval_C] at this
  have hQ0 : (minpoly 𝕆 θ).map combQX_ld_cst = (A.map combQX_ld_sq).map combQX_ld_cst := by
    rw [hQ, Polynomial.map_add, Polynomial.map_mul, map_C, combQX_ld_cst_X, C_0, zero_mul,
      add_zero]
  have hQ0θ : aeval θ ((minpoly 𝕆 θ).map combQX_ld_cst) =
      -(w * (aeval θ (B.map combQX_ld_sq) + w * aeval θ A₁)) := by
    have h := congrArg (aeval θ) hA₁
    rw [map_add, map_mul, aeval_C, map_pow, ← hw] at h
    rw [hQ0]
    linear_combination hroot - h
  have hv0 : P.intValuation (aeval θ ((minpoly 𝕆 θ).map combQX_ld_cst)) ≤
      WithZero.exp (-1) ^ e * WithZero.exp (-1) := by
    rw [hQ0θ, Valuation.map_neg, map_mul, hvw]
    exact mul_le_mul' le_rfl (combRD_locDiff_le_of_mem E P
      (add_mem hB (Ideal.mul_mem_right _ _ hwP)))
  obtain ⟨y, hy⟩ := combRD_locDiff_dvd_of_val E P (z := (θ ^ m - 1) ^ e) hw0
    (by rw [map_pow, hπ, hvw])
  have hmem : y ∈ (aeval (R := 𝕆) θ).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval, hθ]
    trivial
  obtain ⟨s, hs⟩ := (AlgHom.mem_range _).mp hmem
  obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd (IsIntegralClosure.isIntegral 𝕆 E θ)
    (p := (X ^ m - 1) ^ e - C PowerSeries.X * s) (by
      rw [map_sub, map_mul, aeval_C, map_pow, map_sub, map_pow, aeval_X, map_one, hs, ← hw, hy,
        sub_self])
  have hmap := congrArg (Polynomial.map combQX_ld_cst) hh
  rw [Polynomial.map_sub, Polynomial.map_mul, map_C, combQX_ld_cst_X, C_0, zero_mul, sub_zero,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_one] at hmap
  have hval := congrArg (fun r ↦ P.intValuation (aeval θ r)) hmap
  simp only [map_mul, map_pow, map_sub, aeval_X, map_one, hπ] at hval
  have hlt : WithZero.exp (-1) ^ e * WithZero.exp (-1) < WithZero.exp (-1) ^ e := by
    rw [← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp]
    linarith
  have hle := mul_le_mul' hv0 (P.intValuation_le_one (aeval θ (h.map combQX_ld_cst)))
  rw [← hval, mul_one] at hle
  exact absurd (hle.trans_lt hlt) (lt_irrefl _)

/-! ## The inequality `v(b²) ≤ exp(-δ)` -/

/-- **`v(dw/dt) ≥ δ`** (l.3189, the inequality missing in the library): for a uniformiser `t`
and `w = a² + b² t` (so `dw/dt = b²`), `v_P(b²) ≤ exp(-δ)`. -/
theorem combQX_loc_delta_le (P : HeightOneSpectrum ↥(combRD_OE E)) {t a b : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    (hw : algebraMap 𝕃 E combRD_ww = a ^ 2 + b ^ 2 * t) :
    P.valuation E (b ^ 2) ≤ WithZero.exp (-(combRD_locDelta E P : ℤ)) := by
  obtain ⟨θ, m, hπ, hres⟩ := combRD_locDiff_gen_unif E P
  have hθ : Algebra.adjoin 𝕆 {θ} = ⊤ := combRD_locDiff_adjoin_eq_top E P fun u ↦ by
    obtain ⟨s, hs, hv⟩ := combRD_locDiff_approx E P hπ hres (combRD_locE E P) u
    exact ⟨s, hs, hv.trans (combRD_locDiff_intVal_X E P).ge⟩
  obtain ⟨A, B, hQ⟩ := combQX_ld_even_odd (minpoly 𝕆 θ)
  have hB : P.valuation E (aeval (θ : E) (B.map combQX_ld_sq)) = 1 := by
    rw [← aeval_subalgebra_coe, ← combRD_locDiff_intVal]
    refine le_antisymm (P.intValuation_le_one _) (not_lt.mp fun h ↦ ?_)
    exact combQX_ld_unit E P hπ hθ hQ ((P.intValuation_lt_one_iff_mem _).mp h)
  have hid := combQX_ld_dt_aeval E P ht hw (θ : E) hQ
  rw [← aeval_subalgebra_coe, minpoly.aeval, ZeroMemClass.coe_zero, combQX_ld_dt_zero] at hid
  have hD : P.valuation E (combRD_locDiff_dt E P ht θ) ≤ 1 := by
    rw [← combRD_locDiff_intVal E P ⟨_, combRD_locDiff_dt_mem E P ht θ.2⟩]
    exact P.intValuation_le_one _
  have hQ' : P.valuation E (aeval (θ : E) (derivative (minpoly 𝕆 θ))) ≤
      WithZero.exp (-(combRD_locDelta E P : ℤ)) := by
    rw [← aeval_subalgebra_coe, ← combRD_locDiff_intVal,
      HeightOneSpectrum.intValuation_le_pow_iff_dvd, ← combRD_loc_different_eq E θ hθ]
    exact pow_multiplicity_dvd _ _
  have hprod : b ^ 2 * aeval (θ : E) (B.map combQX_ld_sq) =
      -(aeval (θ : E) (derivative (minpoly 𝕆 θ)) * combRD_locDiff_dt E P ht θ) := by
    linear_combination -hid
  calc P.valuation E (b ^ 2)
      = P.valuation E (b ^ 2 * aeval (θ : E) (B.map combQX_ld_sq)) := by
        rw [map_mul, hB, mul_one]
    _ = P.valuation E (aeval (θ : E) (derivative (minpoly 𝕆 θ))) *
        P.valuation E (combRD_locDiff_dt E P ht θ) := by
        rw [hprod, Valuation.map_neg, map_mul]
    _ ≤ WithZero.exp (-(combRD_locDelta E P : ℤ)) * 1 := mul_le_mul' hQ' hD
    _ = WithZero.exp (-(combRD_locDelta E P : ℤ)) := mul_one _

/-- **`δ = v(dw/dt)`** (LOp1, l.3189): for a uniformiser `t` and `w = a² + b² t`,
`v_P(b²) = exp(-δ)`. (Proved from `combQX_loc_delta_le` and the library's
`combRD_loc_delta_ge`.) -/
theorem combQX_loc_delta_eq (P : HeightOneSpectrum ↥(combRD_OE E)) {t a b : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    (hw : algebraMap 𝕃 E combRD_ww = a ^ 2 + b ^ 2 * t) :
    P.valuation E (b ^ 2) = WithZero.exp (-(combRD_locDelta E P : ℤ)) :=
  le_antisymm (combQX_loc_delta_le E P ht hw) (combRD_loc_delta_ge E P ht hw)

end

end Ising3D
