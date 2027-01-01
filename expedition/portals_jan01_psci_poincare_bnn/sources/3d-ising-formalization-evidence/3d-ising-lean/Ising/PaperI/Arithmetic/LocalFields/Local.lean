import Ising.PaperI.Arithmetic.LocalFields.TaylorExistence
import Ising.PaperI.Arithmetic.LocalFields.Different

/-!
# The manuscript's proof of `lem:local`, assembled (audit LOp1, LOp2, LOp3)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:local`, l.3178-3215, for a
finite separable extension `E` of `𝕃 = 𝔽₂((w))`, `w = 1/x`, with place `P`, valuation `v`
(multiplicative, `v = exp(-ord)`), ramification index `e`, different exponent `δ`,
`η = δ + 1 - e`, a uniformiser `t` and a Taylor homomorphism `ρ` at `t`
(`combQX_IsTaylorAt E t ρ`, `ρ h = h(t + T)`); `B(T) = w(t(1 + T))/w(t) - 1` is `combQX_locB`.

Statements of this file (where indicated they use the upper bound `combQX_loc_delta_le` of
`CombQXLocDiff.lean`):

* `combQX_loc_unif_not_sq`, `combQX_loc_taylor_exists_unif`, `combQX_loc_taylor_exists_w`:
  the Taylor homomorphisms at `t` and at `w` exist;
* `combQX_loc_dw_dt_val` (LOp1, l.3189): `v(dw/dt) = δ` (uses `combQX_loc_delta_le`);
* `combQX_locB_val_le` (LOp1, l.3193): `v(b_i) ≥ 0`;
* `combQX_locB_coeff_one_val` (LOp1, l.3193-3194): `v(b_1) = 1 - e + δ = η`
  (uses `combQX_loc_delta_le`);
* `combQX_loc_dw_dt_val_ge`, `combQX_locB_coeff_one_val_ge`: the halves `δ ≥ v(dw/dt)`,
  `v(b_1) ≤ η` that the library already provides (`combRD_loc_delta_ge`);
* `combQX_loc_inverse_bound` (LOp2, l.3202-3206): `v(c_n) ≥ -(2n - 1)η` for the
  compositional inverse `C` of `B` (fully proved: only `v(b_1) ≤ η` is needed);
* `combQX_loc_hasse_w_bound` (LOp3, l.3213-3214):
  `v(w^j D_w^{[j]} h / h) ≥ -(2j - 1)η`, through the substitution identity (fully proved).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries

local notation "𝕃" => LaurentSeries (ZMod 2)
local notation "𝕆" => PowerSeries (ZMod 2)

open IsDedekindDomain

variable (E : Type*) [Field E] [Algebra 𝕃 E] [Algebra 𝕆 E] [IsScalarTower 𝕆 𝕃 E]
  [FiniteDimensional 𝕃 E] [Algebra.IsSeparable 𝕃 E]

/-- A uniformiser is not a square in `E` (its valuation is odd). -/
theorem combQX_loc_unif_not_sq (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (a : E) : a ^ 2 ≠ t := by
  intro h
  apply combRD_locPlace_sq_ne (x := P.valuation E a) (y := 1) (Or.inr one_ne_zero)
  rw [one_pow, one_mul, ← ht, ← h, map_pow]

/-- `w = 1/x` is nonzero in `E`. -/
theorem combQX_loc_w_ne_zero : algebraMap 𝕃 E combRD_ww ≠ 0 := by
  intro h
  exact combRD_loc_w_not_sq E 0 (by rw [h, zero_pow two_ne_zero])

/-- The Taylor homomorphism at a uniformiser exists (`h ↦ h(t + T)`). -/
theorem combQX_loc_taylor_exists_unif (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) :
    ∃ ρ : E →+* PowerSeries E, combQX_IsTaylorAt E t ρ :=
  combQX_taylorAt_exists E t (combQX_loc_unif_not_sq E P ht)

/-- The Taylor homomorphism at `w = 1/x` exists (`h ↦ h(w + S)`, the Hasse derivatives
`D_w^{[j]}` of l.3213). -/
theorem combQX_loc_taylor_exists_w :
    ∃ σ : E →+* PowerSeries E, combQX_IsTaylorAt E (algebraMap 𝕃 E combRD_ww) σ :=
  combQX_taylorAt_exists E _ (combRD_loc_w_not_sq E)

/-- **`δ ≥ v(dw/dt)`** (l.3189, the inequality of the library's `combRD_loc_delta_ge`): for a
uniformiser `t` and the Taylor homomorphism `ρ` at `t`, `exp(-δ) ≤ v(D_t^{[1]} w)`. -/
theorem combQX_loc_dw_dt_val_ge (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (ρ : E →+* PowerSeries E)
    (hρ : combQX_IsTaylorAt E t ρ) :
    WithZero.exp (-(combRD_locDelta E P : ℤ)) ≤
      P.valuation E (coeff 1 (ρ (algebraMap 𝕃 E combRD_ww))) := by
  have : CharP E 2 := combRD_locDiff_charP E
  obtain ⟨a, b, hw⟩ := combRD_loc_pbasis E P ht (algebraMap 𝕃 E combRD_ww)
  rw [hw, combQX_taylorAt_coeff_one ρ hρ a b]
  exact combRD_loc_delta_ge E P ht hw

/-- **`v(b_1) ≤ η`** (additively; l.3193-3194, the half that the bounds for the inverse series
need): `exp(-η) ≤ v(b_1)` for `b_1 = (t/w) dw/dt`, `η = δ + 1 - e`. -/
theorem combQX_locB_coeff_one_val_ge (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (ρ : E →+* PowerSeries E)
    (hρ : combQX_IsTaylorAt E t ρ) :
    WithZero.exp (-combRD_locEta E P) ≤
      P.valuation E (coeff 1 (combQX_locB ρ t (algebraMap 𝕃 E combRD_ww))) := by
  rw [combQX_locB_coeff_one, map_mul, map_div₀, ht, combRD_loc_val_w, ← WithZero.exp_sub]
  calc WithZero.exp (-combRD_locEta E P)
      = WithZero.exp (-1 - -(combRD_locE E P : ℤ)) *
          WithZero.exp (-(combRD_locDelta E P : ℤ)) := by
        rw [← WithZero.exp_add, combRD_locEta]
        congr 1
        ring
    _ ≤ _ := mul_le_mul' le_rfl (combQX_loc_dw_dt_val_ge E P ht ρ hρ)

/-- **`δ = v(dw/dt)`** (LOp1, l.3189): for a uniformiser `t` and the Taylor homomorphism `ρ`
at `t`, `v(D_t^{[1]} w) = exp(-δ)`. (Uses `combQX_loc_delta_le`.) -/
theorem combQX_loc_dw_dt_val (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (ρ : E →+* PowerSeries E)
    (hρ : combQX_IsTaylorAt E t ρ) :
    P.valuation E (coeff 1 (ρ (algebraMap 𝕃 E combRD_ww))) =
      WithZero.exp (-(combRD_locDelta E P : ℤ)) := by
  have : CharP E 2 := combRD_locDiff_charP E
  obtain ⟨a, b, hw⟩ := combRD_loc_pbasis E P ht (algebraMap 𝕃 E combRD_ww)
  rw [hw, combQX_taylorAt_coeff_one ρ hρ a b]
  exact combQX_loc_delta_eq E P ht hw

/-- **`v(b_i) ≥ 0`** (LOp1, l.3193): the coefficients of `B(T) = w(t(1 + T))/w(t) - 1` are
integral. -/
theorem combQX_locB_val_le (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (ρ : E →+* PowerSeries E)
    (hρ : combQX_IsTaylorAt E t ρ) (i : ℕ) :
    P.valuation E (coeff i (combQX_locB ρ t (algebraMap 𝕃 E combRD_ww))) ≤ 1 := by
  have hw0 := combQX_loc_w_ne_zero E
  have hvw : P.valuation E (algebraMap 𝕃 E combRD_ww) ≠ 0 := (Valuation.ne_zero_iff _).mpr hw0
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [coeff_zero_eq_constantCoeff_apply, combQX_locB_constantCoeff ρ hρ hw0, map_zero]
    exact zero_le_one
  · rw [combQX_locB_coeff ρ t _ hi, map_mul, map_mul, map_pow, map_inv₀, ht,
      ← WithZero.exp_nsmul]
    have h := combQX_taylorAt_val_le E P ht ρ hρ (algebraMap 𝕃 E combRD_ww) i
    calc (P.valuation E (algebraMap 𝕃 E combRD_ww))⁻¹ * (WithZero.exp (i • (-1 : ℤ)) *
          P.valuation E (coeff i (ρ (algebraMap 𝕃 E combRD_ww))))
        ≤ (P.valuation E (algebraMap 𝕃 E combRD_ww))⁻¹ * (WithZero.exp (i • (-1 : ℤ)) *
          (P.valuation E (algebraMap 𝕃 E combRD_ww) * WithZero.exp (i : ℤ))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl h)
      _ = (P.valuation E (algebraMap 𝕃 E combRD_ww))⁻¹ *
          P.valuation E (algebraMap 𝕃 E combRD_ww) *
            (WithZero.exp (i • (-1 : ℤ)) * WithZero.exp (i : ℤ)) := by
          rw [mul_assoc, mul_left_comm (WithZero.exp (i • (-1 : ℤ)))]
      _ = 1 := by
          rw [inv_mul_cancel₀ hvw, one_mul, ← WithZero.exp_add]
          simp

/-- **`v(b_1) = 1 - e + δ = η`** (LOp1, l.3193-3194): the linear coefficient
`b_1 = (t/w) dw/dt` of `B` has valuation `exp(-η)`, `η = δ + 1 - e`. (Uses
`combQX_loc_delta_le`.) -/
theorem combQX_locB_coeff_one_val (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (ρ : E →+* PowerSeries E)
    (hρ : combQX_IsTaylorAt E t ρ) :
    P.valuation E (coeff 1 (combQX_locB ρ t (algebraMap 𝕃 E combRD_ww))) =
      WithZero.exp (-combRD_locEta E P) := by
  rw [combQX_locB_coeff_one, map_mul, map_div₀, ht, combRD_loc_val_w,
    combQX_loc_dw_dt_val E P ht ρ hρ, ← WithZero.exp_sub, ← WithZero.exp_add, combRD_locEta]
  congr 1
  ring

/-- A bound `x · v(b_1)^m ≤ M` with `exp(-η) ≤ v(b_1)` gives `x ≤ M · exp(m η)`. -/
theorem combQX_loc_le_exp_of_mul_pow_le {x y M : WithZero (Multiplicative ℤ)} {η : ℤ}
    (hy : WithZero.exp (-η) ≤ y) (m : ℕ) (h : x * y ^ m ≤ M) :
    x ≤ M * WithZero.exp (m * η) := by
  have h1 : x * WithZero.exp (-η) ^ m ≤ M :=
    (mul_le_mul' le_rfl (pow_le_pow_left' hy m)).trans h
  have h2 := mul_le_mul' h1 (le_refl (WithZero.exp (m * η)))
  rw [← WithZero.exp_nsmul, mul_assoc, ← WithZero.exp_add] at h2
  have e : (m • -η) + m * η = 0 := by
    rw [nsmul_eq_mul]
    ring
  rwa [e, WithZero.exp_zero, mul_one] at h2

/-- **The bound for the compositional inverse** (LOp2, l.3202-3206): if `C(0) = 0` and
`B(C(S)) = S`, then `v(c_n) ≥ -(2n - 1)η` for `n ≥ 1`, i.e. `v(c_n) ≤ exp((2n - 1)η)`. (Only
the library's inequality `δ ≥ v(dw/dt)` is used.) -/
theorem combQX_loc_inverse_bound (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (ρ : E →+* PowerSeries E)
    (hρ : combQX_IsTaylorAt E t ρ) (Cs : PowerSeries E) (hC0 : constantCoeff Cs = 0)
    (hBC : (combQX_locB ρ t (algebraMap 𝕃 E combRD_ww)).subst Cs = X) (n : ℕ) (hn : 1 ≤ n) :
    P.valuation E (coeff n Cs) ≤ WithZero.exp ((2 * n - 1) * combRD_locEta E P) := by
  have h := combQX_inverse_bound (P.valuation E) _ Cs hC0 hBC
    (combQX_locB_val_le E P ht ρ hρ) n hn
  have h2 := combQX_loc_le_exp_of_mul_pow_le (combQX_locB_coeff_one_val_ge E P ht ρ hρ) _ h
  rw [one_mul] at h2
  have e : ((2 * n - 1 : ℕ) : ℤ) = 2 * n - 1 := by omega
  rwa [e] at h2

/-- **The local Hasse bound in the coordinate `w`** (LOp3, l.3213-3214): for the Taylor
homomorphism `σ` at `w = 1/x` (`σ h = Σ_j D_w^{[j]} h S^j`), every `h` and `j ≥ 1`,
`v(w^j D_w^{[j]} h) ≤ v(h) · exp((2j - 1)η)`, i.e. `v(w^j D_w^{[j]} h / h) ≥ -(2j - 1)η`.
Proved as in the manuscript: `Σ_j w^j D_w^{[j]} h S^j = Σ_i t^i D_t^{[i]} h C(S)^i` and the
bounds for `C`. (Only the library's inequality `δ ≥ v(dw/dt)` is used.) -/
theorem combQX_loc_hasse_w_bound (P : HeightOneSpectrum ↥(combRD_OE E))
    (σ : E →+* PowerSeries E) (hσ : combQX_IsTaylorAt E (algebraMap 𝕃 E combRD_ww) σ) (h : E)
    (j : ℕ) (hj : 1 ≤ j) :
    P.valuation E (algebraMap 𝕃 E combRD_ww ^ j * coeff j (σ h)) ≤
      P.valuation E h * WithZero.exp ((2 * j - 1) * combRD_locEta E P) := by
  obtain ⟨t, ht⟩ := combRD_loc_exists_uniformizer E P
  obtain ⟨ρ, hρ⟩ := combQX_loc_taylor_exists_unif E P ht
  have hw0 : algebraMap 𝕃 E combRD_ww ≠ 0 := combQX_loc_w_ne_zero E
  have hb1 := combQX_locB_coeff_one_val_ge E P ht ρ hρ
  have hb1ne : coeff 1 (combQX_locB ρ t (algebraMap 𝕃 E combRD_ww)) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hb1
    exact absurd hb1 (not_le.mpr WithZero.exp_pos)
  obtain ⟨Cs, hC0, hBC⟩ := combQX_inverse_exists (combQX_locB ρ t (algebraMap 𝕃 E combRD_ww))
    (combQX_locB_constantCoeff ρ hρ hw0) hb1ne
  have hid := combQX_loc_subst_identity E ρ hρ σ hσ Cs hC0 hBC h
  have hH : ∀ i, P.valuation E (coeff i (combQX_normTaylor ρ t h)) ≤ P.valuation E h := by
    intro i
    rw [combQX_normTaylor_coeff, map_mul, map_pow, ht, ← WithZero.exp_nsmul]
    calc WithZero.exp (i • (-1 : ℤ)) * P.valuation E (coeff i (ρ h))
        ≤ WithZero.exp (i • (-1 : ℤ)) * (P.valuation E h * WithZero.exp (i : ℤ)) :=
          mul_le_mul' le_rfl (combQX_taylorAt_val_le E P ht ρ hρ h i)
      _ = P.valuation E h * (WithZero.exp (i • (-1 : ℤ)) * WithZero.exp (i : ℤ)) := by
          rw [mul_left_comm]
      _ = P.valuation E h := by
          rw [← WithZero.exp_add]
          simp
  have hbound := combQX_subst_inverse_bound (P.valuation E) _ Cs
    (combQX_normTaylor ρ t h) hC0 hBC (combQX_locB_val_le E P ht ρ hρ) _ hH j hj
  have hcoeff : coeff j ((combQX_normTaylor ρ t h).subst Cs) =
      algebraMap 𝕃 E combRD_ww ^ j * coeff j (σ h) := by
    have h1 := congrArg (coeff j) hid
    rw [combQX_normTaylor_coeff] at h1
    exact h1.symm
  rw [hcoeff] at hbound
  have h2 := combQX_loc_le_exp_of_mul_pow_le hb1 _ hbound
  have e : ((2 * j - 1 : ℕ) : ℤ) = 2 * j - 1 := by omega
  rwa [e] at h2

end

end Ising3D
