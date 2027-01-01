import Ising.PaperI.Arithmetic.Ramification.Relative
import Ising.PaperI.Arithmetic.Ramification.LocalHasse

/-!
# `eq:basebound` as the manuscript derives it: glue (`lem:local` + `lem:diff`, l.1950-1956)

The manuscript obtains `eq:basebound` for `L_d = artTower_Ly n` (`d = 2ⁿ`, coordinate `y`) by
"invoking Lemma `lem:local` at the infinite place of `L_d` and dividing the resulting integral
valuation bound by `d`":

  `pole_∞(y^j D_y^{[j]} h / h) ≤ (2j - 1)(δ̃_d + 1 - d)/d ≤ (2j - 1)(2d + 1) ≤ (4d + 2) j`,

`δ̃_d = combRD_deltaInf ↥(artTower_Ly n)` the different exponent of `L_d/𝔽₂(y)` at infinity
(Mathlib's `differentIdeal`). In norm units (`V = -deg N_{L_d/𝔽₂(y)} = d · (-pole_∞)`,
`artTowerC3_V`; `V = ord_P` by `combRD_norm_bridge`) the intermediate bound is

  (4a)  `V(y^j D^{[j]} h / h) ≥ -(2j - 1)(δ̃_d + 1 - d)`,

and the final bound is (4b) `V(y^j D^{[j]} h / h) ≥ -d (4d + 2) j`. The final statements are in
`CombQIBaseBound.lean`. This file contains everything that does not use the different:

* `combQI_slope_chain`: `(2j-1)(δ̃_d + 1 - d) ≤ (2j-1) d (2d+1) ≤ d (4d+2) j` (from
  `combRD_deltaTilde_le`, i.e. `δ̃_d ≤ 4δ_d ≤ 2d² + 2d - 4`); also valid if `δ̃_d + 1 - d < 0`;
* `combQI_basebound_of_local`, `combQI_basebound_norm_of_local`: (4b) and its norm-degree form
  from (4a);
* `combQI_local_at_infty_of_delta_ge`: (4a) from the single input `δ̃_d ≥ ord_P(dw/dt)`
  (`w = 1/y`, `t` a uniformiser at infinity, `dw/dt = b²` for `w = a² + b² t`), the global
  analogue of the library's local `combRD_loc_delta_ge` (proved in `CombQIBaseBoundDiff.lean`).

How `lem:local` is invoked. The library's proof of `lem:local` (`combRD_lem_local_val`) is the
valuation-algebra induction `combRD_hasse_core`, which does not use completeness. It is applied
here to the global field `L_d` with the valuation of its place at infinity, instead of to the
completion: the hypotheses are the Taylor homomorphism of `L_d` (`combQI_Ly_taylor`, the
restriction of `modTwoLaurentTaylor`, so its coefficients are `artTowerC3_D`), `y^j D^{[j]} w = w`
(`combQI_Ly_taylor_inv`), the `p`-basis `L_d = L_d² ⊕ L_d² t` (`combQI_Ly_pbasis`,
`combQI_Ly_val_pbasis`), `ord_P(w) = d` and `δ̃_d ≥ ord_P(dw/dt)`. Passing through the completion
`E` of `L_d` at infinity and `combRD_lem_local` would need in addition the construction of `E`
as a finite separable extension of `𝔽₂((1/y))` and the equality of the global and the local
different exponent (base change of the different to the completion, absent from Mathlib).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries IsDedekindDomain

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-! ## The arithmetic of the slope -/

/-- **The chain of l.1952-1955 in norm units** (multiplied by `d = 2ⁿ`): for `j ≥ 1`,
`(2j-1)(δ̃_d + 1 - d) ≤ (2j-1) · d(2d+1) ≤ d(4d+2) j`, from `δ̃_d ≤ 4δ_d ≤ 2d² + 2d - 4`
(`combRD_deltaTilde_le`). No sign condition on `δ̃_d + 1 - d` is needed. -/
theorem combQI_slope_chain (n j : ℕ) (hj : 1 ≤ j) :
    (2 * j - 1 : ℤ) * ((combRD_deltaInf ↥(artTower_Ly n) : ℤ) + 1 - 2 ^ n) ≤
        (2 * j - 1) * (2 ^ n * (2 * 2 ^ n + 1)) ∧
      (2 * j - 1 : ℤ) * (2 ^ n * (2 * 2 ^ n + 1)) ≤ 2 ^ n * (4 * 2 ^ n + 2) * j := by
  obtain ⟨h1, h2⟩ := combRD_deltaTilde_le n
  have hle : (combRD_deltaInf ↥(artTower_Ly n) : ℤ) + 4 ≤ 2 * (2 ^ n) ^ 2 + 2 * 2 ^ n := by
    exact_mod_cast (show combRD_deltaInf ↥(artTower_Ly n) + 4 ≤ 2 * (2 ^ n) ^ 2 + 2 * 2 ^ n
      by omega)
  have hd : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hjz : (1 : ℤ) ≤ j := by exact_mod_cast hj
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith
  · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 2 ^ n) (by linarith : (0 : ℤ) ≤ 2 * 2 ^ n + 1)]

/-! ## From the intermediate bound (4a) to `eq:basebound` (4b) -/

/-- `L_d` is closed under the Euler operators: `y^j D^{[j]} h / h ∈ L_d` for `h ∈ L_d`. -/
theorem combQI_euler_mem (n : ℕ) {h : Ω} (hh : h ∈ artTower_Ly n) (j : ℕ) :
    algebraMap 𝔽 Ω RatFunc.X ^ j * artTowerC3_D j h / h ∈ artTower_Ly n := by
  obtain ⟨η, -, -, -, hC, -⟩ := artTowerC3_level n
  exact div_mem (mul_mem (pow_mem (IntermediateField.algebraMap_mem _ _) j) (hC h hh j)) hh

/-- **`eq:basebound` from the intermediate bound of l.1952** (norm units): if
`V(y^j D^{[j]} h / h) ≥ -(2j-1)(δ̃_d + 1 - d)` for all `h ∈ L_d^×`, `j ≥ 1`, then
`V(y^j D^{[j]} h / h) ≥ -d (4d+2) j`, i.e. `pole_∞(y^j D_y^{[j]} h / h) ≤ (4d+2) j`. -/
theorem combQI_basebound_of_local (n : ℕ)
    (hloc : ∀ h ∈ artTower_Ly n, h ≠ 0 → ∀ j : ℕ, 1 ≤ j →
      artTowerC3_Ge (artTower_Ly n) (algebraMap 𝔽 Ω RatFunc.X ^ j * artTowerC3_D j h / h)
        (-(2 * j - 1) * ((combRD_deltaInf ↥(artTower_Ly n) : ℤ) + 1 - 2 ^ n))) :
    ∀ h ∈ artTower_Ly n, h ≠ 0 → ∀ j : ℕ, 1 ≤ j →
      artTowerC3_Ge (artTower_Ly n) (algebraMap 𝔽 Ω RatFunc.X ^ j * artTowerC3_D j h / h)
        (-(2 ^ n * (4 * 2 ^ n + 2) * j)) := by
  intro h hh h0 j hj
  refine artTowerC3_Ge_mono (hloc h hh h0 j hj) ?_
  obtain ⟨h1, h2⟩ := combQI_slope_chain n j hj
  linarith

/-- **`eq:basebound`, norm-degree form, from the intermediate bound**: for every `h ∈ L_d^×`
and `j ≥ 1`, `deg N_{L_d/𝔽₂(y)}(y^j D^{[j]} h / h) ≤ d (4d+2) j` (the shape of the library's
`artIndep_basebound`, there only for unit power series `h`). -/
theorem combQI_basebound_norm_of_local (n : ℕ)
    (hloc : ∀ h ∈ artTower_Ly n, h ≠ 0 → ∀ j : ℕ, 1 ≤ j →
      artTowerC3_Ge (artTower_Ly n) (algebraMap 𝔽 Ω RatFunc.X ^ j * artTowerC3_D j h / h)
        (-(2 * j - 1) * ((combRD_deltaInf ↥(artTower_Ly n) : ℤ) + 1 - 2 ^ n)))
    {h : Ω} (hh : h ∈ artTower_Ly n) (h0 : h ≠ 0) {j : ℕ} (hj : 1 ≤ j)
    (hjm : algebraMap 𝔽 Ω RatFunc.X ^ j * artTowerC3_D j h / h ∈ artTower_Ly n) :
    (Algebra.norm 𝔽 (⟨_, hjm⟩ : artTower_Ly n)).intDegree ≤ 2 ^ n * (4 * 2 ^ n + 2) * j := by
  have hV := artTowerC3_V_def (artTower_Ly n) hjm
  rcases combQI_basebound_of_local n hloc h hh h0 j hj with hz | hge
  · have e : (⟨_, hjm⟩ : artTower_Ly n) = 0 := Subtype.ext hz
    rw [e, Algebra.norm_zero, RatFunc.intDegree_zero]
    positivity
  · rw [hV] at hge
    linarith

/-! ## The field `L_d` with its place at infinity -/

/-- `L_d` has characteristic two. -/
theorem combQI_Ly_charP (n : ℕ) : CharP ↥(artTower_Ly n) 2 := by
  have : CharP 𝔽 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) 𝔽).injective 2
  exact charP_of_injective_algebraMap (algebraMap 𝔽 ↥(artTower_Ly n)).injective 2

/-- **The Taylor homomorphism of `L_d`** (the Hasse derivatives `D_y^{[j]}` on `L_d`): the
restriction of the Taylor shift of `𝔽₂((y))` to `L_d`, which is closed under Hasse derivatives.
Its coefficients are `artTowerC3_D`. -/
theorem combQI_Ly_taylor (n : ℕ) :
    ∃ τ : ↥(artTower_Ly n) →+* PowerSeries ↥(artTower_Ly n), ∀ (g : ↥(artTower_Ly n)) (j : ℕ),
      ((coeff j (τ g) : ↥(artTower_Ly n)) : Ω) = artTowerC3_D j (g : Ω) := by
  obtain ⟨η, -, -, -, hC, -⟩ := artTowerC3_level n
  let φ : PowerSeries ↥(artTower_Ly n) →+* PowerSeries Ω :=
    PowerSeries.map (algebraMap ↥(artTower_Ly n) Ω)
  have hφ : Function.Injective φ :=
    PowerSeries.map_injective _ (algebraMap ↥(artTower_Ly n) Ω).injective
  let T : ↥(artTower_Ly n) → PowerSeries ↥(artTower_Ly n) := fun g ↦
    PowerSeries.mk fun j ↦ ⟨artTowerC3_D j (g : Ω), hC g g.2 j⟩
  have hT : ∀ g, φ (T g) = modTwoLaurentTaylor (g : Ω) := by
    intro g
    ext j
    simp only [φ, T, coeff_map, coeff_mk]
    rfl
  refine ⟨{ toFun := T, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ },
    fun g j ↦ ?_⟩
  · apply hφ
    rw [hT, φ.map_one]
    exact modTwoLaurentTaylor.map_one
  · intro a b
    apply hφ
    rw [hT, φ.map_mul, hT, hT]
    exact modTwoLaurentTaylor.map_mul _ _
  · apply hφ
    rw [hT, φ.map_zero]
    exact modTwoLaurentTaylor.map_zero
  · intro a b
    apply hφ
    rw [hT, φ.map_add, hT, hT]
    exact modTwoLaurentTaylor.map_add _ _
  · change ((coeff j (T g) : ↥(artTower_Ly n)) : Ω) = _
    simp only [T, coeff_mk]

/-- The Taylor homomorphism of `L_d` lifts the identity and sends `y` to `y + Z`. -/
theorem combQI_Ly_taylor_spec (n : ℕ) (τ : ↥(artTower_Ly n) →+* PowerSeries ↥(artTower_Ly n))
    (hτ : ∀ (g : ↥(artTower_Ly n)) (j : ℕ),
      ((coeff j (τ g) : ↥(artTower_Ly n)) : Ω) = artTowerC3_D j (g : Ω)) :
    (∀ g, constantCoeff (τ g) = g) ∧
      τ (algebraMap 𝔽 ↥(artTower_Ly n) RatFunc.X) =
        C (algebraMap 𝔽 ↥(artTower_Ly n) RatFunc.X) + X := by
  constructor
  · intro g
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply, hτ, artTowerC3_D_zero]
  · refine PowerSeries.ext fun j ↦ Subtype.ext ?_
    rw [hτ, LinearMap.map_add, coeff_C, coeff_X]
    have hy : ((algebraMap 𝔽 ↥(artTower_Ly n) RatFunc.X : ↥(artTower_Ly n)) : Ω) =
        HahnSeries.single (1 : ℤ) (1 : ZMod 2) := modTwo_algebraMap_X
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [artTowerC3_D_zero]
      simp only [↓reduceIte, zero_ne_one, add_zero]
    · rw [hy, artTowerC3_D_X j hj]
      have hj0 : j ≠ 0 := by omega
      simp only [hj0, ↓reduceIte, zero_add]
      split_ifs <;> rfl

/-- `y^j D_y^{[j]} w = w` for `w = 1/y` on `L_d` (in characteristic two,
`D_y^{[j]} y⁻¹ = y^{-j-1}`). -/
theorem combQI_Ly_taylor_inv (n : ℕ) (τ : ↥(artTower_Ly n) →+* PowerSeries ↥(artTower_Ly n))
    (hτ : ∀ (g : ↥(artTower_Ly n)) (j : ℕ),
      ((coeff j (τ g) : ↥(artTower_Ly n)) : Ω) = artTowerC3_D j (g : Ω)) (j : ℕ) :
    algebraMap 𝔽 ↥(artTower_Ly n) RatFunc.X ^ j *
        coeff j (τ (algebraMap 𝔽 ↥(artTower_Ly n) RatFunc.X)⁻¹) =
      (algebraMap 𝔽 ↥(artTower_Ly n) RatFunc.X)⁻¹ := by
  have := combQI_Ly_charP n
  have h2 : (2 : ↥(artTower_Ly n)) = 0 := CharTwo.two_eq_zero
  set y : ↥(artTower_Ly n) := algebraMap 𝔽 ↥(artTower_Ly n) RatFunc.X with hy
  have hy0 : y ≠ 0 := by
    rw [hy, map_ne_zero]
    exact RatFunc.X_ne_zero
  have hxw : y * y⁻¹ = 1 := mul_inv_cancel₀ hy0
  have hprod : (C y + X) * τ y⁻¹ = 1 := by
    rw [← (combQI_Ly_taylor_spec n τ hτ).2, ← map_mul, hxw, map_one]
  induction j with
  | zero =>
    have h0 := congrArg constantCoeff hprod
    rw [RingHom.map_mul, RingHom.map_add, constantCoeff_C, constantCoeff_X, add_zero,
      RingHom.map_one] at h0
    rw [pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply]
    linear_combination y⁻¹ * h0 - constantCoeff (τ y⁻¹) * hxw
  | succ j ih =>
    have h1 := congrArg (coeff (j + 1)) hprod
    rw [add_mul, LinearMap.map_add, coeff_C_mul, coeff_succ_X_mul, coeff_one,
      ite_eq_right (Nat.succ_ne_zero j)] at h1
    calc y ^ (j + 1) * coeff (j + 1) (τ y⁻¹)
        = y ^ j * (y * coeff (j + 1) (τ y⁻¹)) := by ring
      _ = y ^ j * coeff j (τ y⁻¹) := by
          congr 1
          linear_combination h1 - coeff j (τ y⁻¹) * h2
      _ = y⁻¹ := ih

/-- If every rational function is `a² + b² u` with `a, b ∈ L_d`, then so is every element of
`L_d` (these elements form a subfield containing `𝔽₂(y)` and `α²` for a primitive element `α`,
and `𝔽₂(y)(α²) = 𝔽₂(y)(α) = L_d` by separability). -/
theorem combQI_Ly_pbasis_of_base (n : ℕ) (u : ↥(artTower_Ly n))
    (hu : ∀ r : 𝔽, ∃ a b : ↥(artTower_Ly n),
      algebraMap 𝔽 ↥(artTower_Ly n) r = a ^ 2 + b ^ 2 * u) (g : ↥(artTower_Ly n)) :
    ∃ a b : ↥(artTower_Ly n), g = a ^ 2 + b ^ 2 * u := by
  have := combQI_Ly_charP n
  have h2 : (2 : ↥(artTower_Ly n)) = 0 := CharTwo.two_eq_zero
  let S : Subalgebra 𝔽 ↥(artTower_Ly n) :=
    { carrier := {x | ∃ a b : ↥(artTower_Ly n), x = a ^ 2 + b ^ 2 * u}
      mul_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        exact ⟨a * c + b * d * u, a * d + b * c, by
          linear_combination (-(2 * a * b * c * d * u)) * h2⟩
      add_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        exact ⟨a + c, b + d, by linear_combination (-(a * c) - b * d * u) * h2⟩
      algebraMap_mem' := hu }
  let T : IntermediateField 𝔽 ↥(artTower_Ly n) := S.toIntermediateField (by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨a * (a ^ 2 + b ^ 2 * u)⁻¹, b * (a ^ 2 + b ^ 2 * u)⁻¹, ?_⟩
    rcases eq_or_ne (a ^ 2 + b ^ 2 * u) 0 with h | h
    · rw [h]
      simp
    · field_simp)
  have : CharP 𝔽 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) 𝔽).injective 2
  have : ExpChar 𝔽 2 := ExpChar.prime Nat.prime_two
  obtain ⟨α, hα⟩ := Field.exists_primitive_element 𝔽 ↥(artTower_Ly n)
  have hadj := IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable 𝔽
    ↥(artTower_Ly n) (Algebra.IsSeparable.isSeparable 𝔽 α) 2 1
  rw [pow_one, hα] at hadj
  have hle : IntermediateField.adjoin 𝔽 {α ^ 2} ≤ T :=
    IntermediateField.adjoin_simple_le_iff.2 ⟨α, 0, by ring⟩
  rw [← hadj] at hle
  exact hle IntermediateField.mem_top

/-- **`p`-basis of `L_d`.** For a uniformiser `t` of the place at infinity, every element of
`L_d` is `a² + b² t` (`L_d = L_d² ⊕ L_d² t`): `𝔽₂(y) = 𝔽₂(y)² ⊕ 𝔽₂(y)² y`
(`combI_ratFunc_decomp`), `L_d = L_d² 𝔽₂(y)` by separability, and `t` is not a square (odd
valuation). -/
theorem combQI_Ly_pbasis (n : ℕ) (P : HeightOneSpectrum ↥(combRD_Binf ↥(artTower_Ly n)))
    {t : ↥(artTower_Ly n)} (ht : P.valuation ↥(artTower_Ly n) t = WithZero.exp (-1))
    (g : ↥(artTower_Ly n)) : ∃ a b : ↥(artTower_Ly n), g = a ^ 2 + b ^ 2 * t := by
  have := combQI_Ly_charP n
  have h2 : (2 : ↥(artTower_Ly n)) = 0 := CharTwo.two_eq_zero
  set y : ↥(artTower_Ly n) := algebraMap 𝔽 ↥(artTower_Ly n) RatFunc.X with hy
  have hw : ∀ r : 𝔽, ∃ a b : ↥(artTower_Ly n),
      algebraMap 𝔽 ↥(artTower_Ly n) r = a ^ 2 + b ^ 2 * y := by
    intro r
    obtain ⟨e, f, rfl⟩ := combI_ratFunc_decomp r
    exact ⟨algebraMap 𝔽 _ e, algebraMap 𝔽 _ f, by simp [hy, mul_comm]⟩
  obtain ⟨c, d, hcd⟩ := combQI_Ly_pbasis_of_base n y hw t
  have hd : d ≠ 0 := by
    rintro rfl
    apply combRD_locPlace_sq_ne (x := P.valuation ↥(artTower_Ly n) c) (y := 1)
      (Or.inr one_ne_zero)
    rw [one_pow, one_mul, ← ht, hcd, zero_pow two_ne_zero, zero_mul, add_zero, map_pow]
  have hdd : d⁻¹ * d = 1 := inv_mul_cancel₀ hd
  have hyt : y = (c * d⁻¹) ^ 2 + d⁻¹ ^ 2 * t := by
    rw [hcd]
    linear_combination (-(c ^ 2 * d⁻¹ ^ 2)) * h2 + (-(y * (1 + d⁻¹ * d))) * hdd
  apply combQI_Ly_pbasis_of_base n t _ g
  intro r
  obtain ⟨a, b, hab⟩ := hw r
  refine ⟨a + b * c * d⁻¹, b * d⁻¹, ?_⟩
  rw [hab, hyt]
  linear_combination (-(a * b * c * d⁻¹)) * h2

/-- **No cancellation in the `p`-basis decomposition of `L_d`**:
`v_P(a² + b² t) = max(v_P(a)², v_P(b)² v_P(t))` (the two exponents have different parity). -/
theorem combQI_Ly_val_pbasis (n : ℕ) (P : HeightOneSpectrum ↥(combRD_Binf ↥(artTower_Ly n)))
    {t : ↥(artTower_Ly n)} (ht : P.valuation ↥(artTower_Ly n) t = WithZero.exp (-1))
    (a b : ↥(artTower_Ly n)) :
    P.valuation ↥(artTower_Ly n) (a ^ 2 + b ^ 2 * t) =
      max (P.valuation ↥(artTower_Ly n) a ^ 2)
        (P.valuation ↥(artTower_Ly n) b ^ 2 * P.valuation ↥(artTower_Ly n) t) := by
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    simp
  have hne : P.valuation ↥(artTower_Ly n) a ^ 2 ≠
      P.valuation ↥(artTower_Ly n) b ^ 2 * P.valuation ↥(artTower_Ly n) t := by
    rw [ht]
    apply combRD_locPlace_sq_ne
    rcases not_and_or.1 hab with h | h
    · exact Or.inl ((Valuation.ne_zero_iff _).2 h)
    · exact Or.inr ((Valuation.ne_zero_iff _).2 h)
  rw [← map_pow, ← map_pow, ← map_mul] at hne ⊢
  exact Valuation.map_add_of_distinct_val _ hne

/-- The valuation of the place at infinity of `L_d` is the norm valuation:
`v_P(c) = exp(-V(c))` for `c ∈ L_d^×` (`combRD_norm_val` with the data of
`combI2_diff_infty_aux`). -/
theorem combQI_Ly_val (n : ℕ) (P : HeightOneSpectrum ↥(combRD_Binf ↥(artTower_Ly n)))
    (c : ↥(artTower_Ly n)) (hc : c ≠ 0) :
    P.valuation ↥(artTower_Ly n) c = WithZero.exp (-artTowerC3_V (artTower_Ly n) (c : Ω)) := by
  obtain ⟨hU, hval, -, hx⟩ := combI2_diff_infty_aux n
  refine combRD_norm_val _ hU hval ?_ P c hc
  rw [hx, (artIndep_S_basis n).1]
  push_cast
  ring

/-- `ord_P(1/y) = d`: `v_P(y⁻¹) = exp(-2ⁿ)` at the place at infinity of `L_d`. -/
theorem combQI_Ly_val_inv (n : ℕ) (P : HeightOneSpectrum ↥(combRD_Binf ↥(artTower_Ly n))) :
    P.valuation ↥(artTower_Ly n) (algebraMap 𝔽 ↥(artTower_Ly n) RatFunc.X)⁻¹ =
      WithZero.exp (-((2 ^ n : ℕ) : ℤ)) := by
  have hy0 : algebraMap 𝔽 ↥(artTower_Ly n) RatFunc.X ≠ 0 := by
    rw [map_ne_zero]
    exact RatFunc.X_ne_zero
  rw [map_inv₀, combQI_Ly_val n P _ hy0,
    show ((algebraMap 𝔽 ↥(artTower_Ly n) RatFunc.X : ↥(artTower_Ly n)) : Ω) =
      algebraMap 𝔽 Ω RatFunc.X from rfl, combI_V_y, ← WithZero.exp_neg]
  push_cast
  ring_nf

/-! ## The intermediate bound (4a) from the different bound -/

/-- `δ̃_d ≥ d - 1` (Dedekind's different theorem at the totally ramified place at infinity),
derived from the different bound `δ̃_d ≥ ord_P(dw/dt)`: `d = ord_P(w) ≤ ord_P(b² t)` for
`w = a² + b² t`. -/
theorem combQI_Ly_eta_nonneg_of_delta_ge (n : ℕ)
    (hδ : ∀ (P : HeightOneSpectrum ↥(combRD_Binf ↥(artTower_Ly n))) (t a b : ↥(artTower_Ly n)),
      P.valuation ↥(artTower_Ly n) t = WithZero.exp (-1) →
      (algebraMap 𝔽 ↥(artTower_Ly n) RatFunc.X)⁻¹ = a ^ 2 + b ^ 2 * t →
      WithZero.exp (-(combRD_deltaInf ↥(artTower_Ly n) : ℤ)) ≤
        P.valuation ↥(artTower_Ly n) (b ^ 2)) :
    2 ^ n ≤ combRD_deltaInf ↥(artTower_Ly n) + 1 := by
  obtain ⟨P, -, -⟩ := combRD_Ly_infty n
  obtain ⟨t, ht⟩ := P.valuation_exists_uniformizer ↥(artTower_Ly n)
  obtain ⟨aw, bw, hw⟩ := combQI_Ly_pbasis n P ht (algebraMap 𝔽 ↥(artTower_Ly n) RatFunc.X)⁻¹
  have h1 := hδ P t aw bw ht hw
  rw [map_pow] at h1
  have h2 := combQI_Ly_val_inv n P
  rw [hw, combQI_Ly_val_pbasis n P ht, ht] at h2
  have h3 : WithZero.exp (-(combRD_deltaInf ↥(artTower_Ly n) : ℤ)) * WithZero.exp (-1) ≤
      WithZero.exp (-((2 ^ n : ℕ) : ℤ)) := by
    rw [← h2]
    exact (mul_le_mul' h1 le_rfl).trans (le_max_right _ _)
  rw [← WithZero.exp_add, WithZero.exp_le_exp] at h3
  have h4 : ((2 ^ n : ℕ) : ℤ) ≤ (combRD_deltaInf ↥(artTower_Ly n) : ℤ) + 1 := by linarith
  exact_mod_cast h4

/-- **The intermediate bound of l.1952 from the different bound.** Assume `δ̃_d ≥ ord_P(dw/dt)`
at the place at infinity of `L_d` (`w = 1/y`, `t` a uniformiser, `dw/dt = b²` for
`w = a² + b² t`). Then for every `h ∈ L_d^×` and `j ≥ 1`, `y^j D_y^{[j]} h / h` is `0` or
`V(y^j D_y^{[j]} h / h) ≥ -(2j - 1)(δ̃_d + 1 - d)`, `δ̃_d` the true different exponent of
`L_d/𝔽₂(y)` at infinity: the core induction `combRD_hasse_core` of `lem:local`, applied to
`L_d` with the valuation of its place at infinity. -/
theorem combQI_local_at_infty_of_delta_ge (n : ℕ)
    (hδ : ∀ (P : HeightOneSpectrum ↥(combRD_Binf ↥(artTower_Ly n))) (t a b : ↥(artTower_Ly n)),
      P.valuation ↥(artTower_Ly n) t = WithZero.exp (-1) →
      (algebraMap 𝔽 ↥(artTower_Ly n) RatFunc.X)⁻¹ = a ^ 2 + b ^ 2 * t →
      WithZero.exp (-(combRD_deltaInf ↥(artTower_Ly n) : ℤ)) ≤
        P.valuation ↥(artTower_Ly n) (b ^ 2)) :
    ∀ h ∈ artTower_Ly n, h ≠ 0 → ∀ j : ℕ, 1 ≤ j →
      artTowerC3_Ge (artTower_Ly n) (algebraMap 𝔽 Ω RatFunc.X ^ j * artTowerC3_D j h / h)
        (-(2 * j - 1) * ((combRD_deltaInf ↥(artTower_Ly n) : ℤ) + 1 - 2 ^ n)) := by
  intro h hh h0 j hj
  have := combQI_Ly_charP n
  obtain ⟨P, -, -⟩ := combRD_Ly_infty n
  obtain ⟨τ, hτ⟩ := combQI_Ly_taylor n
  obtain ⟨hτ0, -⟩ := combQI_Ly_taylor_spec n τ hτ
  obtain ⟨t, ht⟩ := P.valuation_exists_uniformizer ↥(artTower_Ly n)
  set y : ↥(artTower_Ly n) := algebraMap 𝔽 ↥(artTower_Ly n) RatFunc.X with hy
  have hyΩ : (y : Ω) = algebraMap 𝔽 Ω RatFunc.X := rfl
  have hy0 : y ≠ 0 := by
    rw [hy, map_ne_zero]
    exact RatFunc.X_ne_zero
  obtain ⟨aw, bw, hw⟩ := combQI_Ly_pbasis n P ht y⁻¹
  let σ : ↥(artTower_Ly n) →+* PowerSeries ↥(artTower_Ly n) := (PowerSeries.rescale y).comp τ
  have hσj : ∀ g (i : ℕ), coeff i (σ g) = y ^ i * coeff i (τ g) := fun g i ↦ by
    simp [σ, coeff_rescale]
  have hσ0 : ∀ g, constantCoeff (σ g) = g := fun g ↦ by
    rw [← coeff_zero_eq_constantCoeff_apply, hσj, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, hτ0]
  have hσw : ∀ i, coeff i (σ y⁻¹) = y⁻¹ := fun i ↦ by
    rw [hσj]
    exact combQI_Ly_taylor_inv n τ hτ i
  have key := combRD_hasse_core (P.valuation ↥(artTower_Ly n)) σ hσ0 ht
    (combQI_Ly_pbasis n P ht) (combQI_Ly_val_pbasis n P ht) hσw hw (2 ^ n)
    (combRD_deltaInf ↥(artTower_Ly n)) (combQI_Ly_val_inv n P) (hδ P t aw bw ht hw)
    (combQI_Ly_eta_nonneg_of_delta_ge n hδ) ⟨h, hh⟩ j hj
  rw [hσj] at key
  by_cases hD0 : artTowerC3_D j h = 0
  · left
    rw [hD0, mul_zero, zero_div]
  right
  have hDK : coeff j (τ ⟨h, hh⟩) ≠ 0 := by
    intro hz
    apply hD0
    have := hτ ⟨h, hh⟩ j
    rw [hz] at this
    exact this.symm
  have hh0 : (⟨h, hh⟩ : ↥(artTower_Ly n)) ≠ 0 := fun hz ↦ h0 (congrArg Subtype.val hz)
  have hx0 : y ^ j * coeff j (τ ⟨h, hh⟩) ≠ 0 := mul_ne_zero (pow_ne_zero j hy0) hDK
  have hxΩ : ((y ^ j * coeff j (τ ⟨h, hh⟩) : ↥(artTower_Ly n)) : Ω) =
      algebraMap 𝔽 Ω RatFunc.X ^ j * artTowerC3_D j h := by
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hτ, hyΩ]
  rw [combQI_Ly_val n P _ hx0, combQI_Ly_val n P _ hh0, ← WithZero.exp_add, WithZero.exp_le_exp,
    hxΩ] at key
  have hxK : algebraMap 𝔽 Ω RatFunc.X ^ j * artTowerC3_D j h ∈ artTower_Ly n := by
    rw [← hxΩ]
    exact (y ^ j * coeff j (τ ⟨h, hh⟩)).2
  have hxne : algebraMap 𝔽 Ω RatFunc.X ^ j * artTowerC3_D j h ≠ 0 := by
    rw [← hxΩ]
    exact fun hz ↦ hx0 (Subtype.ext hz)
  rw [artTowerC3_V_div hxK hh hxne h0]
  push_cast at key
  linarith

end

end Ising3D
