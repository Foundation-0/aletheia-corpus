import Ising.PaperI.Isotropic.Independence.HilbertAlg

/-!
# Lemma `lem:hilbert`, first part of the proof, in the field `ℚ⸨z⸩` with `d/dz` (audit HIp1)

The proof of Lemma `lem:hilbert` of the combined manuscript (tex l.2222-2240) works in the
field `ℚ⸨z⸩` with the derivation `∂ = d/dz` and `h = g'/g` for `g ∈ 1 + zℤ⟦z⟧`. The library
states that passage for an abstract field of characteristic zero with a derivation `D` over `ℚ`
and an element `z` with `D z = 1`, transcendental over `ℚ` (`combQI_hilbert_algebra_of_trdeg`
in `CombQIHilbertAlg.lean`). This file instantiates it at the manuscript's objects (audit HIp1).

* `combQ2X_laurentDeriv`: `d/dz` on `ℚ⸨z⸩` as a `Derivation`; it is Mathlib's linear map
  `LaurentSeries.derivative ℚ` (`combQ2X_laurentDeriv_apply`), whose Leibniz rule
  `combQ2X_hi_deriv_mul` is proved here by writing `x = z^a F`, `y = z^b G` with power series
  `F, G` (`combQ2X_hi_deriv_single_mul`, `combQ2X_hi_deriv_ofPowerSeries`).
* `combQ2X_laurentDeriv_coe`, `combQ2X_laurentDeriv_z`, `combQ2X_z_transcendental`: `d/dz` is the
  formal derivative on `ℚ⟦z⟧`, `dz/dz = 1`, and `z` is transcendental over `ℚ`.
* `combQ2X_logDeriv`: `h = g'/g`, with `g h = g'` (`combQ2X_logDeriv_spec`) and
  `h^{(j)} = (g'/g)^{(j)}` computed in `ℚ⟦z⟧` (`combQ2X_logDeriv_iterate`).
* `combQ2X_hilbert_algebra_laurent`: the first part of the proof of `lem:hilbert` (minimal
  index `r₀ ≤ r`, relation `Q` with nonzero separant `s`, the formula for `h^{(r₀+1)}`, the
  algebra `A = ℚ[z, h, …, h^{(r₀)}, s⁻¹]` with `∂A ⊆ A` and `trdeg_ℚ A = r₀ + 1 ≤ r + 1`) in
  `ℚ⸨z⸩` with `∂ = d/dz`, under the hypothesis `trdeg_{ℚ(z)} ℚ(z)⟨h⟩ ≤ r` as written. As in the
  abstract statement, `dim A` is stated as the transcendence degree of `A` over `ℚ`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries

/-- `ℚ⸨z⸩` has characteristic zero. -/
instance combQ2X_laurent_charZero : CharZero (LaurentSeries ℚ) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (LaurentSeries ℚ)).injective

/-- The coefficients of the derivative of a Laurent series over `ℚ`:
`(x')ₙ = (n + 1) x_{n+1}`. -/
theorem combQ2X_hi_deriv_coeff (x : LaurentSeries ℚ) (n : ℤ) :
    (LaurentSeries.derivative ℚ x).coeff n = ((n : ℚ) + 1) * x.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, zsmul_eq_mul,
    Ring.choose_one_right]
  push_cast
  rfl

/-- The coefficients of `z^b y` in `ℚ⸨z⸩`: `(z^b y)ₘ = y_{m-b}`. -/
theorem combQ2X_hi_coeff_single_mul (b m : ℤ) (y : LaurentSeries ℚ) :
    (HahnSeries.single b (1 : ℚ) * y).coeff m = y.coeff (m - b) := by
  have h := HahnSeries.coeff_single_mul_add (r := (1 : ℚ)) (x := y) (a := m - b) (b := b)
  rwa [sub_add_cancel, one_mul] at h

/-- The derivative of `z^a w` in `ℚ⸨z⸩` is `a z^{a-1} w + z^a w'`. -/
theorem combQ2X_hi_deriv_single_mul (a : ℤ) (w : LaurentSeries ℚ) :
    LaurentSeries.derivative ℚ (HahnSeries.single a (1 : ℚ) * w) =
      HahnSeries.C (a : ℚ) * (HahnSeries.single (a - 1) (1 : ℚ) * w) +
        HahnSeries.single a (1 : ℚ) * LaurentSeries.derivative ℚ w := by
  ext n
  rw [combQ2X_hi_deriv_coeff, combQ2X_hi_coeff_single_mul, HahnSeries.coeff_add,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, combQ2X_hi_coeff_single_mul,
    combQ2X_hi_coeff_single_mul, combQ2X_hi_deriv_coeff, smul_eq_mul]
  have e1 : n + 1 - a = n - a + 1 := by ring
  have e2 : n - (a - 1) = n - a + 1 := by ring
  rw [e1, e2]
  push_cast
  ring

/-- The derivative of the Laurent series of a power series `f ∈ ℚ⟦z⟧` is the Laurent series of
the formal derivative of `f`. -/
theorem combQ2X_hi_deriv_ofPowerSeries (f : ℚ⟦X⟧) :
    LaurentSeries.derivative ℚ (HahnSeries.ofPowerSeries ℤ ℚ f) =
      HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.derivative f) := by
  ext n
  rw [combQ2X_hi_deriv_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  by_cases hn : n < -1
  · have h1 : n + 1 < 0 := by omega
    have h2 : n < 0 := by omega
    simp only [h1, h2, ↓reduceIte, mul_zero]
  · by_cases hn1 : n = -1
    · subst hn1
      simp
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
      have h1 : ¬ ((m : ℤ) + 1 < 0) := by omega
      have h2 : ¬ ((m : ℤ) < 0) := by omega
      have h3 : ((m : ℤ) + 1).natAbs = m + 1 := by omega
      simp only [h1, h2, ↓reduceIte, h3, Int.natAbs_natCast, PowerSeries.coeff_derivative]
      push_cast
      ring

/-- **Leibniz rule for `d/dz` on `ℚ⸨z⸩`**: `(x y)' = x y' + y x'`. Write `x = z^a F`,
`y = z^b G` with `F, G ∈ ℚ⟦z⟧` (`LaurentSeries.single_order_mul_powerSeriesPart`); then
`(x y)' = (a + b) z^{a+b-1} F G + z^{a+b} (F' G + F G')` by
`combQ2X_hi_deriv_single_mul` and the product rule in `ℚ⟦z⟧`. -/
theorem combQ2X_hi_deriv_mul (x y : LaurentSeries ℚ) :
    LaurentSeries.derivative ℚ (x * y) =
      x * LaurentSeries.derivative ℚ y + y * LaurentSeries.derivative ℚ x := by
  set D := LaurentSeries.derivative ℚ (V := ℚ) with hD
  set a := x.order
  set b := y.order
  set F := HahnSeries.ofPowerSeries ℤ ℚ x.powerSeriesPart with hF
  set G := HahnSeries.ofPowerSeries ℤ ℚ y.powerSeriesPart with hG
  set F1 := HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.derivative x.powerSeriesPart) with hF1
  set G1 := HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.derivative y.powerSeriesPart) with hG1
  have hx : HahnSeries.single a (1 : ℚ) * F = x := LaurentSeries.single_order_mul_powerSeriesPart x
  have hy : HahnSeries.single b (1 : ℚ) * G = y := LaurentSeries.single_order_mul_powerSeriesPart y
  have hFG : D (F * G) = F1 * G + F * G1 := by
    rw [hF, hG, ← map_mul, hD, combQ2X_hi_deriv_ofPowerSeries, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul]
    ring
  have h1 : HahnSeries.single (a - 1) (1 : ℚ) * HahnSeries.single b (1 : ℚ) =
      HahnSeries.single (a + b - 1) (1 : ℚ) := by
    rw [HahnSeries.single_mul_single, mul_one, sub_add_eq_add_sub]
  have h2 : HahnSeries.single a (1 : ℚ) * HahnSeries.single (b - 1) (1 : ℚ) =
      HahnSeries.single (a + b - 1) (1 : ℚ) := by
    rw [HahnSeries.single_mul_single, mul_one, add_sub_assoc]
  have h3 : HahnSeries.single a (1 : ℚ) * HahnSeries.single b (1 : ℚ) =
      HahnSeries.single (a + b) (1 : ℚ) := by
    rw [HahnSeries.single_mul_single, mul_one]
  have hC : (HahnSeries.C ((a + b : ℤ) : ℚ) : LaurentSeries ℚ) =
      HahnSeries.C (a : ℚ) + HahnSeries.C (b : ℚ) := by
    rw [Int.cast_add, map_add]
  have hxy : x * y = HahnSeries.single (a + b) (1 : ℚ) * (F * G) := by
    rw [← hx, ← hy, ← h3]
    ring
  rw [hxy, combQ2X_hi_deriv_single_mul, hFG, ← hx, ← hy, combQ2X_hi_deriv_single_mul,
    combQ2X_hi_deriv_single_mul, hF, hG, combQ2X_hi_deriv_ofPowerSeries,
    combQ2X_hi_deriv_ofPowerSeries, ← hF, ← hG, ← hF1, ← hG1, hC]
  linear_combination (-(HahnSeries.C (a : ℚ) * F * G)) * h1 -
    (HahnSeries.C (b : ℚ) * F * G) * h2 - (F1 * G + F * G1) * h3

/-- **`d/dz` on `ℚ⸨z⸩` as a derivation**: Mathlib's linear map `LaurentSeries.derivative ℚ`
satisfies the Leibniz rule. -/
def combQ2X_laurentDeriv : Derivation ℚ (LaurentSeries ℚ) (LaurentSeries ℚ) :=
  Derivation.mk' (LaurentSeries.derivative ℚ) fun x y ↦ by
    rw [combQ2X_hi_deriv_mul, smul_eq_mul, smul_eq_mul]

/-- The derivation `combQ2X_laurentDeriv` is Mathlib's `LaurentSeries.derivative ℚ`:
`(x')ₙ = (n + 1) x_{n+1}`. -/
theorem combQ2X_laurentDeriv_apply (x : LaurentSeries ℚ) :
    combQ2X_laurentDeriv x = LaurentSeries.derivative ℚ x := by
  rfl

/-- On power series `d/dz` is the formal derivative. -/
theorem combQ2X_laurentDeriv_coe (f : ℚ⟦X⟧) :
    combQ2X_laurentDeriv (HahnSeries.ofPowerSeries ℤ ℚ f) =
      HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.derivative f) := by
  rw [combQ2X_laurentDeriv_apply, combQ2X_hi_deriv_ofPowerSeries]

/-- `dz/dz = 1`. -/
theorem combQ2X_laurentDeriv_z :
    combQ2X_laurentDeriv (HahnSeries.single (1 : ℤ) (1 : ℚ)) = 1 := by
  rw [combQ2X_laurentDeriv_apply, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_single]
  simp

/-- `z` is transcendental over `ℚ` in `ℚ⸨z⸩`: `Polynomial.aeval z` is the composite of the
injective maps `ℚ[z] → ℚ⟦z⟧ → ℚ⸨z⸩`. -/
theorem combQ2X_z_transcendental : Transcendental ℚ (HahnSeries.single (1 : ℤ) (1 : ℚ)) := by
  rw [transcendental_iff_injective]
  have hcomp : ((Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : ℚ)) :
      Polynomial ℚ →ₐ[ℚ] LaurentSeries ℚ) : Polynomial ℚ →+* LaurentSeries ℚ) =
      (HahnSeries.ofPowerSeries ℤ ℚ).comp Polynomial.coeToPowerSeries.ringHom := by
    refine Polynomial.ringHom_ext' (RingHom.ext_rat _ _) ?_
    simp [HahnSeries.ofPowerSeries_X]
  have hfun : ⇑(Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : ℚ)) :
      Polynomial ℚ →ₐ[ℚ] LaurentSeries ℚ) =
      ⇑((HahnSeries.ofPowerSeries ℤ ℚ).comp Polynomial.coeToPowerSeries.ringHom) := by
    rw [← hcomp]
    rfl
  rw [hfun, RingHom.coe_comp]
  exact HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective ℚ)

/-- The logarithmic derivative `h = g'/g ∈ ℚ⟦z⟧` of `g ∈ 1 + zℤ⟦z⟧` (as a power series over
`ℚ`; `g` is invertible in `ℚ⟦z⟧` when `g(0) = 1`). -/
def combQ2X_logDerivSeries (g : ℤ⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.derivative (PowerSeries.map (Int.castRingHom ℚ) g) *
    (PowerSeries.map (Int.castRingHom ℚ) g)⁻¹

/-- The logarithmic derivative `h = g'/g` of `g ∈ 1 + zℤ⟦z⟧` as an element of `ℚ⸨z⸩`. -/
def combQ2X_logDeriv (g : ℤ⟦X⟧) : LaurentSeries ℚ :=
  HahnSeries.ofPowerSeries ℤ ℚ (combQ2X_logDerivSeries g)

/-- `h = g'/g` in `ℚ⸨z⸩`: `g · h = g'` (for `g(0) = 1`). -/
theorem combQ2X_logDeriv_spec (g : ℤ⟦X⟧) (hg : constantCoeff g = 1) :
    HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map (Int.castRingHom ℚ) g) * combQ2X_logDeriv g =
      combQ2X_laurentDeriv
        (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map (Int.castRingHom ℚ) g)) := by
  set G := PowerSeries.map (Int.castRingHom ℚ) g with hG
  have hG0 : constantCoeff G ≠ 0 := by
    rw [hG, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hg, map_one]
    exact one_ne_zero
  rw [combQ2X_laurentDeriv_coe, combQ2X_logDeriv, combQ2X_logDerivSeries, ← hG, ← map_mul]
  congr 1
  rw [mul_left_comm, PowerSeries.mul_inv_cancel G hG0, mul_one]

/-- The jets of `h = g'/g` in `ℚ⸨z⸩` are the formal derivatives of the power series `g'/g`:
`(d/dz)^j h = (g'/g)^{(j)}`. -/
theorem combQ2X_logDeriv_iterate (g : ℤ⟦X⟧) (j : ℕ) :
    (⇑combQ2X_laurentDeriv)^[j] (combQ2X_logDeriv g) =
      HahnSeries.ofPowerSeries ℤ ℚ
        ((⇑(PowerSeries.derivative (R := ℚ)))^[j] (combQ2X_logDerivSeries g)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, combQ2X_laurentDeriv_coe,
      Function.iterate_succ_apply']

/-- **Lemma `lem:hilbert`, first part of the proof, in `ℚ⸨z⸩` with `∂ = d/dz`** (audit HIp1,
tex l.2222-2240). Let `g ∈ 1 + zℤ⟦z⟧`, `h = g'/g ∈ ℚ⸨z⸩`, and suppose
`trdeg_{ℚ(z)} ℚ(z)⟨h⟩ ≤ r`, where `ℚ(z)` is the subfield of `ℚ⸨z⸩` generated by `z` and
`ℚ(z)⟨h⟩ = ℚ(z)(h, h', h'', …)`. Then there are `r₀ ≤ r` and `Q ∈ ℚ[z, Y₀, …, Y_{r₀}]` with:
`z, h, …, h^{(r₀-1)}` algebraically independent over `ℚ`; `Q(z, h, …, h^{(r₀)}) = 0`; the
separant `s = Q_{Y_{r₀}}(z, h, …, h^{(r₀)})` is nonzero;
`s · h^{(r₀+1)} = -(Q_z + Σ_{j<r₀} Q_{Y_j} h^{(j+1)})`; the algebra
`A = ℚ[z, h, …, h^{(r₀)}, s⁻¹] ⊆ ℚ⸨z⸩` satisfies `∂A ⊆ A`; and `trdeg_ℚ A = r₀ + 1 ≤ r + 1`.
This is `combQI_hilbert_algebra_of_trdeg` at the manuscript's field `L = ℚ⸨z⸩`, `D = d/dz`
(`combQ2X_laurentDeriv_z`, `combQ2X_z_transcendental`). The normalisation `g(0) = 1` of the
manuscript (under which `h` is the logarithmic derivative, `combQ2X_logDeriv_spec`) is kept in
the statement but not needed for this part of the argument, which holds for every `h ∈ ℚ⸨z⸩`. -/
theorem combQ2X_hilbert_algebra_laurent (g : ℤ⟦X⟧) (_hg : constantCoeff g = 1) (r : ℕ)
    (htr : Algebra.trdeg
      ↥(IntermediateField.adjoin ℚ ({HahnSeries.single (1 : ℤ) (1 : ℚ)} : Set (LaurentSeries ℚ)))
      ↥(IntermediateField.adjoin
        ↥(IntermediateField.adjoin ℚ ({HahnSeries.single (1 : ℤ) (1 : ℚ)} : Set (LaurentSeries ℚ)))
        (Set.range fun j : ℕ ↦ (⇑combQ2X_laurentDeriv)^[j] (combQ2X_logDeriv g))) ≤
        (r : Cardinal)) :
    ∃ (r₀ : ℕ) (Q : MvPolynomial (Fin (r₀ + 2)) ℚ), r₀ ≤ r ∧
      AlgebraicIndependent ℚ (fun i : Fin (r₀ + 1) ↦
        combQI_jet combQ2X_laurentDeriv (HahnSeries.single (1 : ℤ) (1 : ℚ))
          (combQ2X_logDeriv g) i) ∧
      MvPolynomial.aeval (fun i : Fin (r₀ + 2) ↦
        combQI_jet combQ2X_laurentDeriv (HahnSeries.single (1 : ℤ) (1 : ℚ))
          (combQ2X_logDeriv g) i) Q = 0 ∧
      combQI_separant combQ2X_laurentDeriv (HahnSeries.single (1 : ℤ) (1 : ℚ))
        (combQ2X_logDeriv g) Q ≠ 0 ∧
      combQI_separant combQ2X_laurentDeriv (HahnSeries.single (1 : ℤ) (1 : ℚ))
          (combQ2X_logDeriv g) Q *
        combQI_jet combQ2X_laurentDeriv (HahnSeries.single (1 : ℤ) (1 : ℚ))
          (combQ2X_logDeriv g) (r₀ + 2) =
        -(MvPolynomial.aeval (fun i : Fin (r₀ + 2) ↦
            combQI_jet combQ2X_laurentDeriv (HahnSeries.single (1 : ℤ) (1 : ℚ))
              (combQ2X_logDeriv g) i) (MvPolynomial.pderiv 0 Q) +
          ∑ j : Fin r₀, MvPolynomial.aeval (fun i : Fin (r₀ + 2) ↦
            combQI_jet combQ2X_laurentDeriv (HahnSeries.single (1 : ℤ) (1 : ℚ))
              (combQ2X_logDeriv g) i) (MvPolynomial.pderiv j.succ.castSucc Q) *
            combQI_jet combQ2X_laurentDeriv (HahnSeries.single (1 : ℤ) (1 : ℚ))
              (combQ2X_logDeriv g) (j + 2)) ∧
      (∀ a ∈ combQI_hilbertAlg combQ2X_laurentDeriv (HahnSeries.single (1 : ℤ) (1 : ℚ))
          (combQ2X_logDeriv g) Q,
        combQ2X_laurentDeriv a ∈ combQI_hilbertAlg combQ2X_laurentDeriv
          (HahnSeries.single (1 : ℤ) (1 : ℚ)) (combQ2X_logDeriv g) Q) ∧
      Algebra.trdeg ℚ ↥(combQI_hilbertAlg combQ2X_laurentDeriv
        (HahnSeries.single (1 : ℤ) (1 : ℚ)) (combQ2X_logDeriv g) Q) =
          ((r₀ + 1 : ℕ) : Cardinal) :=
  combQI_hilbert_algebra_of_trdeg combQ2X_laurentDeriv (HahnSeries.single (1 : ℤ) (1 : ℚ))
    (combQ2X_logDeriv g) combQ2X_laurentDeriv_z combQ2X_z_transcendental r htr

end

end Ising3D
