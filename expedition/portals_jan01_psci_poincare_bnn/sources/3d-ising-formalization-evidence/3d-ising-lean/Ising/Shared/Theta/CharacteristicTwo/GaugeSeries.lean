import Ising.Shared.Theta.Series.Gauge
import Ising.Shared.Theta.Series.Field
import Ising.Shared.Theta.CharacteristicTwo.Coeffs

/-!
# Stages E2-E3 (auxiliary part): transport of the gauge identity and normalised Taylor series

Auxiliary statements for stages E2 and E3 of the characteristic-two field theorem (see
`ThetaTowerDefs.lean`); nothing here depends on the jet extraction of stage E1.

* Constant coefficients: `V_d`, `T_d`, `J`, `𝔍`, `Y` have constant coefficient `1`
  (`modTwoGauge_V_constantCoeff`, `modTwoGauge_Jz_constantCoeff`, …).
* `modTwoGauge_expand_comp`: `f(q³) ∘ g = f ∘ g³`; `modTwoGauge_delta_cube`:
  `Δ(s(z)³) (1 + z)⁴ = z³` in `F₂((z))` (transport of `modTwo_delta_Z`).
* `modTwoGauge_pow_eq`: the gauge identity `thetaTower_gauge` at a point `q = g(z)`, divided by
  `Θ(g)^{S_d}`: `V_d(g)^d ∏_r u_{n,2d-r}^{r²} = Δ(g)^{A_d}`; hence `V_d(g)^d` lies in every
  field containing `Δ(g)` and the theta ratios of level `n` (`modTwoGauge_pow_mem`), and
  `modTwoGauge_sqrt_iter` removes the exponent `d = 2ⁿ` in a theta field (iterated square-root
  closure `thetaTower_sqrt_closed`).
* `modTwoGauge_actual_s`: the gauge decomposition of the actual series in the variable `s`,
  `J⁷ = (1+z)^{7+3μ} V³ V(q³)⁹ Θ^{7+10μ} Ξ^{8d}` with `Ξ = (T³ T(q³)⁹)⁻¹`, from
  `D⁷ = V E^μ T^{-8d}`, `E(q³)³ = (1+z) E⁹` (`modTwo_one_add_Z`) and `E³ = Θ`;
  `modTwoGauge_actual_z` is its transport to the variable `z`.
* Normalised Taylor series `ν(f) = f(z+t)/f(z)`: `ν(f)(0) = 1`
  (`modTwoGauge_normTaylor_constantCoeff`), `ν(f^k) = ν(f)^k` (`modTwoGauge_normTaylor_pow`),
  `ν(f^{2^e}) ≡ 1` modulo `t^{2^e}` (`modTwoGauge_normTaylor_frobenius`), and `ν(Q)` has all its
  coefficients in a theta field containing `Q` (`modTwoGauge_normTaylor_mem`, Hasse closure).
-/

open PowerSeries

namespace Ising3D

/-! ### Constant coefficients -/

/-- `T_d` has constant coefficient `1`. -/
theorem modTwoGauge_T_constantCoeff (n : ℕ) : constantCoeff (thetaTowerT n) = 1 :=
  thetaTowerProd_constantCoeff _

/-- The gauge series `V_d` has constant coefficient `1`. -/
theorem modTwoGauge_V_constantCoeff (n : ℕ) : constantCoeff (thetaTowerV n) = 1 := by
  rw [thetaTowerV, map_mul, map_mul, map_pow, map_pow, map_pow, constantCoeff_inv,
    modTwoBridge_D_constantCoeff, modTwoBridge_eta_constantCoeff, modTwoGauge_T_constantCoeff]
  norm_num

/-- Composition with a series without constant term does not change the constant
coefficient. -/
theorem modTwoGauge_comp_constantCoeff (f g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) :
    constantCoeff (modTwoComp f g) = constantCoeff f :=
  bulkModTwo_constantCoeff_subst g f hg

/-- `J(s)` has constant coefficient `1`. -/
theorem modTwoGauge_J_constantCoeff : constantCoeff modTwoJ = 1 := by
  rw [modTwoJ, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, constantCoeff_inv,
    constantCoeff_expand, constantCoeff_expand, modTwoBridge_D_constantCoeff,
    modTwoBridge_eta_constantCoeff]
  norm_num

/-- The actual series `𝔍(z)` has constant coefficient `1`. -/
theorem modTwoGauge_Jz_constantCoeff : constantCoeff modTwoJz = 1 := by
  rw [modTwoJz, modTwoGauge_comp_constantCoeff _ _ modTwo_S_spec.2.1, modTwoGauge_J_constantCoeff]

/-- `Y = Θ(s(z))` has constant coefficient `1`. -/
theorem modTwoGauge_Y_constantCoeff : constantCoeff thetaTowerY = 1 := by
  rw [thetaTowerY, modTwoGauge_comp_constantCoeff _ _ modTwo_S_spec.2.1,
    thetaTowerField_jacobi_constantCoeff]

/-- A power series over `F₂` with nonzero constant coefficient is nonzero in `F₂((z))`. -/
theorem modTwoGauge_coe_ne_zero {f : (ZMod 2)⟦X⟧} (hf : constantCoeff f ≠ 0) :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) f ≠ 0 := by
  intro h0
  have h1 : f = 0 := HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
  exact hf (by rw [h1, map_zero])

/-! ### Substitutions -/

/-- The ring homomorphism `modTwoSubstHom g` is `f ↦ f ∘ g`. -/
theorem modTwoGauge_substHom_apply (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0)
    (f : (ZMod 2)⟦X⟧) : modTwoSubstHom g hg f = modTwoComp f g :=
  modTwoSubstHom_apply g hg f

/-- `f(q³) ∘ g = f ∘ g³`. -/
theorem modTwoGauge_expand_comp (f g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) :
    modTwoComp (expand 3 three_ne_zero f) g = modTwoComp f (g ^ 3) := by
  have h3 : HasSubst (X ^ 3 : (ZMod 2)⟦X⟧) := HasSubst.X_pow three_ne_zero
  have hs : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  rw [modTwoComp, modTwoComp, expand_apply, subst_comp_subst_apply h3 hs, subst_pow hs,
    subst_X hs]

/-- `s(z)³` has no constant term. -/
theorem modTwoGauge_S_cube_constantCoeff : constantCoeff (modTwoS ^ 3) = 0 := by
  rw [map_pow, modTwo_S_spec.2.1]
  norm_num

/-- `s(z)³` is not the zero series. -/
theorem modTwoGauge_S_cube_ne_zero : modTwoS ^ 3 ≠ 0 :=
  pow_ne_zero 3 thetaTowerField_S_ne_zero

/-- `Δ(s(z)³) (1 + z)⁴ = z³` in `F₂((z))`: the transport of the second half of
`modTwo_delta_Z`. -/
theorem modTwoGauge_delta_cube :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) (modTwoS ^ 3)) *
        (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ^ 4 =
      HahnSeries.single (1 : ℤ) (1 : ZMod 2) ^ 3 := by
  obtain ⟨hZ0, hS0, hZS, -⟩ := modTwo_S_spec
  have hS3 := modTwoGauge_S_cube_constantCoeff
  have h := congrArg (modTwoSubstHom modTwoS hS0) modTwo_delta_Z.2
  simp only [map_mul, map_pow, map_add, map_one, modTwoSubstHom_X] at h
  rw [modTwoGauge_substHom_apply, modTwoGauge_substHom_apply, modTwoGauge_expand_comp _ _ hS0,
    hZS] at h
  have h2 : modTwoComp (X * thetaTowerJacobi ^ 8) (modTwoS ^ 3) =
      modTwoS ^ 3 * modTwoComp thetaTowerJacobi (modTwoS ^ 3) ^ 8 := by
    rw [← modTwoGauge_substHom_apply _ hS3, map_mul, map_pow, modTwoSubstHom_X,
      modTwoGauge_substHom_apply]
  have h3 := congrArg (HahnSeries.ofPowerSeries ℤ (ZMod 2)) h
  rw [← h2, map_mul, map_pow, map_add, map_one, map_pow, HahnSeries.ofPowerSeries_X] at h3
  exact h3

/-! ### The gauge identity at a point -/

/-- The gauge identity at a point `q = g(z)`, divided by `Θ(g)^{S_d}`:
`V_d(g)^d ∏_r u_{n,2d-r}^{r²} = Δ(g)^{A_d}` in `F₂((z))`, `Δ = q Θ⁸`. -/
theorem modTwoGauge_pow_eq (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (n : ℕ) :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (thetaTowerV n) g) ^ (2 ^ n) *
        ∏ r ∈ thetaTowerOdd n, thetaTowerU g n ((2 ^ (n + 1) - r : ℕ) : ℤ) ^ (r ^ 2) =
      HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) g) ^
        thetaTowerA n := by
  obtain ⟨φ, hφ⟩ := thetaTowerField_exists_hom g hg
  obtain ⟨-, -, -, -, hS, -, -⟩ := thetaTower_exponents n
  have hY : φ thetaTowerJacobi ≠ 0 := by
    rw [hφ]
    exact thetaTowerField_comp_ne_zero g hg _ (by
      rw [thetaTowerField_jacobi_constantCoeff]
      exact one_ne_zero)
  have h := congrArg φ (thetaTower_gauge n)
  simp only [map_mul, map_pow, map_prod] at h
  simp only [thetaTowerU, ← hφ, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hS,
    map_mul, map_pow]
  rw [← mul_div_assoc, div_eq_iff (pow_ne_zero _ hY), h]
  ring

/-- If `r` is an odd representative of level `n`, so is `2d - r`, `d = 2ⁿ`. -/
theorem modTwoGauge_sub_mem_odd (n r : ℕ) (hr : r ∈ thetaTowerOdd n) :
    2 ^ (n + 1) - r ∈ thetaTowerOdd n := by
  obtain ⟨hlt, hodd⟩ := (thetaTowerField_mem_odd n r).mp hr
  have heven : Even (2 ^ (n + 1)) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  have hpos : 0 < r := hodd.pos
  exact (thetaTowerField_mem_odd n _).mpr ⟨by omega, Nat.Even.sub_odd hlt.le heven hodd⟩

/-- `V_d(g)^d` lies in every intermediate field of `F₂((z))/F₂(z)` containing `Δ(g)` and the
theta ratios of level `n` at the point `g`. -/
theorem modTwoGauge_pow_mem (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (hg0 : g ≠ 0) (n : ℕ)
    (L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)))
    (hΔ : HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) g) ∈ L)
    (hU : ∀ r ∈ thetaTowerOdd n, thetaTowerU g n (r : ℤ) ∈ L) :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (thetaTowerV n) g) ^ (2 ^ n) ∈ L := by
  have h := modTwoGauge_pow_eq g hg n
  have hP : ∏ r ∈ thetaTowerOdd n, thetaTowerU g n ((2 ^ (n + 1) - r : ℕ) : ℤ) ^ (r ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr ↦ pow_ne_zero _
      (thetaTowerField_U_ne_zero g hg hg0 n _ (modTwoGauge_sub_mem_odd n r hr))
  rw [eq_div_of_mul_eq hP h]
  exact div_mem (pow_mem hΔ _)
    (prod_mem fun r hr ↦ pow_mem (hU _ (modTwoGauge_sub_mem_odd n r hr)) _)

/-- Iterated square-root closure of the theta fields: `a^{2^k} ∈ L_n ⟹ a ∈ L_n`. -/
theorem modTwoGauge_sqrt_iter (n k : ℕ) (a : LaurentSeries (ZMod 2))
    (ha : a ^ 2 ^ k ∈ thetaTowerField modTwoS n) : a ∈ thetaTowerField modTwoS n := by
  induction k with
  | zero => rwa [pow_zero, pow_one] at ha
  | succ k ih =>
    rw [pow_succ, pow_mul] at ha
    exact ih (thetaTower_sqrt_closed n _ ha)

/-- The image of `z` in `F₂((z))` lies in every intermediate field. -/
theorem modTwoGauge_single_mem
    (L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) :
    HahnSeries.single (1 : ℤ) (1 : ZMod 2) ∈ L :=
  modTwo_algebraMap_X ▸ L.algebraMap_mem _

/-- `Δ(s(z)³) = z³/(1+z)⁴` lies in every intermediate field of `F₂((z))/F₂(z)`. -/
theorem modTwoGauge_delta_cube_mem
    (L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) (modTwoS ^ 3)) ∈
      L := by
  have hT := modTwoGauge_single_mem L
  have h1T : (1 : LaurentSeries (ZMod 2)) + HahnSeries.single (1 : ℤ) (1 : ZMod 2) ≠ 0 :=
    (modTwo_order_add_eq_left one_ne_zero (Or.inr (by
      rw [HahnSeries.order_one, HahnSeries.order_single one_ne_zero]
      exact zero_lt_one))).1
  rw [eq_div_of_mul_eq (pow_ne_zero 4 h1T) modTwoGauge_delta_cube]
  exact div_mem (pow_mem hT 3) (pow_mem (add_mem (one_mem L) hT) 4)

/-! ### The gauge decomposition of the actual series -/

/-- **Gauge decomposition in the variable `s`**:
`J⁷ = (1+z)^{7+3μ} V³ V(q³)⁹ Θ^{7+10μ} Ξ^{8d}` with `Ξ = (T³ T(q³)⁹)⁻¹`, `z = z(s)`. -/
theorem modTwoGauge_actual_s (n : ℕ) :
    ∃ Ξ : (ZMod 2)⟦X⟧, constantCoeff Ξ = 1 ∧
      modTwoJ ^ 7 = (1 + modTwoZ) ^ (7 + 3 * thetaTowerMu n) * thetaTowerV n ^ 3 *
        expand 3 three_ne_zero (thetaTowerV n) ^ 9 *
        thetaTowerJacobi ^ (7 + 10 * thetaTowerMu n) * Ξ ^ (8 * 2 ^ n) := by
  refine ⟨(thetaTowerT n)⁻¹ ^ 3 * expand 3 three_ne_zero (thetaTowerT n)⁻¹ ^ 9, ?_, ?_⟩
  · rw [map_mul, map_pow, map_pow, constantCoeff_expand, constantCoeff_inv,
      modTwoGauge_T_constantCoeff]
    norm_num
  have hai := modTwoBridge_eta_mul_inv
  have hbi : expand 3 three_ne_zero modTwoEta * expand 3 three_ne_zero modTwoEta⁻¹ = 1 := by
    rw [← map_mul, hai, map_one]
  have hT : thetaTowerT n * (thetaTowerT n)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      rw [modTwoGauge_T_constantCoeff]
      exact one_ne_zero)
  have hT3 : expand 3 three_ne_zero (thetaTowerT n) *
      expand 3 three_ne_zero (thetaTowerT n)⁻¹ = 1 := by
    rw [← map_mul, hT, map_one]
  have hZ := modTwo_one_add_Z
  have ha0 : modTwoEta ^ 42 ≠ 0 := pow_ne_zero _ modTwoJacobi_eta_ne_zero
  refine mul_right_cancel₀ ha0 ?_
  rw [modTwoJ, thetaTowerV, map_mul, map_mul, map_pow, map_pow, map_pow, ← modTwo_jacobi]
  generalize thetaTowerMu n = μ
  generalize 2 ^ n = d
  generalize expand 3 three_ne_zero (thetaTowerT n)⁻¹ = t3i at hT3 ⊢
  generalize expand 3 three_ne_zero (thetaTowerT n) = t3 at hT3 ⊢
  generalize (thetaTowerT n)⁻¹ = ti at hT ⊢
  generalize thetaTowerT n = t at hT ⊢
  generalize expand 3 three_ne_zero modTwoEta⁻¹ = bi at hbi ⊢
  generalize modTwoEta⁻¹ = i at hai ⊢
  generalize expand 3 three_ne_zero modTwoEta = b at hbi hZ ⊢
  generalize expand 3 three_ne_zero modTwoD = e
  generalize modTwoD = D
  generalize modTwoEta = a at hai hZ ⊢
  generalize 1 + modTwoZ = w at hZ ⊢
  calc (i ^ 6 * b ^ 3 * D ^ 3 * e ^ 9) ^ 7 * a ^ 42
      = (a * i) ^ 42 * b ^ 21 * D ^ 21 * e ^ 63 := by ring
    _ = b ^ 21 * (b * bi) ^ (9 * μ) * D ^ 21 * e ^ 63 * (a * i) ^ (3 * μ) *
          (t * ti) ^ (24 * d) * (t3 * t3i) ^ (72 * d) := by
      rw [hai, hbi, hT, hT3]
      simp only [one_pow, mul_one, one_mul]
    _ = (b ^ 3) ^ (7 + 3 * μ) * D ^ 21 * e ^ 63 * (a * i) ^ (3 * μ) * bi ^ (9 * μ) *
          (t * ti) ^ (24 * d) * (t3 * t3i) ^ (72 * d) := by ring
    _ = w ^ (7 + 3 * μ) * (D ^ 7 * i ^ μ * t ^ (8 * d)) ^ 3 *
          (e ^ 7 * bi ^ μ * t3 ^ (8 * d)) ^ 9 * (a ^ 3) ^ (7 + 10 * μ) *
          (ti ^ 3 * t3i ^ 9) ^ (8 * d) * a ^ 42 := by
      rw [← hZ]
      ring

/-- **Gauge decomposition in the variable `z`**:
`𝔍⁷ = (1+z)^{7+3μ} V(s)³ V(s³)⁹ Y^{7+10μ} Ξ^{8d}` for a series `Ξ` with `Ξ(0) = 1`. -/
theorem modTwoGauge_actual_z (n : ℕ) :
    ∃ Ξ : (ZMod 2)⟦X⟧, constantCoeff Ξ = 1 ∧
      modTwoJz ^ 7 = (1 + X) ^ (7 + 3 * thetaTowerMu n) * modTwoComp (thetaTowerV n) modTwoS ^ 3 *
        modTwoComp (thetaTowerV n) (modTwoS ^ 3) ^ 9 * thetaTowerY ^ (7 + 10 * thetaTowerMu n) *
        Ξ ^ (8 * 2 ^ n) := by
  obtain ⟨hZ0, hS0, hZS, -⟩ := modTwo_S_spec
  obtain ⟨Ξ, hΞ, hs⟩ := modTwoGauge_actual_s n
  refine ⟨modTwoComp Ξ modTwoS, by rw [modTwoGauge_comp_constantCoeff _ _ hS0, hΞ], ?_⟩
  have h := congrArg (modTwoSubstHom modTwoS hS0) hs
  simp only [map_mul, map_pow, map_add, map_one, modTwoGauge_substHom_apply,
    modTwoGauge_expand_comp _ _ hS0, hZS] at h
  exact h

/-! ### Normalised Taylor series -/

/-- The normalised Taylor series `f(z+t)/f(z)` has constant coefficient `1`. -/
theorem modTwoGauge_normTaylor_constantCoeff (f : (ZMod 2)⟦X⟧) (hf : constantCoeff f ≠ 0) :
    constantCoeff (modTwoNormTaylor f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, modTwoNormTaylor, coeff_mk, modTwoJet,
    hasseObsDeriv_zero]
  exact div_self (modTwoGauge_coe_ne_zero hf)

/-- The normalised Taylor series of the constant `1` is `1`. -/
theorem modTwoGauge_normTaylor_one : modTwoNormTaylor 1 = 1 := by
  ext j
  rw [modTwoNormTaylor, coeff_mk, modTwoJet, hasseObsDeriv_one, coeff_one]
  split_ifs <;> simp

/-- Normalised Taylor series of powers: `ν(f^k) = ν(f)^k`. -/
theorem modTwoGauge_normTaylor_pow (f : (ZMod 2)⟦X⟧) (hf : constantCoeff f ≠ 0) (k : ℕ) :
    modTwoNormTaylor (f ^ k) = modTwoNormTaylor f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, modTwoGauge_normTaylor_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, modTwo_normTaylor_mul _ _ (by
      rw [map_pow]
      exact pow_ne_zero _ hf) hf, ih]

/-- Truncated membership is monotone in the field. -/
theorem modTwoGauge_coeffsIn_le
    {M M' : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))} (h : M ≤ M') {N : ℕ}
    {F : PowerSeries (LaurentSeries (ZMod 2))} (hF : modTwoCoeffsIn M N F) :
    modTwoCoeffsIn M' N F :=
  fun i hi ↦ h (hF i hi)

/-- Frobenius: the normalised Taylor series of a `2^e`-th power is `≡ 1` modulo `t^{2^e}`, so
its first `2^e` coefficients lie in every field. -/
theorem modTwoGauge_normTaylor_frobenius
    (M : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) (f : (ZMod 2)⟦X⟧)
    (e : ℕ) : modTwoCoeffsIn M (2 ^ e) (modTwoNormTaylor (f ^ 2 ^ e)) := by
  intro i hi
  rw [modTwoNormTaylor, coeff_mk, modTwoJet, modTwo_hasse_pow_two_pow]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp only [dvd_zero, ↓reduceIte, Nat.zero_div, hasseObsDeriv_zero]
    rcases eq_or_ne (HahnSeries.ofPowerSeries ℤ (ZMod 2) (f ^ 2 ^ e)) 0 with h | h
    · rw [h, div_zero]
      exact zero_mem M
    · rw [div_self h]
      exact one_mem M
  · have hnd : ¬ 2 ^ e ∣ i := Nat.not_dvd_of_pos_of_lt hpos hi
    simp only [hnd, ↓reduceIte, map_zero, zero_div]
    exact zero_mem M

/-- Hasse closure for normalised Taylor series: if the power series `Q` lies in the theta
field `L_n`, so do all coefficients of `Q(z+t)/Q(z)`. -/
theorem modTwoGauge_normTaylor_mem (n : ℕ) (Q : (ZMod 2)⟦X⟧)
    (hQ : HahnSeries.ofPowerSeries ℤ (ZMod 2) Q ∈ thetaTowerField modTwoS n) (N : ℕ) :
    modTwoCoeffsIn (thetaTowerField modTwoS n) N (modTwoNormTaylor Q) := by
  intro i _
  rw [modTwoNormTaylor, coeff_mk, modTwoJet]
  exact div_mem (thetaTower_hasse_closed n Q hQ i) hQ

end Ising3D
