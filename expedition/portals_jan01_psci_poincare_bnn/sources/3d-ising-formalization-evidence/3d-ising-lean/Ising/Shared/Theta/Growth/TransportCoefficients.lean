import Ising.Shared.Theta.Poles.IntegralityAndPoles

/-!
# Stage C5' of Theorem 6.4: the coefficients of the transport `U → 𝔍 → Ḡ`

Explicit calculus in `F₂⸨y⸩` for the transport of weighted spans (Theorem 6.4 of the article on
the cubic Ising model, last paragraph of the proof), with `φ(y) = y/(1+y)` and the substitution
automorphism `Φ(f) = f ∘ φ` (`artTower_PhiL`):

* `artTowerC5_tau`: the increment `τ_φ = ν(φ) - 1 = (y⁻¹ - (1+y)⁻¹) t W` of the normalised Taylor
  series of `φ`, `W = Σ_m (1+y)^{-m} t^m` (the inverse of `1 + t/(1+y)` in characteristic two);
* `artTowerC5_PhiL_coeff`: the coefficients of the chain rule `artTower_jet_comp` satisfy
  `Φ(Φ(y)^k [t^j] τ_φ^k) = c (1 + y)^{j+k}` with an integer `c` (in fact `binom(j-1, k-1)`), using
  `Φ(y) = y/(1+y)` and `Φ((1+y)⁻¹) = 1 + y`;
* `artTowerC5_add_pow_four`, `artTowerC5_jet_pow_four`: Frobenius is additive on `F₂⸨y⸩` and
  `a_{4j}(f⁴) = a_j(f)⁴`.
-/

open PowerSeries

namespace Ising3D

/-- `F₂⸨y⸩` has characteristic two. -/
theorem artTowerC5_charP : CharP (LaurentSeries (ZMod 2)) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (LaurentSeries (ZMod 2))).injective 2

/-- `2 = 0` in `F₂⸨y⸩`. -/
theorem artTowerC5_two_eq_zero : (2 : LaurentSeries (ZMod 2)) = 0 := by
  have := artTowerC5_charP
  exact CharTwo.two_eq_zero

/-- `φ(y) = y/(1 + y)` as a Laurent series. -/
theorem artTowerC5_coe_Phi :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) artTower_Phi =
      HahnSeries.single (1 : ℤ) (1 : ZMod 2) * (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ := by
  have hcoe : HahnSeries.ofPowerSeries ℤ (ZMod 2) ((1 + X : (ZMod 2)⟦X⟧)⁻¹) =
      (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← HahnSeries.ofPowerSeries_X, ← map_one (HahnSeries.ofPowerSeries ℤ (ZMod 2)), ← map_add,
      ← map_mul, artTower_one_add_X_mul_inv]
  rw [artTower_Phi, map_mul, hcoe, HahnSeries.ofPowerSeries_X]

/-- `Φ(y) = y/(1 + y)` in `F₂⸨y⸩`. -/
theorem artTowerC5_PhiL_single :
    artTower_PhiL (HahnSeries.single (1 : ℤ) (1 : ZMod 2)) =
      HahnSeries.single (1 : ℤ) (1 : ZMod 2) * (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ := by
  rw [artTower_PhiL_X, map_mul, map_inv₀, map_add, map_one, modTwo_algebraMap_X]

/-- `Φ((1 + y)⁻¹) = 1 + y` (`Φ(1 + y) = 1/(1 + y)` in characteristic two). -/
theorem artTowerC5_PhiL_inv_one_add :
    artTower_PhiL (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ =
      1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2) := by
  rw [map_inv₀, map_add, map_one, artTowerC5_PhiL_single]
  refine inv_eq_of_mul_eq_one_right ?_
  have hinv := inv_mul_cancel₀ modTwoJets_one_add_ne_zero
  linear_combination HahnSeries.single (1 : ℤ) (1 : ZMod 2) * hinv +
    HahnSeries.single (1 : ℤ) (1 : ZMod 2) * artTowerC5_two_eq_zero

/-- The geometric series `W = Σ_m (1 + y)^{-m} t^m` inverts `1 + t/(1 + y)` in characteristic
two. -/
theorem artTowerC5_W_mul :
    (1 + C (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ * X) *
        PowerSeries.mk (fun m ↦ ((1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹) ^ m) = 1 := by
  ext m
  rcases m with _ | m
  · simp
  · rw [add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_mk,
      coeff_one, ← pow_succ', ← two_mul, artTowerC5_two_eq_zero, zero_mul]
    simp

/-- The normalised Taylor series of `(1 + y)⁻¹` is `W`. -/
theorem artTowerC5_jetsNorm_inv :
    modTwoJetsNorm (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ =
      PowerSeries.mk (fun m ↦ ((1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹) ^ m) := by
  have hinv : modTwoJetsNorm (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)) *
      modTwoJetsNorm (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ = 1 := by
    rw [← modTwoJetsNorm_mul, mul_inv_cancel₀ modTwoJets_one_add_ne_zero]
    have := modTwoJetsNorm_pow (1 : LaurentSeries (ZMod 2)) 0
    rwa [pow_zero, pow_zero] at this
  rw [modTwoJetsNorm_one_add_X] at hinv
  calc modTwoJetsNorm (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ =
      modTwoJetsNorm (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ *
        ((1 + C (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ * X) *
          PowerSeries.mk (fun m ↦ ((1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹) ^ m)) := by
        rw [artTowerC5_W_mul, mul_one]
    _ = _ := by rw [← mul_assoc, mul_comm (modTwoJetsNorm _), hinv, one_mul]

/-- **The increment of `φ`**: `τ_φ = ν(φ) - 1 = (y⁻¹ - (1 + y)⁻¹) t W`. -/
theorem artTowerC5_tau :
    modTwoNormTaylor artTower_Phi - 1 =
      C ((HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ -
        (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹) * X *
          PowerSeries.mk (fun m ↦ ((1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹) ^ m) := by
  rw [← modTwoJetsNorm_coe, artTowerC5_coe_Phi, modTwoJetsNorm_mul, modTwoJetsNorm_X,
    artTowerC5_jetsNorm_inv, map_sub]
  linear_combination artTowerC5_W_mul

/-- The coefficients of `W^k` are integers times `(1 + y)^{-m}`. -/
theorem artTowerC5_coeff_W_pow (k m : ℕ) : ∃ c : ℕ,
    coeff m (PowerSeries.mk (fun i ↦ ((1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹) ^ i) ^ k) =
      (c : LaurentSeries (ZMod 2)) * ((1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹) ^ m := by
  have h : PowerSeries.mk (fun i ↦ ((1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹) ^ i) =
      rescale (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹
        (PowerSeries.map (Nat.castRingHom (LaurentSeries (ZMod 2)))
          (PowerSeries.mk fun _ ↦ 1)) := by
    refine PowerSeries.ext fun i ↦ ?_
    rw [coeff_rescale, coeff_map, coeff_mk, coeff_mk]
    simp
  refine ⟨coeff m ((PowerSeries.mk fun _ ↦ (1 : ℕ)) ^ k), ?_⟩
  rw [h, ← map_pow, ← map_pow, coeff_rescale, coeff_map, mul_comm]
  rfl

/-- `y Φ`-normalisation: `(y/(1+y)) (y⁻¹ - (1 + y)⁻¹) = (1 + y)^{-2}`. -/
theorem artTowerC5_key :
    HahnSeries.single (1 : ℤ) (1 : ZMod 2) * (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ *
        ((HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ -
          (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹) =
      ((1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹) ^ 2 := by
  have hy : HahnSeries.single (1 : ℤ) (1 : ZMod 2) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have h1 := modTwoJets_one_add_ne_zero
  field_simp
  ring

/-- **The coefficients of the chain rule for `φ`.** For all `j, k` there is an integer `c` with
`Φ(Φ(y)^k [t^j] τ_φ^k) = c (1 + y)^{j+k}` (the coefficient is `binom(j-1, k-1)`). -/
theorem artTowerC5_PhiL_coeff (j k : ℕ) : ∃ c : ℕ,
    artTower_PhiL (artTower_PhiL (HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ^ k *
        coeff j ((modTwoNormTaylor artTower_Phi - 1) ^ k)) =
      (c : LaurentSeries (ZMod 2)) * (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ^ (j + k) := by
  have hτk : (modTwoNormTaylor artTower_Phi - 1) ^ k =
      C (((HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ -
        (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹) ^ k) * (X ^ k *
          PowerSeries.mk (fun m ↦ ((1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹) ^ m) ^ k) := by
    rw [artTowerC5_tau, mul_pow, mul_pow, map_pow, mul_assoc]
  rw [hτk, coeff_C_mul, coeff_X_pow_mul']
  by_cases hk : k ≤ j
  · obtain ⟨c, hc⟩ := artTowerC5_coeff_W_pow k (j - k)
    refine ⟨c, ?_⟩
    simp only [hk, ↓reduceIte]
    rw [hc, artTowerC5_PhiL_single]
    have e : (HahnSeries.single (1 : ℤ) (1 : ZMod 2) *
        (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹) ^ k *
          (((HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ -
            (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹) ^ k *
              ((c : LaurentSeries (ZMod 2)) *
                ((1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹) ^ (j - k))) =
        (c : LaurentSeries (ZMod 2)) *
          ((1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹) ^ (j + k) := by
      rw [show j + k = 2 * k + (j - k) by omega, pow_add, pow_mul, ← artTowerC5_key, mul_pow,
        mul_pow]
      ring
    rw [e, map_mul, map_natCast, map_pow, artTowerC5_PhiL_inv_one_add]
  · refine ⟨0, ?_⟩
    simp only [hk, ↓reduceIte, mul_zero, map_zero, Nat.cast_zero, zero_mul]

/-! ## Frobenius -/

/-- In characteristic two, `(x + x')⁴ = x⁴ + x'⁴` in `F₂⸨y⸩`. -/
theorem artTowerC5_add_pow_four (x x' : LaurentSeries (ZMod 2)) :
    (x + x') ^ 4 = x ^ 4 + x' ^ 4 := by
  have := artTowerC5_charP
  have h := add_pow_char_pow x x' 2 2
  norm_num at h
  exact h

/-- **Frobenius and jets**: `a_{4j}(f⁴) = a_j(f)⁴`. -/
theorem artTowerC5_jet_pow_four (f : (ZMod 2)⟦X⟧) (j : ℕ) :
    modTwoJet (f ^ 4) (4 * j) = modTwoJet f j ^ 4 := by
  have h := modTwo_hasse_pow_two_pow f 2 (4 * j)
  rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at h
  simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by norm_num : 0 < 4)] at h
  rw [modTwoJet, modTwoJet, h, map_pow, map_pow, div_pow]

end Ising3D
