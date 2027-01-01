import Ising.PaperI.Isotropic.Independence.Invol
import Ising.PaperI.Isotropic.Independence.YCoord

/-!
# The last involution on `ℛ_B`, `B = ψ ∘ b`, and the increment `w(v)` of `b`

The two intermediate displays of the proof of the basis assertion of the proposition on the
derivative fields of the reduced Ising unit (combined manuscript
`ising_obstructions_combined.tex`, between "Now set `w(v) = b(y(1+v))/b(y) - 1`" and
`eq:invol`), in `Ω = F₂⸨y⸩`:

* `combQI_R f` is the multiplicative-increment series `ℛ_f(v) = f(y(1+v))/f(y) =
  Σ_j y^j a_j(f) v^j` (`combQI_R_eq_rescale`: the normalised Taylor series `ν(f)` rescaled by
  `y`; it is multiplicative, `combQI_R_mul`);
* `combQI_R_b`: `ℛ_b(v) = (1+v)(1 + yv/(1+y))³` for `b(y) = y(1+y)³`, so that
  `w(v) = ℛ_b(v) - 1 = v/(1+y) + O(v²)` (`combQI_w_coeff_one`) and
  `w(v)^{N/2} ≡ (1+y)^{-N/2} v^{N/2} (mod v^N)` for `N = 2^{m+1}` (`combQI_w_pow`);
* `combQI_sigmaY_series_B`: `σ_N ℛ_B ≡ (1 + (1+y)^{-N/2} v^{N/2}) ℛ_B (mod v^N)` for
  `B = ψ ∘ b`, and its coefficient form `combQI_sigmaY_cleared_jet_B`.

The manuscript obtains the statement for `ℛ_B` by base change from the coordinate `x`; here it
is transported from the `z`-coordinate formula `artTower_sigma_jetY` for `Y = Θ(s)` by
`combQI_sigmaY_series_comp` (`Ỹ = Y ∘ φ`), and passed to the inverse series `B = Ỹ⁻¹` using
`(1 + A v^{N/2})² ≡ 1 (mod v^N)`.
-/

open PowerSeries

set_option autoImplicit false

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝐲" => HahnSeries.single (1 : ℤ) (1 : ZMod 2)

/-! ## The multiplicative-increment series -/

/-- The multiplicative-increment series `ℛ_f(v) = f(y(1+v))/f(y) = Σ_j y^j a_j(f) v^j ∈
F₂⸨y⸩⟦v⟧` of a power series `f`. -/
noncomputable def combQI_R (f : (ZMod 2)⟦X⟧) : PowerSeries Ω :=
  PowerSeries.mk fun j ↦ (𝐲 : Ω) ^ j * modTwoJet f j

/-- `ℛ_f(v) = ν(f)(yv)`: the normalised Taylor series `ν(f)(t) = f(y+t)/f(y)` rescaled by `y`. -/
theorem combQI_R_eq_rescale (f : (ZMod 2)⟦X⟧) :
    combQI_R f = rescale (𝐲 : Ω) (modTwoNormTaylor f) := by
  rw [combQI_R, modTwoNormTaylor, rescale_mk]

/-- `ℛ` is multiplicative on units: `ℛ_{fg} = ℛ_f ℛ_g`. -/
theorem combQI_R_mul (f g : (ZMod 2)⟦X⟧) (hf : constantCoeff f ≠ 0)
    (hg : constantCoeff g ≠ 0) : combQI_R (f * g) = combQI_R f * combQI_R g := by
  rw [combQI_R_eq_rescale, combQI_R_eq_rescale, combQI_R_eq_rescale,
    modTwo_normTaylor_mul f g hf hg, map_mul]

/-- `ℛ_1 = 1`. -/
theorem combQI_R_one : combQI_R 1 = 1 := by
  rw [combQI_R_eq_rescale, modTwoGauge_normTaylor_one, map_one]

/-! ## The increment `w(v) = b(y(1+v))/b(y) - 1` -/

/-- **`b(y(1+v))/b(y) = (1+v)(1 + yv/(1+y))³`** for `b(y) = y(1+y)³`. -/
theorem combQI_R_b :
    combQI_R combQI_b = (1 + X) * (1 + C ((𝐲 : Ω) * (1 + 𝐲 : Ω)⁻¹) * X) ^ 3 := by
  have hy : (𝐲 : Ω) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hν : modTwoNormTaylor combQI_b =
      (1 + C ((𝐲 : Ω)⁻¹) * X) * (1 + C ((1 + 𝐲 : Ω)⁻¹) * X) ^ 3 := by
    rw [← modTwoJetsNorm_coe, combQI_b, map_mul, map_pow, map_add, map_one,
      HahnSeries.ofPowerSeries_X, modTwoJetsNorm_mul, modTwoJetsNorm_pow, modTwoJetsNorm_X,
      modTwoJetsNorm_one_add_X]
  have hC : ∀ c : Ω, rescale (𝐲 : Ω) (C c) = C c := by
    intro c
    ext n
    rw [coeff_rescale, coeff_C]
    split_ifs with h
    · rw [h, pow_zero, one_mul]
    · rw [mul_zero]
  have e1 : rescale (𝐲 : Ω) (1 + C ((𝐲 : Ω)⁻¹) * X) = 1 + X := by
    rw [map_add, map_one (rescale (𝐲 : Ω)), map_mul, hC, rescale_X, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hy, map_one C, one_mul]
  have e2 : rescale (𝐲 : Ω) (1 + C ((1 + 𝐲 : Ω)⁻¹) * X) =
      1 + C ((𝐲 : Ω) * (1 + 𝐲 : Ω)⁻¹) * X := by
    rw [map_add, map_one (rescale (𝐲 : Ω)), map_mul, hC, rescale_X, ← mul_assoc, ← map_mul,
      mul_comm ((1 + 𝐲 : Ω)⁻¹)]
  rw [combQI_R_eq_rescale, hν, map_mul, map_pow, e1, e2]

/-- `w(0) = 0` for `w(v) = b(y(1+v))/b(y) - 1`. -/
theorem combQI_w_constantCoeff : constantCoeff (combQI_R combQI_b - 1) = 0 := by
  rw [combQI_R_b, map_sub, map_mul, map_pow, modTwoJets_linear_constantCoeff, map_add, map_one,
    constantCoeff_X, add_zero, one_pow, mul_one, sub_self]

/-- **`w(v) = v/(1+y) + O(v²)`**: the linear coefficient of `w(v) = b(y(1+v))/b(y) - 1` is
`y b'(y)/b(y) = (1+y)⁻¹`. -/
theorem combQI_w_coeff_one : coeff 1 (combQI_R combQI_b - 1) = (1 + 𝐲 : Ω)⁻¹ := by
  have hchar := modTwo_laurent_charP
  have h2 : (2 : Ω) = 0 := CharTwo.two_eq_zero
  have hinv : (1 + 𝐲 : Ω) * (1 + 𝐲 : Ω)⁻¹ = 1 := mul_inv_cancel₀ modTwoJets_one_add_ne_zero
  have hw : combQI_R combQI_b - 1 =
      ((1 + C ((𝐲 : Ω) * (1 + 𝐲 : Ω)⁻¹) * X) ^ 3 - 1) +
        X * (1 + C ((𝐲 : Ω) * (1 + 𝐲 : Ω)⁻¹) * X) ^ 3 := by
    rw [combQI_R_b]
    ring
  have hX : coeff 1 (X * (1 + C ((𝐲 : Ω) * (1 + 𝐲 : Ω)⁻¹) * X) ^ 3) =
      coeff 0 ((1 + C ((𝐲 : Ω) * (1 + 𝐲 : Ω)⁻¹) * X) ^ 3) := coeff_succ_X_mul 0 _
  rw [hw, map_add, map_sub, hX, modTwoJets_coeff_one_linear_pow _ (by decide : Odd 3),
    coeff_zero_eq_constantCoeff_apply, map_pow, modTwoJets_linear_constantCoeff, one_pow,
    coeff_one]
  simp only [one_ne_zero, ↓reduceIte, sub_zero]
  linear_combination ((𝐲 : Ω) * (1 + 𝐲 : Ω)⁻¹) * h2 - hinv

/-- **`w(v)^{N/2} ≡ (1+y)^{-N/2} v^{N/2} (mod v^N)`**, `N = 2^{m+1}`, for
`w(v) = b(y(1+v))/b(y) - 1` (Frobenius: only the linear term of `w` contributes below `v^N`). -/
theorem combQI_w_pow (m : ℕ) :
    (X : PowerSeries Ω) ^ 2 ^ (m + 1) ∣
      (combQI_R combQI_b - 1) ^ 2 ^ m - C (((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m) * X ^ 2 ^ m := by
  have hchar := modTwo_laurent_charP
  have hpos : 0 < 2 ^ m := by positivity
  have h3 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  rw [X_pow_dvd_iff]
  intro j hj
  rw [map_sub, artTower_coeff_pow_two_pow, coeff_C_mul, coeff_X_pow]
  by_cases hd : 2 ^ m ∣ j
  · obtain ⟨k, hk⟩ := hd
    have hk01 : k = 0 ∨ k = 1 := by
      rcases k with _ | _ | k
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        have : 2 ^ m * (k + 1 + 1) = 2 ^ m * k + 2 * 2 ^ m := by ring
        omega
    rcases hk01 with rfl | rfl
    · obtain rfl : j = 0 := by rw [hk, mul_zero]
      have hd0 : 2 ^ m ∣ 0 := dvd_zero _
      have hne : ¬ 0 = 2 ^ m := by omega
      simp only [hd0, hne, ↓reduceIte, mul_zero, sub_zero]
      rw [Nat.zero_div, coeff_zero_eq_constantCoeff_apply, combQI_w_constantCoeff,
        zero_pow hpos.ne']
    · obtain rfl : j = 2 ^ m := by rw [hk, mul_one]
      have hdd : 2 ^ m ∣ 2 ^ m := dvd_rfl
      simp only [hdd, ↓reduceIte, mul_one]
      rw [Nat.div_self hpos, combQI_w_coeff_one, sub_self]
  · have hne : ¬ j = 2 ^ m := fun h ↦ hd (h ▸ dvd_rfl)
    simp only [hd, hne, ↓reduceIte, mul_zero, sub_zero]

/-! ## The last involution on `ℛ_B` -/

/-- `Y = Θ(s)` has nonzero constant term. -/
theorem combQI_Y_constantCoeff_ne : constantCoeff thetaTowerY ≠ 0 := by
  rw [modTwoGauge_Y_constantCoeff]
  exact one_ne_zero

/-- The jets `a_i(Y)`, `i < 2ⁿ`, lie in the theta field of level `n`. -/
theorem combQI_jetY_mem (n i : ℕ) (hi : i < 2 ^ n) :
    modTwoJet thetaTowerY i ∈ thetaTowerField modTwoS n :=
  thetaTower_jets_b n ▸ IntermediateField.subset_adjoin _ _ ⟨i, hi, rfl⟩

/-- **`σ_N ℛ_Ỹ ≡ (1 + A v^{N/2}) ℛ_Ỹ (mod v^N)`** for `Ỹ = Θ(s̃) = ψ(b)⁻¹`, `A = (1+y)^{-N/2}`,
`N = 2^{m+1}`. -/
theorem combQI_sigmaY_series_Y (m : ℕ) :
    (X : PowerSeries Ω) ^ 2 ^ (m + 1) ∣
      artTower_sigS (combQI_sigmaYEquiv m) (combQI_R artTowerC4_Y) -
        (1 + C (((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m) * X ^ 2 ^ m) * combQI_R artTowerC4_Y := by
  rw [artTowerC4_Y_eq]
  exact combQI_sigmaY_series_comp thetaTowerY m combQI_Y_constantCoeff_ne (combQI_jetY_mem _)
    (artTower_sigma_jetY m)

/-- **`σ_N ℛ_B ≡ (1 + (1+y)^{-N/2} v^{N/2}) ℛ_B (mod v^N)`** for `B = ψ ∘ b` and `N = 2^{m+1}`,
with `σ_N` applied coefficientwise to `ℛ_B(v) = B(y(1+v))/B(y)`. -/
theorem combQI_sigmaY_series_B (m : ℕ) :
    (X : PowerSeries Ω) ^ 2 ^ (m + 1) ∣
      artTower_sigS (combQI_sigmaYEquiv m) (combQI_R (modTwoComp combI2_psi combQI_b)) -
        (1 + C (((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m) * X ^ 2 ^ m) *
          combQI_R (modTwoComp combI2_psi combQI_b) := by
  have hchar : CharP (PowerSeries Ω) 2 := @bulkModTwo_charP _ _ modTwo_laurent_charP
  have h2 : (2 : PowerSeries Ω) = 0 := CharTwo.two_eq_zero
  have hB0 := combQI_psi_b_constantCoeff
  have hY0 : constantCoeff artTowerC4_Y ≠ 0 := by
    rw [artTowerC4_Y_constantCoeff]
    exact one_ne_zero
  -- `ℛ_B ℛ_Ỹ = 1`
  have hRR : combQI_R (modTwoComp combI2_psi combQI_b) * combQI_R artTowerC4_Y = 1 := by
    rw [← combQI_R_mul _ _ hB0 hY0, combQI_psi_b_mul, combQI_R_one]
  -- coefficients in `L_N`
  have hBL : modTwoCoeffsIn (artTower_Ly (m + 1)) (2 ^ (m + 1))
      (combQI_R (modTwoComp combI2_psi combQI_b)) := by
    intro j hj
    rw [combQI_R, coeff_mk]
    refine mul_mem (pow_mem (modTwoJets_single_mem _) j) ?_
    rw [← (combQI_jetField_psi (m + 1)).2]
    exact IntermediateField.subset_adjoin _ _ ⟨j, hj, rfl⟩
  have hYL : modTwoCoeffsIn (artTower_Ly (m + 1)) (2 ^ (m + 1)) (combQI_R artTowerC4_Y) := by
    intro j hj
    rw [combQI_R, coeff_mk, artTowerC4_Y_eq]
    exact mul_mem (pow_mem (modTwoJets_single_mem _) j)
      (combQI_jet_comp_mem_Ly thetaTowerY (m + 1) (combQI_jetY_mem _) j hj)
  have h1 := artTower_sigS_mul (combQI_sigmaYEquiv m) hBL hYL
  rw [hRR, artTower_sigS_one] at h1
  have hSY := combQI_sigmaY_series_Y m
  have hsq : (X : PowerSeries Ω) ^ 2 ^ (m + 1) ∣
      (1 + C (((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m) * X ^ 2 ^ m) ^ 2 - 1 :=
    ⟨C (((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m) ^ 2, by
      have e : (X : PowerSeries Ω) ^ 2 ^ (m + 1) = (X ^ 2 ^ m) ^ 2 := by
        rw [← pow_mul, pow_succ]
      rw [e]
      linear_combination (C (((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m) * X ^ 2 ^ m) * h2⟩
  have e : artTower_sigS (combQI_sigmaYEquiv m) (combQI_R (modTwoComp combI2_psi combQI_b)) -
      (1 + C (((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m) * X ^ 2 ^ m) *
        combQI_R (modTwoComp combI2_psi combQI_b) =
      -(artTower_sigS (combQI_sigmaYEquiv m) (combQI_R (modTwoComp combI2_psi combQI_b)) *
          ((1 + C (((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m) * X ^ 2 ^ m) ^ 2 - 1)) +
        (1 + C (((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m) * X ^ 2 ^ m) *
          combQI_R (modTwoComp combI2_psi combQI_b) *
          (-(artTower_sigS (combQI_sigmaYEquiv m)
              (combQI_R (modTwoComp combI2_psi combQI_b)) *
            (artTower_sigS (combQI_sigmaYEquiv m) (combQI_R artTowerC4_Y) -
              (1 + C (((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m) * X ^ 2 ^ m) * combQI_R artTowerC4_Y)) -
          (1 - artTower_sigS (combQI_sigmaYEquiv m)
              (combQI_R (modTwoComp combI2_psi combQI_b)) *
            artTower_sigS (combQI_sigmaYEquiv m) (combQI_R artTowerC4_Y))) := by
    linear_combination
      (-(artTower_sigS (combQI_sigmaYEquiv m) (combQI_R (modTwoComp combI2_psi combQI_b)) *
        (1 + C (((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m) * X ^ 2 ^ m) ^ 2)) * hRR
  rw [e]
  exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right hsq _))
    (dvd_mul_of_dvd_right (dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right hSY _)) h1) _)

/-- **The last involution on the cleared jets of `B = ψ ∘ b`**: for `j < N = 2^{m+1}`,
`σ_N(y^j a_j(B)) = y^j a_j(B) + 1_{j ≥ N/2} (1+y)^{-N/2} y^{j-N/2} a_{j-N/2}(B)` (the
coefficients of `combQI_sigmaY_series_B`). -/
theorem combQI_sigmaY_cleared_jet_B (m j : ℕ) (hj : j < 2 ^ (m + 1)) :
    combQI_sigmaY m ((𝐲 : Ω) ^ j * modTwoJet (modTwoComp combI2_psi combQI_b) j) =
      (𝐲 : Ω) ^ j * modTwoJet (modTwoComp combI2_psi combQI_b) j +
        if 2 ^ m ≤ j then ((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m * ((𝐲 : Ω) ^ (j - 2 ^ m) *
          modTwoJet (modTwoComp combI2_psi combQI_b) (j - 2 ^ m)) else 0 := by
  have h := (X_pow_dvd_iff.mp (combQI_sigmaY_series_B m)) j hj
  rw [map_sub, sub_eq_zero, artTower_sigS_coeff, ← combQI_sigmaY_eq_ext, add_mul, one_mul,
    map_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul', combQI_R, coeff_mk, coeff_mk] at h
  rw [h]
  split_ifs <;> simp

end Ising3D
