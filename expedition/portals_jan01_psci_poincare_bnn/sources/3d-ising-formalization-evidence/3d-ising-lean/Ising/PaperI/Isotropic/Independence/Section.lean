import Ising.Shared.Theta.Growth.GrowthAndTransport

/-!
# The dyadic section of `U` and the element `r_D` (proof of the pole proposition, integrality)

The passage of the article on the cubic Ising model that treats the possible poles above
`y = 0, 1` of the normalised derivatives of `U(y) = 𝔍(y/(1+y))⁷` (proof of the proposition
"Pole growth of normalized derivatives"): for a dyadic integer `D = 2ᵏ` put
`r_D = (Σ_{i<D} (-y)^i a_i(U))⁻¹`. Then

* in characteristic two `Σ_{i<D} binom(n, i) = Σ_{i<D} binom(n mod D, i) = [D ∣ n]`
  (`combQI_lucas_sum_mod`, `combQI_lucas_sum`), by Lucas' congruence
  (`combQI_choose_mod_two_pow`);
* hence `Σ_{i<D} (-y)^i ∂^{[i]} f = Σ_{D ∣ n} f_n yⁿ` for every `f ∈ F₂⟦y⟧`
  (`combQI_section_eq`, `combQI_section_eq_neg`), the `D`-section of `f`;
* `combQI_sectionD k` is the `D`-section of `U`; it lies in `1 + y^D F₂⟦y^D⟧`
  (`combQI_sectionD_constantCoeff`, `combQI_sectionD_coeff_of_not_dvd`,
  `combQI_sectionD_eq_expand`: it is `R₀(y^D)` with `R₀(0) = 1`, and also the `D`-th power
  `R₀^D`, by Frobenius);
* `combQI_rD k = U / (D`-section of `U)` is the element `r_D` of the article
  (`combQI_rD_coe`, `combQI_rD_coe_neg`; the sum it inverts is not zero,
  `combQI_sum_jets_ne_zero`), it lies in `L_D` (`combQI_rD_mem`), and
  `U = r_D · R₀(y^D)` (`combQI_rD_mul_sectionD`);
* `U(y+v)/U(y) = r_D(y+v)/r_D(y) · R₀(y^D+v^D)/R₀(y^D) ≡ r_D(y+v)/r_D(y)` modulo `v^D`
  (`combQI_normTaylor_rD_mul`, `combQI_normTaylor_sectionD_dvd`,
  `combQI_normTaylor_rD_dvd`), so that `a_j(U) = a_j(r_D)` for all `j < D`
  (`combQI_jet_rD`).

The article takes `D ≥ 8`, `D > j`; everything here holds for every `k ≥ 0`.
-/

set_option autoImplicit false

open PowerSeries

namespace Ising3D

/-! ## The Lucas sum -/

/-- A sum over `i < 2m` splits into the terms of even and of odd index:
`Σ_{i<2m} f(i) = Σ_{i<m} (f(2i) + f(2i+1))`. -/
theorem combQI_sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), f i = ∑ i ∈ Finset.range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-- Lucas' congruence for the prime two, even lower index:
`binom(n, 2i) ≡ binom(⌊n/2⌋, i)` modulo `2`. -/
theorem combQI_choose_two_mul (n i : ℕ) :
    (Nat.choose n (2 * i) : ZMod 2) = (Nat.choose (n / 2) i : ZMod 2) := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ 2).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := n) (k := 2 * i))
  rw [h, Nat.mul_mod_right, Nat.choose_zero_right, one_mul,
    Nat.mul_div_cancel_left i (by norm_num : 0 < 2)]

/-- Lucas' congruence for the prime two, odd lower index:
`binom(n, 2i+1) ≡ (n mod 2) · binom(⌊n/2⌋, i)` modulo `2`. -/
theorem combQI_choose_two_mul_add_one (n i : ℕ) :
    (Nat.choose n (2 * i + 1) : ZMod 2) =
      ((n % 2 : ℕ) : ZMod 2) * (Nat.choose (n / 2) i : ZMod 2) := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ 2).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := n) (k := 2 * i + 1))
  rw [h, Nat.cast_mul, show (2 * i + 1) % 2 = 1 by omega, Nat.choose_one_right,
    show (2 * i + 1) / 2 = i by omega]

/-- **The Lucas sum** (characteristic two): for a dyadic integer `D = 2ᵏ`,
`Σ_{i<D} binom(n, i) ≡ 1` modulo `2` if `D ∣ n`, and `≡ 0` otherwise. -/
theorem combQI_lucas_sum (k n : ℕ) :
    (∑ i ∈ Finset.range (2 ^ k), (Nat.choose n i : ZMod 2)) = if 2 ^ k ∣ n then 1 else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', combQI_sum_range_two_mul]
    simp only [combQI_choose_two_mul, combQI_choose_two_mul_add_one]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hd : 2 * 2 ^ k ∣ n ↔ 2 ^ k ∣ n / 2 := by
        obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
        rw [Nat.mul_div_cancel_left m (by norm_num : 0 < 2)]
        exact Nat.mul_dvd_mul_iff_left (by norm_num)
      simp only [h0, Nat.cast_zero, zero_mul, add_zero, ih, hd]
    · have hd : ¬ 2 * 2 ^ k ∣ n := fun h ↦ by
        have : 2 ∣ n := Dvd.dvd.trans (Dvd.intro _ rfl) h
        omega
      simp only [h1, Nat.cast_one, one_mul, hd, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ ↦ CharTwo.add_self_eq_zero _

/-- **Lucas' congruence modulo a dyadic integer**: for `i < D = 2ᵏ`,
`binom(n, i) ≡ binom(n mod D, i)` modulo `2`. -/
theorem combQI_choose_mod_two_pow (k n i : ℕ) (hi : i < 2 ^ k) :
    (Nat.choose n i : ZMod 2) = (Nat.choose (n % 2 ^ k) i : ZMod 2) := by
  induction k generalizing n i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  | succ k ih =>
    have hdiv : n % 2 ^ (k + 1) / 2 = n / 2 % 2 ^ k := by
      rw [pow_succ']
      exact Nat.mod_mul_right_div_self n 2 (2 ^ k)
    have hmod : n % 2 ^ (k + 1) % 2 = n % 2 :=
      Nat.mod_mod_of_dvd n (Dvd.intro_left (2 ^ k) rfl)
    rw [pow_succ'] at hi
    obtain ⟨i', rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [combQI_choose_two_mul, combQI_choose_two_mul, hdiv]
      exact ih (n / 2) i' (by omega)
    · rw [combQI_choose_two_mul_add_one, combQI_choose_two_mul_add_one, hdiv, hmod,
        ih (n / 2) i' (by omega)]

/-- The first equality of the article's display:
`Σ_{i<D} binom(n, i) ≡ Σ_{i<D} binom(n mod D, i)` modulo `2`, `D = 2ᵏ`. -/
theorem combQI_lucas_sum_mod (k n : ℕ) :
    (∑ i ∈ Finset.range (2 ^ k), (Nat.choose n i : ZMod 2)) =
      ∑ i ∈ Finset.range (2 ^ k), (Nat.choose (n % 2 ^ k) i : ZMod 2) :=
  Finset.sum_congr rfl fun i hi ↦ combQI_choose_mod_two_pow k n i (Finset.mem_range.mp hi)

/-! ## The dyadic section of a power series -/

/-- **The dyadic section as a Taylor sum**: for `f = Σ_n f_n yⁿ ∈ F₂⟦y⟧` and `D = 2ᵏ`,
`Σ_{i<D} y^i ∂^{[i]} f = Σ_{D ∣ n} f_n yⁿ` (the coefficient of `yⁿ` on the left is
`(Σ_{i<D} binom(n, i)) f_n`). -/
theorem combQI_section_eq (k : ℕ) (f : (ZMod 2)⟦X⟧) :
    ∑ i ∈ Finset.range (2 ^ k), (X : (ZMod 2)⟦X⟧) ^ i * hasseObsDeriv i f =
      PowerSeries.mk fun n ↦ if 2 ^ k ∣ n then coeff n f else 0 := by
  ext n
  have hterm : ∀ i : ℕ, coeff n ((X : (ZMod 2)⟦X⟧) ^ i * hasseObsDeriv i f) =
      (Nat.choose n i : ZMod 2) * coeff n f := by
    intro i
    rw [coeff_X_pow_mul']
    split_ifs with hi
    · rw [hasseObs_coeff_deriv, Nat.sub_add_cancel hi]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  rw [map_sum, coeff_mk]
  simp only [hterm]
  rw [← Finset.sum_mul, combQI_lucas_sum]
  split_ifs <;> simp

/-- The dyadic section with the signs of the article:
`Σ_{i<D} (-y)^i ∂^{[i]} f = Σ_{D ∣ n} f_n yⁿ` (in characteristic two `-y = y`). -/
theorem combQI_section_eq_neg (k : ℕ) (f : (ZMod 2)⟦X⟧) :
    ∑ i ∈ Finset.range (2 ^ k), (-(X : (ZMod 2)⟦X⟧)) ^ i * hasseObsDeriv i f =
      PowerSeries.mk fun n ↦ if 2 ^ k ∣ n then coeff n f else 0 := by
  have hchar : CharP (ZMod 2)⟦X⟧ 2 := bulkModTwo_charP
  rw [CharTwo.neg_eq]
  exact combQI_section_eq k f

/-- The `D`-section `Σ_{D ∣ n} U_n yⁿ` of `U(y) = Σ_n U_n yⁿ`, `D = 2ᵏ` (the article's
`U / r_D = R₀(y^D)`). -/
noncomputable def combQI_sectionD (k : ℕ) : (ZMod 2)⟦X⟧ :=
  PowerSeries.mk fun n ↦ if 2 ^ k ∣ n then coeff n artTower_Uy else 0

/-- The series `R₀` with `U / r_D = R₀(y^D)`: `R₀ = Σ_m U_{Dm} y^m`, `D = 2ᵏ`. -/
noncomputable def combQI_sectionRoot (k : ℕ) : (ZMod 2)⟦X⟧ :=
  PowerSeries.mk fun m ↦ coeff (2 ^ k * m) artTower_Uy

/-- The element `r_D = U / Σ_{D ∣ n} U_n yⁿ ∈ F₂⟦y⟧`, `D = 2ᵏ`; in `F₂((y))` it is the
article's `r_D = (Σ_{i<D} (-y)^i a_i(U))⁻¹` (`combQI_rD_coe_neg`). -/
noncomputable def combQI_rD (k : ℕ) : (ZMod 2)⟦X⟧ :=
  artTower_Uy * (combQI_sectionD k)⁻¹

/-- The `D`-section of `U` is the Taylor sum `Σ_{i<D} y^i ∂^{[i]} U`. -/
theorem combQI_sectionD_eq_sum (k : ℕ) :
    combQI_sectionD k =
      ∑ i ∈ Finset.range (2 ^ k), (X : (ZMod 2)⟦X⟧) ^ i * hasseObsDeriv i artTower_Uy :=
  (combQI_section_eq k artTower_Uy).symm

/-- The `D`-section of `U` has constant coefficient `1`. -/
theorem combQI_sectionD_constantCoeff (k : ℕ) : constantCoeff (combQI_sectionD k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, combQI_sectionD, coeff_mk]
  simp [artTowerC5_Uy_constantCoeff]

/-- The coefficients of the `D`-section of `U` vanish off the multiples of `D`. -/
theorem combQI_sectionD_coeff_of_not_dvd (k n : ℕ) (hn : ¬ 2 ^ k ∣ n) :
    coeff n (combQI_sectionD k) = 0 := by
  rw [combQI_sectionD, coeff_mk]
  simp [hn]

/-- `R₀(0) = 1`. -/
theorem combQI_sectionRoot_constantCoeff (k : ℕ) :
    constantCoeff (combQI_sectionRoot k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, combQI_sectionRoot, coeff_mk, mul_zero,
    coeff_zero_eq_constantCoeff_apply, artTowerC5_Uy_constantCoeff]

/-- **The section lies in `1 + y^D F₂⟦y^D⟧`**: `Σ_{D ∣ n} U_n yⁿ = R₀(y^D)` with `R₀(0) = 1`
(`PowerSeries.expand` is the substitution `y ↦ y^D`). -/
theorem combQI_sectionD_eq_expand (k : ℕ) :
    combQI_sectionD k =
      PowerSeries.expand (2 ^ k) (pow_ne_zero k two_ne_zero) (combQI_sectionRoot k) := by
  ext n
  rw [coeff_expand, combQI_sectionD, coeff_mk, combQI_sectionRoot]
  split_ifs with hd
  · rw [coeff_mk, Nat.mul_div_cancel' hd]
  · rfl

/-- **The section is a `D`-th power** (Frobenius over `F₂`): `Σ_{D ∣ n} U_n yⁿ = R₀^D`. -/
theorem combQI_sectionD_eq_pow (k : ℕ) :
    combQI_sectionD k = combQI_sectionRoot k ^ 2 ^ k := by
  ext n
  rw [artTower_coeff_pow_two_pow, combQI_sectionD, coeff_mk, combQI_sectionRoot]
  split_ifs with hd
  · rw [coeff_mk, Nat.mul_div_cancel' hd, ZMod.pow_card_pow]
  · rfl

/-- **`U = r_D · R₀(y^D)`**: the product of `r_D` and the `D`-section of `U` is `U`. -/
theorem combQI_rD_mul_sectionD (k : ℕ) : combQI_rD k * combQI_sectionD k = artTower_Uy := by
  rw [combQI_rD, mul_assoc, PowerSeries.inv_mul_cancel _ (by
    rw [combQI_sectionD_constantCoeff]
    exact one_ne_zero), mul_one]

/-- `r_D(0) = 1`. -/
theorem combQI_rD_constantCoeff (k : ℕ) : constantCoeff (combQI_rD k) = 1 := by
  have h := congrArg constantCoeff (combQI_rD_mul_sectionD k)
  rwa [map_mul, combQI_sectionD_constantCoeff, mul_one, artTowerC5_Uy_constantCoeff] at h

/-- `Σ_{i<D} y^i a_i(U) = (Σ_{D ∣ n} U_n yⁿ) / U` in `F₂((y))`. -/
theorem combQI_sum_jets_eq (k : ℕ) :
    ∑ i ∈ Finset.range (2 ^ k),
        HahnSeries.single (1 : ℤ) (1 : ZMod 2) ^ i * modTwoJet artTower_Uy i =
      HahnSeries.ofPowerSeries ℤ (ZMod 2) (combQI_sectionD k) /
        HahnSeries.ofPowerSeries ℤ (ZMod 2) artTower_Uy := by
  rw [combQI_sectionD_eq_sum, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, HahnSeries.ofPowerSeries_X, modTwoJet, mul_div_assoc]

/-- The sum `Σ_{i<D} y^i a_i(U)` is not zero, so that `r_D` is its genuine inverse. -/
theorem combQI_sum_jets_ne_zero (k : ℕ) :
    ∑ i ∈ Finset.range (2 ^ k),
        HahnSeries.single (1 : ℤ) (1 : ZMod 2) ^ i * modTwoJet artTower_Uy i ≠ 0 := by
  rw [combQI_sum_jets_eq]
  exact div_ne_zero
    (modTwoGauge_coe_ne_zero (by rw [combQI_sectionD_constantCoeff]; exact one_ne_zero))
    (modTwoGauge_coe_ne_zero (by rw [artTowerC5_Uy_constantCoeff]; exact one_ne_zero))

/-- **The element `r_D` of the article** (signs dropped): in `F₂((y))`,
`r_D = (Σ_{i<D} y^i a_i(U))⁻¹`, where `a_i(U) = ∂^{[i]} U / U`. -/
theorem combQI_rD_coe (k : ℕ) :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (combQI_rD k) =
      (∑ i ∈ Finset.range (2 ^ k),
        HahnSeries.single (1 : ℤ) (1 : ZMod 2) ^ i * modTwoJet artTower_Uy i)⁻¹ := by
  have hS : HahnSeries.ofPowerSeries ℤ (ZMod 2) (combQI_sectionD k) ≠ 0 :=
    modTwoGauge_coe_ne_zero (by rw [combQI_sectionD_constantCoeff]; exact one_ne_zero)
  have hprod := congrArg (HahnSeries.ofPowerSeries ℤ (ZMod 2)) (combQI_rD_mul_sectionD k)
  rw [map_mul] at hprod
  rw [combQI_sum_jets_eq, inv_div, eq_div_iff hS, hprod]

/-- **The element `r_D` of the article**, with its signs:
`r_D = (Σ_{i<D} (-y)^i a_i(U))⁻¹` in `F₂((y))`. -/
theorem combQI_rD_coe_neg (k : ℕ) :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (combQI_rD k) =
      (∑ i ∈ Finset.range (2 ^ k),
        (-HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ^ i * modTwoJet artTower_Uy i)⁻¹ := by
  have hchar := modTwo_laurent_charP
  rw [CharTwo.neg_eq]
  exact combQI_rD_coe k

/-- **`r_D ∈ L_D`**: the element `r_D` lies in the field `L_D = F₂(y)(a_j(U) : j < D)`,
`D = 2ᵏ`. -/
theorem combQI_rD_mem (k : ℕ) :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (combQI_rD k) ∈ artTower_Ly k := by
  rw [combQI_rD_coe]
  refine inv_mem (sum_mem fun i hi ↦ mul_mem (pow_mem (modTwoJets_single_mem _) _) ?_)
  exact IntermediateField.subset_adjoin _ _ ⟨i, Finset.mem_range.mp hi, rfl⟩

/-- **`U(y+v)/U(y) = r_D(y+v)/r_D(y) · R₀(y^D + v^D)/R₀(y^D)`**: normalised Taylor series
are multiplicative; the second factor is the normalised Taylor series of the section
`R₀(y^D)`. -/
theorem combQI_normTaylor_rD_mul (k : ℕ) :
    modTwoNormTaylor artTower_Uy =
      modTwoNormTaylor (combQI_rD k) * modTwoNormTaylor (combQI_sectionD k) := by
  have hr : constantCoeff (combQI_rD k) ≠ 0 := by
    rw [combQI_rD_constantCoeff]
    exact one_ne_zero
  have hs : constantCoeff (combQI_sectionD k) ≠ 0 := by
    rw [combQI_sectionD_constantCoeff]
    exact one_ne_zero
  rw [← modTwo_normTaylor_mul _ _ hr hs, combQI_rD_mul_sectionD]

/-- **`R₀(y^D + v^D)/R₀(y^D) ≡ 1` modulo `v^D`**: the normalised Taylor series of the section
`R₀(y^D) = R₀^D` is the `D`-th power of that of `R₀` (Frobenius). -/
theorem combQI_normTaylor_sectionD_dvd (k : ℕ) :
    (X : PowerSeries (LaurentSeries (ZMod 2))) ^ 2 ^ k ∣
      modTwoNormTaylor (combQI_sectionD k) - 1 := by
  have hR : constantCoeff (combQI_sectionRoot k) ≠ 0 := by
    rw [combQI_sectionRoot_constantCoeff]
    exact one_ne_zero
  rw [combQI_sectionD_eq_pow, modTwoGauge_normTaylor_pow _ hR]
  exact artTowerC4_frob_dvd (combQI_sectionRoot k) (combQI_sectionRoot_constantCoeff k) k

/-- **`U(y+v)/U(y) ≡ r_D(y+v)/r_D(y)` modulo `v^D`.** -/
theorem combQI_normTaylor_rD_dvd (k : ℕ) :
    (X : PowerSeries (LaurentSeries (ZMod 2))) ^ 2 ^ k ∣
      modTwoNormTaylor artTower_Uy - modTwoNormTaylor (combQI_rD k) := by
  obtain ⟨c, hc⟩ := combQI_normTaylor_sectionD_dvd k
  refine ⟨modTwoNormTaylor (combQI_rD k) * c, ?_⟩
  rw [combQI_normTaylor_rD_mul k]
  linear_combination modTwoNormTaylor (combQI_rD k) * hc

/-- **`a_j(U) = a_j(r_D)` for all `j < D`**, `D = 2ᵏ`. -/
theorem combQI_jet_rD (k j : ℕ) (hj : j < 2 ^ k) :
    modTwoJet artTower_Uy j = modTwoJet (combQI_rD k) j := by
  have h := (X_pow_dvd_iff.mp (combQI_normTaylor_rD_dvd k)) j hj
  rw [map_sub, modTwoNormTaylor, modTwoNormTaylor, coeff_mk, coeff_mk] at h
  exact sub_eq_zero.mp h

end Ising3D
