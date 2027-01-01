import Ising.Shared.Theta.CharacteristicTwo.GaugeSeries

/-!
# The partition and the orders of the theta ratios (equation `eq:sum` of `lem:theta-add`)

Lemma `lem:theta-add` of `ising_obstructions_combined.tex`, equation `eq:sum`:
`Σ_r u_{m,r} = 1` and `ord_x u_{m,r} = (r² - 1)/8` for the odd representatives
`r = 1, 3, …, 2d - 1`. The library has the theta-level partition `thetaTower_sum` and the
factorisation `thetaTower_order` (`θ_{n,r} = q^{(r²-1)/8} w`, `w(0) = 1`), but not the order of
the ratios themselves. Here, for any point `q = g` of order one (`g(0) = 0`, `g'(0) ≠ 0`):

* `combI_theta_sum`: `Σ_r u_{n,r}(g) = 1`;
* `combI_theta_order`: the Laurent order of `u_{n,r}(g)` is `(r² - 1)/8`.

With `g = q₀(x)` (the inverse of `x = Δ(q)`, of order one) this is the manuscript's statement in
the coordinate `x`; the library's point is `g = s(z)` (`combI_theta_order_S`), where the order in
`z` equals the order in `x = β(z)` because `β` has order one.
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)

/-- A power series with nonzero constant term has Laurent order `0`. -/
theorem combI_order_coe_unit {w : (ZMod 2)⟦X⟧} (hw : constantCoeff w ≠ 0) :
    (HahnSeries.ofPowerSeries ℤ (ZMod 2) w).order = 0 := by
  have h0 : (HahnSeries.ofPowerSeries ℤ (ZMod 2) w).coeff 0 ≠ 0 := by
    have := LaurentSeries.coeff_coe_powerSeries w 0
    rw [Nat.cast_zero] at this
    rw [this, coeff_zero_eq_constantCoeff_apply]
    exact hw
  have hne : HahnSeries.ofPowerSeries ℤ (ZMod 2) w ≠ 0 := fun h ↦ h0 (by rw [h]; rfl)
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_
  rw [HahnSeries.le_order_iff_forall hne]
  intro j hj
  rw [PowerSeries.coeff_coe]
  simp [hj]

/-- **The partition `Σ_r u_{n,r}(g) = 1`** over the `d = 2ⁿ` odd representatives. -/
theorem combI_theta_sum (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (n : ℕ) :
    ∑ r ∈ thetaTowerOdd n, thetaTowerU g n (r : ℤ) = 1 := by
  obtain ⟨φ, hφ⟩ := thetaTowerField_exists_hom g hg
  have hY : φ thetaTowerJacobi ≠ 0 := by
    rw [hφ]
    exact thetaTowerField_comp_ne_zero g hg _ (by rw [thetaTowerField_jacobi_constantCoeff]; simp)
  have hU : ∀ r : ℤ, thetaTowerU g n r = φ (thetaTowerLevelTheta n r) / φ thetaTowerJacobi := by
    intro r; rw [hφ, hφ]; rfl
  simp only [hU]
  rw [← Finset.sum_div, ← map_sum, thetaTower_sum, div_self hY]

/-- **The order `ord u_{n,r}(g) = (r² - 1)/8`** for odd `r < 2d`, `d = 2ⁿ`, at any point `g` of
order one. -/
theorem combI_theta_order (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (hg1 : coeff 1 g ≠ 0)
    (n r : ℕ) (hr : Odd r) (hr' : r < 2 ^ (n + 1)) :
    (thetaTowerU g n (r : ℤ)).order = ((r ^ 2 - 1) / 8 : ℕ) := by
  obtain ⟨φ, hφ⟩ := thetaTowerField_exists_hom g hg
  obtain ⟨w, hw1, hθ⟩ := thetaTower_order n r hr hr'
  obtain ⟨g', hg'⟩ := PowerSeries.X_dvd_iff.mpr hg
  have hg'0 : constantCoeff g' ≠ 0 := by
    rw [hg', show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul,
      coeff_zero_eq_constantCoeff_apply] at hg1
    exact hg1
  have hY0 : constantCoeff (modTwoComp thetaTowerJacobi g) ≠ 0 := by
    rw [modTwoGauge_comp_constantCoeff _ _ hg, thetaTowerField_jacobi_constantCoeff]; simp
  have hw0 : constantCoeff (modTwoComp w g) ≠ 0 := by
    rw [modTwoGauge_comp_constantCoeff _ _ hg, hw1]; simp
  have hY : φ thetaTowerJacobi ≠ 0 := by
    rw [hφ]; exact thetaTowerField_comp_ne_zero g hg _ (by
      rw [thetaTowerField_jacobi_constantCoeff]; simp)
  have hXg : φ X = HahnSeries.single (1 : ℤ) (1 : ZMod 2) * HahnSeries.ofPowerSeries ℤ (ZMod 2) g'
      := by
    rw [hφ, modTwoComp, PowerSeries.subst_X (HasSubst.of_constantCoeff_zero' hg), hg', map_mul,
      HahnSeries.ofPowerSeries_X]
  have hs : HahnSeries.single (1 : ℤ) (1 : ZMod 2) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hG' : HahnSeries.ofPowerSeries ℤ (ZMod 2) g' ≠ 0 := by
    intro h; have := combI_order_coe_unit hg'0; rw [h] at this
    apply hg'0
    have h' : g' = 0 := HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm)
    rw [h', map_zero]
  have hX0 : φ X ≠ 0 := by rw [hXg]; exact mul_ne_zero hs hG'
  have hW : φ w ≠ 0 := by rw [hφ]; exact thetaTowerField_comp_ne_zero g hg _ (by rw [hw1]; simp)
  have hU : thetaTowerU g n (r : ℤ) * φ thetaTowerJacobi = φ X ^ ((r ^ 2 - 1) / 8) * φ w := by
    rw [thetaTowerU, ← hφ, ← hφ, div_mul_cancel₀ _ hY, ← map_pow, ← map_mul, ← hθ]
  have hU0 : thetaTowerU g n (r : ℤ) ≠ 0 := by
    intro h; rw [h, zero_mul] at hU
    exact (mul_ne_zero (pow_ne_zero _ hX0) hW) hU.symm
  have ho := congrArg HahnSeries.order hU
  rw [HahnSeries.order_mul hU0 hY, HahnSeries.order_mul (pow_ne_zero _ hX0) hW,
    HahnSeries.order_pow, hXg, HahnSeries.order_mul hs hG', HahnSeries.order_single one_ne_zero,
    combI_order_coe_unit hg'0, hφ, hφ, combI_order_coe_unit hY0, combI_order_coe_unit hw0] at ho
  simpa using ho

/-- The library's point `s(z)` has order one: `s'(0) ≠ 0`. -/
theorem combI_S_coeff_one : coeff 1 modTwoS ≠ 0 := by
  have hu : IsUnit (coeff 1 modTwoZ) := by rw [modTwoBridge_Z_coeff_one]; exact isUnit_one
  simp only [modTwoS, hu, ↓reduceDIte]
  rw [PowerSeries.coeff_one_substInvOfIsUnit]
  exact Units.ne_zero _

/-- **`eq:sum` at the library's point**: `ord_z u_{n,r}(s(z)) = (r² - 1)/8` and
`Σ_r u_{n,r}(s(z)) = 1`. -/
theorem combI_theta_order_S (n r : ℕ) (hr : Odd r) (hr' : r < 2 ^ (n + 1)) :
    (thetaTowerU modTwoS n (r : ℤ)).order = ((r ^ 2 - 1) / 8 : ℕ) ∧
      ∑ r ∈ thetaTowerOdd n, thetaTowerU modTwoS n (r : ℤ) = 1 :=
  ⟨combI_theta_order modTwoS modTwo_S_spec.2.1 combI_S_coeff_one n r hr hr',
    combI_theta_sum modTwoS modTwo_S_spec.2.1 n⟩

end Ising3D
