import Ising.Shared.Theta.Integrality.Gauge

/-!
# Stage C4 (integrality, part 7): the local Hasse estimate at `y = 0`

For every nonzero Laurent series `f ∈ F₂((y))` and `j ≥ 0`, the cleared normalised jet
`π^j D^{[j]} f / f`, `π = y(1+y)`, is a power series (`artTowerC4I_jet_local`): writing
`f = y^k p` with `p` a unit power series, the rescaled normalised Taylor series
`ν(f)(π t) = (1 + (1 + y) t)^k ν(p)(π t)` has power series coefficients. This is the local
estimate `v(a_j(r_D)) ≥ -j` of the article (proof of Proposition 6.3), here applied at all places
above `y = 0` through the automorphisms of `L_N`.
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-- The power series inside `F₂((y))`. -/
noncomputable def artTowerC4I_PS : Subring Ω := (HahnSeries.ofPowerSeries ℤ (ZMod 2)).range

/-- All coefficients of a power series over `F₂((y))` are power series. -/
def artTowerC4I_CoeffsPS (F : PowerSeries Ω) : Prop := ∀ i, coeff i F ∈ artTowerC4I_PS

/-- Products preserve power series coefficients. -/
theorem artTowerC4I_coeffsPS_mul {F G : PowerSeries Ω} (hF : artTowerC4I_CoeffsPS F)
    (hG : artTowerC4I_CoeffsPS G) : artTowerC4I_CoeffsPS (F * G) := fun i ↦ by
  rw [coeff_mul]
  exact sum_mem fun p _ ↦ mul_mem (hF _) (hG _)

/-- Powers preserve power series coefficients. -/
theorem artTowerC4I_coeffsPS_pow {F : PowerSeries Ω} (hF : artTowerC4I_CoeffsPS F) (k : ℕ) :
    artTowerC4I_CoeffsPS (F ^ k) := by
  induction k with
  | zero =>
    intro i
    rw [pow_zero, coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  | succ k ih => rw [pow_succ]; exact artTowerC4I_coeffsPS_mul ih hF

/-- Inverses of series with constant coefficient `1` preserve power series coefficients. -/
theorem artTowerC4I_coeffsPS_inv {F G : PowerSeries Ω} (hF : artTowerC4I_CoeffsPS F)
    (hF1 : constantCoeff F = 1) (hFG : F * G = 1) : artTowerC4I_CoeffsPS G := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    refine artTowerC4I_coeff_mem_of_mul artTowerC4I_PS F G hF
      (by rw [hF1, inv_one]; exact one_mem _) (by rw [hF1]; exact one_ne_zero) j ih ?_
    rw [hFG, coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _

/-- The rescaled normalised Taylor series `ν(f)(π t)`. -/
noncomputable def artTowerC4I_G (f : Ω) : PowerSeries Ω :=
  rescale artTowerC4I_pi (modTwoJetsNorm f)

/-- Its coefficients are the cleared jets `π^j D^{[j]} f / f`. -/
theorem artTowerC4I_G_coeff (f : Ω) (j : ℕ) :
    coeff j (artTowerC4I_G f) = artTowerC4I_pi ^ j * (artTowerC4I_D j f * f⁻¹) := by
  rw [artTowerC4I_G, coeff_rescale, modTwoJetsNorm, coeff_mul_C, artTowerC4I_D]

/-- `ν(f)(π t)` is multiplicative. -/
theorem artTowerC4I_G_mul (f g : Ω) :
    artTowerC4I_G (f * g) = artTowerC4I_G f * artTowerC4I_G g := by
  rw [artTowerC4I_G, artTowerC4I_G, artTowerC4I_G, modTwoJetsNorm_mul, map_mul]

/-- `π ∈ F₂[[y]]`. -/
theorem artTowerC4I_pi_mem_PS : artTowerC4I_pi ∈ artTowerC4I_PS :=
  ⟨X * (1 + X), artTowerC4I_pi_coe⟩

/-- `ν(p)(π t)` has power series coefficients for a unit power series `p`. -/
theorem artTowerC4I_G_coe {p : (ZMod 2)⟦X⟧} (hp : constantCoeff p ≠ 0) :
    artTowerC4I_CoeffsPS (artTowerC4I_G (HahnSeries.ofPowerSeries ℤ (ZMod 2) p)) := by
  intro j
  rw [artTowerC4I_G_coeff]
  refine mul_mem (pow_mem artTowerC4I_pi_mem_PS _) (mul_mem ?_ ?_)
  · rw [artTowerC4I_D, modTwoLaurentTaylor_coeff_coe]
    exact ⟨_, rfl⟩
  · refine ⟨p⁻¹, ?_⟩
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← map_mul, PowerSeries.mul_inv_cancel _ hp, map_one]

/-- `y ↦ y + t` rescaled: `ν(y)(π t) = 1 + (1 + y) t` has power series coefficients and constant
coefficient `1`. -/
theorem artTowerC4I_G_y :
    artTowerC4I_CoeffsPS (artTowerC4I_G (HahnSeries.single (1 : ℤ) (1 : ZMod 2))) ∧
      constantCoeff (artTowerC4I_G (HahnSeries.single (1 : ℤ) (1 : ZMod 2))) = 1 := by
  set y : Ω := HahnSeries.single (1 : ℤ) (1 : ZMod 2) with hy
  have hy0 : y ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hπ : artTowerC4I_pi * y⁻¹ = 1 + y := by
    rw [← artTowerC4I_pi_coe, map_mul (HahnSeries.ofPowerSeries ℤ (ZMod 2)),
      map_add (HahnSeries.ofPowerSeries ℤ (ZMod 2)), map_one (HahnSeries.ofPowerSeries ℤ (ZMod 2)),
      HahnSeries.ofPowerSeries_X]
    field_simp
    rfl
  have hrC : ∀ c : Ω, rescale artTowerC4I_pi (C c) = C c := by
    intro c
    refine PowerSeries.ext fun i ↦ ?_
    rw [coeff_rescale, coeff_C]
    split_ifs with hi
    · rw [hi, pow_zero, one_mul]
    · rw [mul_zero]
  have hG : artTowerC4I_G y = 1 + C (1 + y) * X := by
    rw [artTowerC4I_G, modTwoJetsNorm_X, map_add, map_one, map_mul, rescale_X, hrC,
      ← mul_assoc, ← map_mul, mul_comm y⁻¹, hπ]
  rw [hG]
  refine ⟨fun i ↦ ?_, by simp⟩
  rw [map_add, coeff_one, coeff_C_mul, coeff_X]
  have h1 : (1 + y) ∈ artTowerC4I_PS := ⟨1 + X, by
    rw [map_add, map_one, HahnSeries.ofPowerSeries_X]⟩
  split_ifs
  · omega
  · rw [mul_zero, add_zero]; exact one_mem _
  · rw [mul_one, zero_add]; exact h1
  · rw [mul_zero, add_zero]; exact zero_mem _

/-- `ν(1)(π t) = 1`. -/
theorem artTowerC4I_G_one : artTowerC4I_G 1 = 1 := by
  rw [artTowerC4I_G, modTwoJetsNorm, map_one, inv_one, map_one, mul_one, map_one]

/-- **Local Hasse estimate**: `π^j D^{[j]} f / f ∈ F₂[[y]]` for every nonzero `f ∈ F₂((y))`. -/
theorem artTowerC4I_jet_local {f : Ω} (hf : f ≠ 0) (j : ℕ) :
    artTowerC4I_pi ^ j * (artTowerC4I_D j f * f⁻¹) ∈ artTowerC4I_PS := by
  rw [← artTowerC4I_G_coeff]
  obtain ⟨hyc, hy1⟩ := artTowerC4I_G_y
  set y : Ω := HahnSeries.single (1 : ℤ) (1 : ZMod 2)
  have hp : constantCoeff f.powerSeriesPart ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero,
      add_zero]
    exact fun h ↦ hf (HahnSeries.coeff_order_eq_zero.mp h)
  have hdec := LaurentSeries.single_order_mul_powerSeriesPart f
  have hsingle : ∀ k : ℕ, HahnSeries.single (k : ℤ) (1 : ZMod 2) = y ^ k := by
    intro k
    rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  rcases Int.eq_nat_or_neg f.order with ⟨k, hk | hk⟩
  · rw [← hdec, hk, hsingle, artTowerC4I_G_mul]
    refine artTowerC4I_coeffsPS_mul ?_ (artTowerC4I_G_coe hp) j
    rw [artTowerC4I_G, modTwoJetsNorm_pow, map_pow, ← artTowerC4I_G]
    exact artTowerC4I_coeffsPS_pow hyc k
  · -- negative order: `y^k f` is a power series
    have hprod : y ^ k * f = HahnSeries.ofPowerSeries ℤ (ZMod 2) f.powerSeriesPart := by
      conv_lhs => rw [← hdec, hk, ← hsingle, ← mul_assoc, HahnSeries.single_mul_single,
        one_mul]
      rw [add_neg_cancel, HahnSeries.single_zero_one, one_mul]
    have hGk : artTowerC4I_CoeffsPS (artTowerC4I_G (y ^ k)) ∧
        constantCoeff (artTowerC4I_G (y ^ k)) = 1 := by
      rw [artTowerC4I_G, modTwoJetsNorm_pow, map_pow, ← artTowerC4I_G, map_pow, hy1, one_pow]
      exact ⟨artTowerC4I_coeffsPS_pow hyc k, rfl⟩
    have hyk : y ^ k ≠ 0 := pow_ne_zero _ (HahnSeries.single_ne_zero one_ne_zero)
    have hinv : artTowerC4I_CoeffsPS (artTowerC4I_G (y ^ k)⁻¹) :=
      artTowerC4I_coeffsPS_inv hGk.1 hGk.2 (by
        rw [← artTowerC4I_G_mul, mul_inv_cancel₀ hyk, artTowerC4I_G_one])
    have e : f = (y ^ k)⁻¹ * HahnSeries.ofPowerSeries ℤ (ZMod 2) f.powerSeriesPart := by
      rw [← hprod, ← mul_assoc, inv_mul_cancel₀ hyk, one_mul]
    rw [e, artTowerC4I_G_mul]
    exact artTowerC4I_coeffsPS_mul hinv (artTowerC4I_G_coe hp) j

end Ising3D
