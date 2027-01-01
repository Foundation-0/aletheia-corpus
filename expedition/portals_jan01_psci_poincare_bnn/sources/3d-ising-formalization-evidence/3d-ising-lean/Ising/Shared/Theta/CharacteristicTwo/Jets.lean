import Ising.Shared.Theta.Series.Theta
import Ising.Shared.Theta.Series.Lucas
import Ising.Shared.Theta.CharacteristicTwo.Bridge
import Ising.Shared.Theta.CharacteristicTwo.Taylor
import Ising.Shared.Theta.CharacteristicTwo.Coeffs
import Ising.Shared.Theta.CharacteristicTwo.JetsExtract

/-!
# Stage E1: Hasse-jet extraction

Stage E1 of the characteristic-two field theorem (see `ThetaTowerDefs.lean`): the relations
between `Y = Θ(s(z))`, `Y_a = Θ(s(z)³)` and `z`, and the identification of the fields generated
by the first `2ⁿ` normalised jets of `Y` and `Y_a` with the theta fields of level `n`.

* `thetaTower_Y_rel`: the identities `modTwo_one_add_Z`, `modTwo_delta_Z` of stage B (with
  `modTwo_jacobi`) transported by `q ↦ s(z)`.
* `thetaTower_jets_b`, `thetaTower_jets_a`: `modTwoJets_extract` at the points `s(z)` and
  `s(z)³` (gauge relations `s Y⁸ (1+z)⁴ = z`, `s³ Y_a⁸ (1+z)⁴ = z³`), followed by the Lucas
  identification `modTwoJets_C_field` of the coefficient field with the theta field.
* `thetaTower_jets_ab`: `ν(Y_a) = (1 + t/(1+z)) ν(Y)³`, and truncated membership is closed
  under odd roots (`modTwoCoeffsIn_of_pow_odd`).
* `thetaTower_field_a_eq_b`: the theta fields at the two points coincide.
-/

open PowerSeries

namespace Ising3D

/-- `Y_a = (1+z) Y³` and `β = s Y⁸`, `α = s³ Y_a⁸ = z³/(1+z)⁴` (z-world forms of
`modTwo_one_add_Z`, `modTwo_delta_Z`). -/
theorem thetaTower_Y_rel :
    thetaTowerYa = (1 + X) * thetaTowerY ^ 3 ∧
      modTwoS * thetaTowerY ^ 8 * (1 + X) ^ 4 = X ∧
      modTwoS ^ 3 * thetaTowerYa ^ 8 * (1 + X) ^ 4 = X ^ 3 := by
  obtain ⟨-, hS0, hZS, -⟩ := modTwo_S_spec
  have hs : HasSubst modTwoS := HasSubst.of_constantCoeff_zero' hS0
  have hψ : ∀ F, modTwoSubstHom modTwoS hS0 F = modTwoComp F modTwoS :=
    fun F ↦ modTwoSubstHom_apply _ _ _
  have hψZ : modTwoSubstHom modTwoS hS0 modTwoZ = X := by rw [hψ, hZS]
  have hψΘ : modTwoSubstHom modTwoS hS0 thetaTowerJacobi = thetaTowerY := hψ _
  have hψΘ3 : modTwoSubstHom modTwoS hS0 (expand 3 three_ne_zero thetaTowerJacobi) =
      thetaTowerYa := by
    have hX3 : HasSubst (X ^ 3 : (ZMod 2)⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
    rw [hψ, expand_apply, modTwoComp, subst_comp_subst_apply hX3 hs, subst_pow hs, subst_X hs]
    rfl
  have hE : (1 + modTwoZ) * thetaTowerJacobi ^ 3 = expand 3 three_ne_zero thetaTowerJacobi := by
    rw [← modTwo_jacobi, map_pow, ← modTwo_one_add_Z]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (modTwoSubstHom modTwoS hS0) hE
    rw [map_mul, map_add, map_one, map_pow, hψZ, hψΘ, hψΘ3] at h
    exact h.symm
  · have h := congrArg (modTwoSubstHom modTwoS hS0) modTwo_delta_Z.1
    rw [map_mul, map_mul, map_pow, map_pow, map_add, map_one, hψZ, hψΘ, modTwoSubstHom_X] at h
    exact h
  · have h := congrArg (modTwoSubstHom modTwoS hS0) modTwo_delta_Z.2
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, map_add, map_one, hψZ, hψΘ3,
      modTwoSubstHom_X] at h
    exact h

/-- **Hasse-jet extraction at the `b`-point** (report §6, done directly in `z`):
`F₂(z)(∂^{[j]}Y/Y : j < d) = L_d`. -/
theorem thetaTower_jets_b (n : ℕ) :
    modTwoJetField thetaTowerY (2 ^ n) = thetaTowerField modTwoS n := by
  have hS0 := modTwo_S_spec.2.1
  have h : modTwoS * modTwoComp thetaTowerJacobi modTwoS ^ 8 * (1 + X) ^ 4 = X ^ 1 := by
    rw [pow_one]
    exact thetaTower_Y_rel.2.1
  rw [← modTwoJets_C_field modTwoS hS0 n]
  exact modTwoJets_extract thetaTowerJacobi modTwoS hS0 thetaTowerField_jacobi_constantCoeff
    odd_one h (2 ^ n)

/-- **Hasse-jet extraction at the `a`-point**. -/
theorem thetaTower_jets_a (n : ℕ) :
    modTwoJetField thetaTowerYa (2 ^ n) = thetaTowerField (modTwoS ^ 3) n := by
  have hS0 : constantCoeff (modTwoS ^ 3) = 0 := by
    rw [map_pow, modTwo_S_spec.2.1]
    norm_num
  rw [← modTwoJets_C_field (modTwoS ^ 3) hS0 n]
  exact modTwoJets_extract thetaTowerJacobi (modTwoS ^ 3) hS0
    thetaTowerField_jacobi_constantCoeff (by decide : Odd 3) thetaTower_Y_rel.2.2 (2 ^ n)

/-- The jets of `Y_a = (1+z)Y³` and of `Y` generate the same fields. -/
theorem thetaTower_jets_ab (N : ℕ) :
    modTwoJetField thetaTowerYa N = modTwoJetField thetaTowerY N := by
  have hY0 : thetaTowerY ≠ 0 := by
    intro h0
    have h2 := bulkModTwo_constantCoeff_subst modTwoS thetaTowerJacobi modTwo_S_spec.2.1
    rw [show thetaTowerJacobi.subst modTwoS = thetaTowerY from rfl, h0, map_zero,
      thetaTowerField_jacobi_constantCoeff] at h2
    exact zero_ne_one h2
  have hν0 := modTwoJets_normTaylor_constantCoeff hY0
  have h1 := modTwoJets_linear_constantCoeff (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹
  have hone : constantCoeff (1 + C (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ * X :
      PowerSeries (LaurentSeries (ZMod 2))) = ((1 : (LaurentSeries (ZMod 2))ˣ) :
        LaurentSeries (ZMod 2)) := by
    rw [h1, Units.val_one]
  have hinv := mul_invOfUnit _ 1 hone
  have hrel : modTwoNormTaylor thetaTowerYa =
      (1 + C (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ * X) *
        modTwoNormTaylor thetaTowerY ^ 3 := by
    rw [thetaTower_Y_rel.1, ← modTwoJetsNorm_coe, map_mul, map_pow, map_add, map_one,
      HahnSeries.ofPowerSeries_X, modTwoJetsNorm_mul, modTwoJetsNorm_pow,
      modTwoJetsNorm_one_add_X, modTwoJetsNorm_coe]
  refine le_antisymm (modTwoJets_jetField_le ?_) (modTwoJets_jetField_le ?_)
  · rw [hrel]
    exact modTwoCoeffsIn_mul (modTwoJets_one_add_coeffsIn _ N)
      (modTwoCoeffsIn_pow (modTwoJets_coeffsIn_jetField _ N) 3)
  · refine modTwoCoeffsIn_of_pow_odd hν0 (by decide : Odd 3) ?_
    have h3 : modTwoNormTaylor thetaTowerY ^ 3 = modTwoNormTaylor thetaTowerYa *
        invOfUnit (1 + C (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ * X) 1 := by
      rw [hrel, mul_right_comm, hinv, one_mul]
    rw [h3]
    exact modTwoCoeffsIn_mul (modTwoJets_coeffsIn_jetField _ N)
      (modTwoCoeffsIn_of_mul_eq_one (modTwoJets_one_add_coeffsIn _ N) hinv)

/-- Consequently the `a`-point and `b`-point theta fields coincide. -/
theorem thetaTower_field_a_eq_b (n : ℕ) :
    thetaTowerField (modTwoS ^ 3) n = thetaTowerField modTwoS n := by
  rw [← thetaTower_jets_a, ← thetaTower_jets_b, thetaTower_jets_ab]

end Ising3D
