import Ising.Shared.Theta.Series.Eta
import Ising.Shared.Theta.Products.BulkModTwo
import Ising.Shared.Theta.CharacteristicTwo.Taylor

/-!
# Stage B: the modular bridge modulo two and the coordinate `z`

Stage B of the characteristic-two field theorem (see `ThetaTowerDefs.lean`), over `F₂`, with
`E(q) = ∏ (1 - qⁿ)`, `D(q) = ∏ (1 - qⁿ)^{n²}` and `Θ = E³` (`modTwo_jacobi`).

* `modTwo_S_spec`: the coordinate `z(s) = s (E(s³)/E(s))¹²` and the series `s(z)` (Mathlib's
  `PowerSeries.substInvOfIsUnit`) are mutually inverse and have no constant term.
* `modTwo_one_add_Z`: `1 + z = E(s³)³/E(s)⁹`, a restatement of the level-three eta identity
  `modTwo_eta_identity`; `modTwo_delta_Z`: `Δ(s) = s Θ(s)⁸ = z/(1+z)⁴` and
  `Δ(s³) = z³/(1+z)⁴`.
* `modTwo_bridge_s`: under the bridge hypothesis `modTwoBridgeHyp` (Proposition 4.1 in integral
  form), `Ḡ(z(s)) = J(s)⁴` for the bulk series `Ḡ(z) = Ē(z²)` of the three-dimensional Ising
  model and `J = E⁻⁶ E(q³)³ D³ D(q³)⁹`. The integral `ν` of the hypothesis exists
  (`modTwoBridge_exists_nu`) and reduces to `(E(s³)/E(s))¹²` (`modTwoBridge_nu_map`), so `v = sν`
  reduces to `z(s)` (`modTwoBridge_nu_Z`); by Frobenius the hypothesis reduces to
  `(1 + z²) Φ̄(z/(1+z²)) = ν̄ D(s)²⁴ D(s³)⁷²` (`modTwoBridge_reduced`); the proved bulk identity
  `bulkModTwo`, evaluated at `z(s)` (`modTwoBridge_bulk_Z`), gives
  `Ḡ(z(s))² = (1+z)⁴ ν̄ D(s)²⁴ D(s³)⁷² = J(s)⁸`, and squaring is injective.
* `modTwo_bridge_z`: substituting `s(z)`, `Ḡ(z) = 𝔍(z)⁴` with `𝔍 = J ∘ s`.
-/

open PowerSeries

namespace Ising3D

/-! ### Elementary facts -/

/-- A power series over `F₂` with constant coefficient `1` is not zero. -/
theorem modTwoBridge_ne_zero {f : (ZMod 2)⟦X⟧} (hf : constantCoeff f = 1) : f ≠ 0 := by
  intro h
  rw [h, map_zero] at hf
  exact zero_ne_one hf

/-- `E(q)` has constant coefficient `1`. -/
theorem modTwoBridge_eta_constantCoeff : constantCoeff modTwoEta = 1 :=
  thetaTowerProd_constantCoeff _

/-- `D(q)` has constant coefficient `1`. -/
theorem modTwoBridge_D_constantCoeff : constantCoeff modTwoD = 1 :=
  thetaTowerProd_constantCoeff _

/-- `E(q) · E(q)⁻¹ = 1`. -/
theorem modTwoBridge_eta_mul_inv : modTwoEta * modTwoEta⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [modTwoBridge_eta_constantCoeff]; exact one_ne_zero)

/-- `z(s)` has no constant term. -/
theorem modTwoBridge_Z_constantCoeff : constantCoeff modTwoZ = 0 := by
  simp [modTwoZ]

/-- `z(s) = s + O(s²)`. -/
theorem modTwoBridge_Z_coeff_one : coeff 1 modTwoZ = 1 := by
  rw [modTwoZ, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
    map_pow, map_mul, constantCoeff_expand, constantCoeff_inv, modTwoBridge_eta_constantCoeff]
  norm_num

/-- `z(s)` and `s(z)` are mutually inverse and have no constant term. -/
theorem modTwo_S_spec :
    constantCoeff modTwoZ = 0 ∧ constantCoeff modTwoS = 0 ∧
      modTwoComp modTwoZ modTwoS = X ∧ modTwoComp modTwoS modTwoZ = X := by
  have hZ0 := modTwoBridge_Z_constantCoeff
  have hu : IsUnit (coeff 1 modTwoZ) := by
    rw [modTwoBridge_Z_coeff_one]
    exact isUnit_one
  have hS : modTwoS = modTwoZ.substInvOfIsUnit hu := by
    rw [modTwoS]
    simp only [hu, ↓reduceDIte]
  refine ⟨hZ0, ?_, ?_, ?_⟩
  · rw [hS, constantCoeff_substInvOfIsUnit]
  · rw [hS, modTwoComp]
    exact subst_substInvOfIsUnit_right modTwoZ hZ0 hu
  · rw [hS, modTwoComp]
    exact subst_substInvOfIsUnit_left modTwoZ hZ0 hu

/-- `1 + z = E(s³)³/E(s)⁹`, from `modTwo_eta_identity`. -/
theorem modTwo_one_add_Z :
    (1 + modTwoZ) * modTwoEta ^ 9 = expand 3 three_ne_zero modTwoEta ^ 3 := by
  have h12 : modTwoEta ^ 12 ≠ 0 := pow_ne_zero 12 modTwoJacobi_eta_ne_zero
  have hi : modTwoEta ^ 12 * modTwoEta⁻¹ ^ 12 = 1 := by
    rw [← mul_pow, modTwoBridge_eta_mul_inv, one_pow]
  have he := modTwo_eta_identity
  refine mul_right_cancel₀ h12 ?_
  rw [modTwoZ]
  generalize modTwoEta⁻¹ = i at hi ⊢
  generalize expand 3 three_ne_zero modTwoEta = b at he ⊢
  generalize modTwoEta = a at hi he ⊢
  linear_combination (X * b ^ 12 * a ^ 9) * hi - a ^ 9 * he

/-- `(1 + z)⁴ = E(s³)¹² E(s)⁻³⁶`. -/
theorem modTwoBridge_one_add_Z_pow :
    (1 + modTwoZ) ^ 4 = expand 3 three_ne_zero modTwoEta ^ 12 * modTwoEta⁻¹ ^ 36 := by
  have hi : modTwoEta ^ 36 * modTwoEta⁻¹ ^ 36 = 1 := by
    rw [← mul_pow, modTwoBridge_eta_mul_inv, one_pow]
  have h1 := modTwo_one_add_Z
  have h4 : (1 + modTwoZ) ^ 4 * modTwoEta ^ 36 = expand 3 three_ne_zero modTwoEta ^ 12 := by
    rw [show expand 3 three_ne_zero modTwoEta ^ 12 = (expand 3 three_ne_zero modTwoEta ^ 3) ^ 4 by
      ring, ← h1]
    ring
  linear_combination modTwoEta⁻¹ ^ 36 * h4 - (1 + modTwoZ) ^ 4 * hi

/-- `Δ(s) = s Θ(s)⁸ = z/(1+z)⁴` and `Δ(s³) = z³/(1+z)⁴` (in the `s`-variable). -/
theorem modTwo_delta_Z :
    X * thetaTowerJacobi ^ 8 * (1 + modTwoZ) ^ 4 = modTwoZ ∧
      X ^ 3 * expand 3 three_ne_zero thetaTowerJacobi ^ 8 * (1 + modTwoZ) ^ 4 = modTwoZ ^ 3 := by
  have hi : modTwoEta ^ 24 * modTwoEta⁻¹ ^ 24 = 1 := by
    rw [← mul_pow, modTwoBridge_eta_mul_inv, one_pow]
  rw [modTwoBridge_one_add_Z_pow, ← modTwo_jacobi, map_pow, modTwoZ]
  generalize modTwoEta⁻¹ = i at hi ⊢
  generalize expand 3 three_ne_zero modTwoEta = b
  generalize modTwoEta = a at hi ⊢
  constructor
  · linear_combination (X * b ^ 12 * i ^ 12) * hi
  · ring

/-! ### Reduction of the bridge modulo two -/

/-- Over `F₂`, `f(q^{2k}) = f(q^k)²`. -/
theorem modTwoBridge_expand_two_mul (k : ℕ) (hk : k ≠ 0) (h2k : 2 * k ≠ 0) (f : (ZMod 2)⟦X⟧) :
    expand (2 * k) h2k f = expand k hk f ^ 2 := by
  rw [expand_mul 2 two_ne_zero k hk, bulkModTwo_expand_two]

/-- Over `F₂`, `f(q⁴) = f(q)⁴`. -/
theorem modTwoBridge_expand_four (f : (ZMod 2)⟦X⟧) : expand 4 four_ne_zero f = f ^ 4 := by
  have h := modTwoBridge_expand_two_mul 2 two_ne_zero (by norm_num) f
  rw [bulkModTwo_expand_two] at h
  rw [show f ^ 4 = (f ^ 2) ^ 2 by ring]
  exact h

/-- Over `F₂`, `f(q⁶) = f(q³)²`. -/
theorem modTwoBridge_expand_six (f : (ZMod 2)⟦X⟧) :
    expand 6 (by norm_num) f = expand 3 three_ne_zero f ^ 2 :=
  modTwoBridge_expand_two_mul 3 three_ne_zero (by norm_num) f

/-- Over `F₂`, `f(q¹²) = f(q³)⁴`. -/
theorem modTwoBridge_expand_twelve (f : (ZMod 2)⟦X⟧) :
    expand 12 (by norm_num) f = expand 3 three_ne_zero f ^ 4 := by
  have h := modTwoBridge_expand_two_mul 6 (by norm_num) (by norm_num) f
  rw [modTwoBridge_expand_six] at h
  rw [show expand 3 three_ne_zero f ^ 4 = (expand 3 three_ne_zero f ^ 2) ^ 2 by ring]
  exact h

/-- Reduction modulo two of `E(s^d)`. -/
theorem modTwoBridge_map_eta (d : ℕ) (hd : d ≠ 0) :
    map (Int.castRingHom (ZMod 2)) (expand d hd modTwoEtaInt) = expand d hd modTwoEta := by
  rw [map_expand, modTwoEtaInt, thetaTowerProd_map, modTwoEta]

/-- Reduction modulo two of `D(s^d)`. -/
theorem modTwoBridge_map_D (d : ℕ) (hd : d ≠ 0) :
    map (Int.castRingHom (ZMod 2)) (expand d hd modTwoDInt) = expand d hd modTwoD := by
  rw [map_expand, modTwoDInt, thetaTowerProd_map, modTwoD]

/-- Reduction modulo two commutes with substitution: the image of `F ∘ T` (`T(0) = 0`) is the
composite of the images. -/
theorem modTwoBridge_map_subst {T : ℤ⟦X⟧} (hT : constantCoeff T = 0) (F : ℤ⟦X⟧) :
    map (Int.castRingHom (ZMod 2)) (PowerSeries.subst T F) =
      PowerSeries.subst (map (Int.castRingHom (ZMod 2)) T)
        (map (Int.castRingHom (ZMod 2)) F) :=
  PowerSeries.map_subst (HasSubst.of_constantCoeff_zero' hT) F

/-- Substituting a series without constant term commutes with inverses of series with nonzero
constant coefficient. -/
theorem modTwoBridge_subst_inv (g f : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0)
    (hf : constantCoeff f ≠ 0) :
    modTwoSubstHom g hg f⁻¹ = (modTwoSubstHom g hg f)⁻¹ := by
  refine (PowerSeries.eq_inv_iff_mul_eq_one ?_).mpr ?_
  · rwa [modTwoSubstHom_apply, bulkModTwo_constantCoeff_subst _ _ hg]
  · rw [← map_mul, PowerSeries.inv_mul_cancel _ hf, map_one]

/-- Existence of the integral `ν` of the bridge: `ν (E(s⁴)E(s⁶))⁶ = (E(s²)E(s¹²))⁶`. -/
theorem modTwoBridge_exists_nu : ∃ ν : ℤ⟦X⟧,
    ν * (expand 4 four_ne_zero modTwoEtaInt * expand 6 (by norm_num) modTwoEtaInt) ^ 6 =
      (expand 2 two_ne_zero modTwoEtaInt * expand 12 (by norm_num) modTwoEtaInt) ^ 6 := by
  have h0 : constantCoeff ((expand 4 four_ne_zero modTwoEtaInt *
      expand 6 (by norm_num) modTwoEtaInt) ^ 6) = ((1 : ℤˣ) : ℤ) := by
    rw [map_pow, map_mul, constantCoeff_expand, constantCoeff_expand, modTwoEtaInt,
      thetaTowerProd_constantCoeff]
    norm_num
  exact ⟨_ * PowerSeries.invOfUnit _ 1,
    by rw [mul_assoc, PowerSeries.invOfUnit_mul _ 1 h0, mul_one]⟩

/-- The reduction of `ν` modulo two is `(E(s³)/E(s))¹²`: `ν̄ E(s)¹² = E(s³)¹²`. -/
theorem modTwoBridge_nu_map (ν : ℤ⟦X⟧)
    (hν : ν * (expand 4 four_ne_zero modTwoEtaInt * expand 6 (by norm_num) modTwoEtaInt) ^ 6 =
      (expand 2 two_ne_zero modTwoEtaInt * expand 12 (by norm_num) modTwoEtaInt) ^ 6) :
    map (Int.castRingHom (ZMod 2)) ν * modTwoEta ^ 12 =
      expand 3 three_ne_zero modTwoEta ^ 12 := by
  have h := congrArg (map (Int.castRingHom (ZMod 2))) hν
  simp only [map_mul, map_pow, modTwoBridge_map_eta, modTwoBridge_expand_four,
    modTwoBridge_expand_six, modTwoBridge_expand_twelve, bulkModTwo_expand_two] at h
  have hb : expand 3 three_ne_zero modTwoEta ≠ 0 :=
    modTwoBridge_ne_zero (by rw [constantCoeff_expand, modTwoBridge_eta_constantCoeff])
  have hab : modTwoEta ^ 12 * expand 3 three_ne_zero modTwoEta ^ 12 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 12 modTwoJacobi_eta_ne_zero) (pow_ne_zero 12 hb)
  refine mul_right_cancel₀ hab ?_
  linear_combination h

/-- The reduction of `v = sν` modulo two is `z(s)`. -/
theorem modTwoBridge_nu_Z (ν : ℤ⟦X⟧)
    (hν : ν * (expand 4 four_ne_zero modTwoEtaInt * expand 6 (by norm_num) modTwoEtaInt) ^ 6 =
      (expand 2 two_ne_zero modTwoEtaInt * expand 12 (by norm_num) modTwoEtaInt) ^ 6) :
    X * map (Int.castRingHom (ZMod 2)) ν = modTwoZ := by
  have hi : modTwoEta ^ 12 * modTwoEta⁻¹ ^ 12 = 1 := by
    rw [← mul_pow, modTwoBridge_eta_mul_inv, one_pow]
  have h := modTwoBridge_nu_map ν hν
  rw [modTwoZ]
  linear_combination X * (modTwoEta⁻¹ ^ 12 * h - map (Int.castRingHom (ZMod 2)) ν * hi)

/-- **The reduced bridge**: `(1 + z²) Φ̄(z/(1+z²)) = ν̄ D(s)²⁴ D(s³)⁷²` in `F₂[[s]]`. -/
theorem modTwoBridge_reduced (hB : modTwoBridgeHyp) (ν : ℤ⟦X⟧)
    (hν : ν * (expand 4 four_ne_zero modTwoEtaInt * expand 6 (by norm_num) modTwoEtaInt) ^ 6 =
      (expand 2 two_ne_zero modTwoEtaInt * expand 12 (by norm_num) modTwoEtaInt) ^ 6) :
    (1 + modTwoZ ^ 2) *
        PowerSeries.subst (modTwoZ * (1 + modTwoZ ^ 2)⁻¹)
          (map (Int.castRingHom (ZMod 2)) cubicPhi) =
      map (Int.castRingHom (ZMod 2)) ν * modTwoD ^ 24 * expand 3 three_ne_zero modTwoD ^ 72 := by
  have hνZ := modTwoBridge_nu_Z ν hν
  have hT : constantCoeff (X * ν * PowerSeries.invOfUnit (1 + (X * ν) ^ 2) 1) = 0 := by simp
  have hI : map (Int.castRingHom (ZMod 2)) (PowerSeries.invOfUnit (1 + (X * ν) ^ 2) 1) =
      (1 + modTwoZ ^ 2)⁻¹ := by
    refine (PowerSeries.eq_inv_iff_mul_eq_one ?_).mpr ?_
    · simp [modTwoBridge_Z_constantCoeff]
    · have h1 := congrArg (map (Int.castRingHom (ZMod 2)))
        (PowerSeries.invOfUnit_mul (1 + (X * ν) ^ 2) 1 (by simp))
      rwa [map_mul, map_add, map_one, map_pow, map_mul, map_X, hνZ] at h1
  have h := congrArg (map (Int.castRingHom (ZMod 2))) (hB ν hν)
  simp only [map_mul, map_pow, map_add, map_one, map_X, modTwoBridge_map_D,
    modTwoBridge_expand_four, modTwoBridge_expand_six, modTwoBridge_expand_twelve,
    bulkModTwo_expand_two] at h
  rw [modTwoBridge_map_subst hT, map_mul, map_mul, map_X, hI, hνZ] at h
  have hd : expand 3 three_ne_zero modTwoD ≠ 0 :=
    modTwoBridge_ne_zero (by rw [constantCoeff_expand, modTwoBridge_D_constantCoeff])
  have hd0 : modTwoD ≠ 0 := modTwoBridge_ne_zero modTwoBridge_D_constantCoeff
  have hm : modTwoD ^ 8 * expand 3 three_ne_zero modTwoD ^ 24 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 8 hd0) (pow_ne_zero 24 hd)
  refine mul_right_cancel₀ hm ?_
  linear_combination h

/-- **The bulk identity at `z(s)`**: `Ḡ(z(s))² = (1 + z²)³ Φ̄(z/(1+z²))` in `F₂[[s]]`. -/
theorem modTwoBridge_bulk_Z (E : ℤ⟦X⟧) (hE1 : constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E) :
    modTwoComp (modTwoComp (map (Int.castRingHom (ZMod 2)) E) (X ^ 2)) modTwoZ ^ 2 =
      (1 + modTwoZ ^ 2) ^ 3 *
        PowerSeries.subst (modTwoZ * (1 + modTwoZ ^ 2)⁻¹)
          (map (Int.castRingHom (ZMod 2)) cubicPhi) := by
  have hZ0 := modTwoBridge_Z_constantCoeff
  have hz : HasSubst modTwoZ := HasSubst.of_constantCoeff_zero' hZ0
  have hw : HasSubst (X * (1 + X ^ 2 : (ZMod 2)⟦X⟧)⁻¹) :=
    HasSubst.of_constantCoeff_zero' bulkModTwo_constantCoeff_ratio
  have h := congrArg (modTwoSubstHom modTwoZ hZ0) (bulkModTwo E hE1 hE)
  rw [map_pow, map_mul, map_pow, map_add, map_one, map_pow, modTwoSubstHom_X,
    modTwoSubstHom_apply, modTwoSubstHom_apply, subst_comp_subst_apply hw hz,
    ← modTwoSubstHom_apply _ hZ0 (X * _), map_mul, modTwoSubstHom_X,
    modTwoBridge_subst_inv _ _ hZ0 (by simp), map_add, map_one, map_pow, modTwoSubstHom_X] at h
  exact h

/-- **Reduction of the bridge** (with the proved bulk identity `bulkModTwo`):
`Ḡ(z(s)) = J(s)⁴` in `F₂[[s]]`. -/
theorem modTwo_bridge_s (hB : modTwoBridgeHyp) (E : ℤ⟦X⟧) (hE1 : constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E) :
    modTwoComp (modTwoComp (map (Int.castRingHom (ZMod 2)) E) (X ^ 2)) modTwoZ =
      modTwoJ ^ 4 := by
  have hchar : CharP (ZMod 2)⟦X⟧ 2 := bulkModTwo_charP
  obtain ⟨ν, hν⟩ := modTwoBridge_exists_nu
  have hA := modTwoBridge_bulk_Z E hE1 hE
  have hR := modTwoBridge_reduced hB ν hν
  have hC := modTwoBridge_nu_map ν hν
  have hD := modTwo_one_add_Z
  have hi := modTwoBridge_eta_mul_inv
  have hsq : (1 + modTwoZ) ^ 2 = 1 + modTwoZ ^ 2 := by rw [CharTwo.add_sq, one_pow]
  apply bulkModTwo_sq_injective
  rw [modTwoJ]
  generalize modTwoComp (modTwoComp (map (Int.castRingHom (ZMod 2)) E) (X ^ 2)) modTwoZ = G
    at hA ⊢
  generalize PowerSeries.subst (modTwoZ * (1 + modTwoZ ^ 2)⁻¹)
    (map (Int.castRingHom (ZMod 2)) cubicPhi) = P at hA hR
  generalize map (Int.castRingHom (ZMod 2)) ν = n at hR hC
  generalize modTwoEta⁻¹ = i at hi ⊢
  generalize expand 3 three_ne_zero modTwoEta = b at hC hD ⊢
  generalize expand 3 three_ne_zero modTwoD = e at hR ⊢
  generalize modTwoD = d at hR ⊢
  generalize modTwoEta = a at hC hD hi ⊢
  generalize modTwoZ = z at hA hR hD hsq
  calc G ^ 2 = (1 + z ^ 2) ^ 2 * ((1 + z ^ 2) * P) := by rw [hA]; ring
    _ = ((1 + z) ^ 2) ^ 2 * (n * d ^ 24 * e ^ 72) * (a * i) ^ 48 := by
      rw [hR, ← hsq, hi]; ring
    _ = ((1 + z) * a ^ 9) ^ 4 * (n * a ^ 12) * i ^ 48 * d ^ 24 * e ^ 72 := by ring
    _ = ((i ^ 6 * b ^ 3 * d ^ 3 * e ^ 9) ^ 4) ^ 2 := by rw [hD, hC]; ring

/-- **Model-specific identity in `z`**: `Ḡ(z) = 𝔍(z)⁴`. -/
theorem modTwo_bridge_z (hB : modTwoBridgeHyp) (E : ℤ⟦X⟧) (hE1 : constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E) :
    map (Int.castRingHom (ZMod 2)) (expand 2 two_ne_zero E) = modTwoJz ^ 4 := by
  obtain ⟨hZ0, hS0, hZS, -⟩ := modTwo_S_spec
  have hz : HasSubst modTwoZ := HasSubst.of_constantCoeff_zero' hZ0
  have hs : HasSubst modTwoS := HasSubst.of_constantCoeff_zero' hS0
  have h := congrArg (fun f ↦ modTwoComp f modTwoS) (modTwo_bridge_s hB E hE1 hE)
  simp only [modTwoComp] at h hZS
  rw [subst_comp_subst_apply hz hs, hZS, X_subst, subst_pow hs] at h
  rw [map_expand, expand_apply, modTwoJz, modTwoComp]
  exact h

end Ising3D
