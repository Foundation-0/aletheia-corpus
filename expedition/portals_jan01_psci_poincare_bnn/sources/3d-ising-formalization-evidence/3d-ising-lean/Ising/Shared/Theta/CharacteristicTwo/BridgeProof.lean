import Ising.Shared.ModularForms.LevelSix.Main
import Ising.Shared.Theta.Series.Definitions

/-!
# The bridge hypothesis of the characteristic-two field theorem holds

The only hypothesis of the characteristic-two field theorem is `modTwoBridgeHyp`
(`ThetaTowerDefs.lean`): Proposition 4.1 in integral denominator-free form, stated with the
Euler products `modTwoEtaInt = ∏ (1 - qⁿ)` and `modTwoDInt = ∏ (1 - qⁿ)^{n²}` of the theta tower.
It is proved in `BridgeMain.lean` as `bridge_prop41_int`, stated with the Euler products
`bridgeEta ℤ`, `bridgeDq ℤ` and the substitutions `bridgeExpand d`.

* `modTwoBridge_eta_eq`, `modTwoBridge_Dq_eq`: the two families of Euler products coincide
  (both are the coefficientwise products `∏ (1 - X^k)^{e k}`);
* `modTwoBridgeHyp_holds`: the bridge hypothesis holds.
-/

open PowerSeries

namespace Ising3D

/-- The Euler products of the bridge and of the theta tower coincide:
`bridgeEulerProd R e = thetaTowerProd e = ∏ (1 - X^k)^{e k}`. -/
theorem modTwoBridge_eulerProd_eq (R : Type*) [CommRing R] (e : ℕ → ℕ) :
    bridgeEulerProd R e = thetaTowerProd e :=
  rfl

/-- Euler's product over `ℤ` in the two notations: `bridgeEta ℤ = modTwoEtaInt`. -/
theorem modTwoBridge_eta_eq : bridgeEta ℤ = modTwoEtaInt :=
  rfl

/-- The product `D(q) = ∏ (1 - qⁿ)^{n²}` over `ℤ` in the two notations:
`bridgeDq ℤ = modTwoDInt`. -/
theorem modTwoBridge_Dq_eq : bridgeDq ℤ = modTwoDInt :=
  rfl

/-- **The bridge hypothesis holds**: Proposition 4.1 in integral denominator-free form
(`bridge_prop41_int`), restated with the Euler products of the theta tower. For every
`ν ∈ ℤ⟦s⟧` with `ν (E(s⁴) E(s⁶))⁶ = (E(s²) E(s¹²))⁶` and `v = sν`,
`(1 + v²) Φ(v/(1 + v²)) D(s²)⁴ D(s⁶)¹² = ν D(s⁴)⁸ D(s¹²)²⁴` in `ℤ⟦s⟧`. -/
theorem modTwoBridgeHyp_holds : modTwoBridgeHyp :=
  fun ν hν ↦ bridge_prop41_int ν hν

end Ising3D
