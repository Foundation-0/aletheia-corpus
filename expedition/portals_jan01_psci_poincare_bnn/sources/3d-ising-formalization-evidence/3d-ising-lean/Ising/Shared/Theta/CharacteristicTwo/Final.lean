import Ising.Shared.Theta.CharacteristicTwo.FieldTheorem
import Ising.Shared.Theta.CharacteristicTwo.BridgeProof

/-!
# The characteristic-two field theorem without the bridge hypothesis

The theorems of `ModTwoBridge.lean` and `ModTwoMain.lean` are stated under the bridge hypothesis
`modTwoBridgeHyp` (Proposition 4.1 in integral form), which holds by `modTwoBridgeHyp_holds`
(`ModTwoBridgeProof.lean`). This file feeds it in. Throughout, `E ∈ 1 + tℤ⟦t⟧` is the
exponential of the isotropic high-temperature series `p(t)`, `t = tanh² K`, of the
three-dimensional Ising model, and `G(z) = E(z²)`.

* `modTwo_bridge_z_unconditional`: `Ḡ(z) = 𝔍(z)⁴` in `F₂⟦z⟧`;
* `modTwo_jetBar_eq_unconditional`: the reduced Hasse jets of `G` are the fourth powers of the
  jets of `𝔍` in orders divisible by four, and vanish in the other orders;
* `modTwo_discharge_unconditional`: the fields generated over `F₂(z)` by finitely many reduced
  jets of `G` have unbounded degree;
* `modTwo_ising_not_isDFinite_unconditional`: `exp p`, the bulk unit `G` and the partition
  function per site are not D-finite;
* `modTwo_ising_not_isDFinite_closed`: the same statement with the integral series `E` supplied
  by `exp_isotropicSeries_integral`, hence without any hypothesis.

The first two statements are complete. The last three use the statements of the other stages of
the theta tower through `thetaTower_unbounded4` (`ModTwoMain.lean`), so they are complete exactly
when those stages are.
-/

open PowerSeries

namespace Ising3D

/-- **Model-specific identity in `z`**, without hypothesis: `Ḡ(z) = 𝔍(z)⁴` in `F₂⟦z⟧`, where
`Ḡ` is the reduction modulo two of `G(z) = E(z²)` and `𝔍 = J ∘ s`,
`J = E⁻⁶ E(q³)³ D³ D(q³)⁹` (Euler products), `s(z)` the compositional inverse of
`z(s) = s (E(s³)/E(s))¹²`. -/
theorem modTwo_bridge_z_unconditional (E : ℤ⟦X⟧) (hE1 : constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E) :
    map (Int.castRingHom (ZMod 2)) (expand 2 two_ne_zero E) = modTwoJz ^ 4 :=
  modTwo_bridge_z modTwoBridgeHyp_holds E hE1 hE

/-- The library's reduced jets of `G = E(z²)` are fourth powers of the jets of `𝔍`, without
hypothesis: `ā_j = (∂^{[j/4]} 𝔍 / 𝔍)⁴` if `4 ∣ j`, and `ā_j = 0` otherwise. -/
theorem modTwo_jetBar_eq_unconditional (E : ℤ⟦X⟧) (hE1 : constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E) (j : ℕ) :
    hasseObsJetBar 2 (expand 2 two_ne_zero E) j =
      if 4 ∣ j then modTwoJet modTwoJz (j / 4) ^ 4 else 0 :=
  modTwo_jetBar_eq modTwoBridgeHyp_holds E hE1 hE j

/-- **The characteristic-two field theorem**, without the bridge hypothesis: the fields
generated over `F₂(z)` by finitely many reduced Hasse jets of `G = E(z²)` have unbounded degree
(the hypothesis of `ising_partition_not_isDFinite_of_jets`). -/
theorem modTwo_discharge_unconditional (E : ℤ⟦X⟧) (hE1 : constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E) :
    ∀ n : ℕ, ∃ T : Finset ℕ, n ≤ Module.finrank (RatFunc (ZMod 2))
      (IntermediateField.adjoin (RatFunc (ZMod 2))
        (hasseObsJetBar 2 (expand 2 two_ne_zero E) '' (T : Set ℕ))) :=
  modTwo_discharge modTwoBridgeHyp_holds E hE1 hE

/-- **Non-holonomicity of the three-dimensional Ising model**, without the bridge hypothesis:
for the integral series `E = exp p`, the series `exp p`, the bulk unit `G(z) = E(z²)` and every
`𝒵` with `𝒵² (1 - z²)³ = 4 G²` (the partition function per site `2 (1 - z²)^{-3/2} G`) are not
D-finite. -/
theorem modTwo_ising_not_isDFinite_unconditional (E : ℤ⟦X⟧) (hE1 : constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E) :
    ¬ IsDFinite (map (Int.castRingHom ℂ) E) ∧
      ¬ IsDFinite (map (Int.castRingHom ℂ) (expand 2 two_ne_zero E)) ∧
      ∀ Zs : ℂ⟦X⟧,
        Zs ^ 2 * (1 - X ^ 2) ^ 3 = 4 * map (Int.castRingHom ℂ) (expand 2 two_ne_zero E) ^ 2 →
          ¬ IsDFinite Zs :=
  modTwo_ising_not_isDFinite modTwoBridgeHyp_holds E hE1 hE

/-- **Non-holonomicity of the three-dimensional Ising model**, closed form: there is an integral
series `E ∈ 1 + tℤ⟦t⟧` with `exp p = E` (`exp_isotropicSeries_integral`), and `exp p`, the bulk
unit `G(z) = E(z²)` and every `𝒵` with `𝒵² (1 - z²)³ = 4 G²` are not D-finite. -/
theorem modTwo_ising_not_isDFinite_closed :
    ∃ E : ℤ⟦X⟧, constantCoeff E = 1 ∧
      (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E ∧
      ¬ IsDFinite (map (Int.castRingHom ℂ) E) ∧
      ¬ IsDFinite (map (Int.castRingHom ℂ) (expand 2 two_ne_zero E)) ∧
      ∀ Zs : ℂ⟦X⟧,
        Zs ^ 2 * (1 - X ^ 2) ^ 3 = 4 * map (Int.castRingHom ℂ) (expand 2 two_ne_zero E) ^ 2 →
          ¬ IsDFinite Zs := by
  obtain ⟨E, hE1, hE⟩ := exp_isotropicSeries_integral
  exact ⟨E, hE1, hE, modTwo_ising_not_isDFinite_unconditional E hE1 hE⟩

end Ising3D
