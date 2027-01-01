import Ising.Shared.Theta.Products.BulkModTwoGlue
import Ising.Shared.Lattice.Periods.TorusDetMain
import Ising.Shared.Lattice.Series.TorusHtMain

/-!
# The bulk identity modulo two for the three-dimensional Ising model

Let `E ∈ 1 + tℤ[[t]]` be the exponential of the isotropic high-temperature series `p(t)`,
`t = tanh² K`, so that `G(z) = E(z²)` is the bulk even-subgraph series in `z = tanh K`, and let
`Φ(t) = exp(-Σ_{m ≥ 1} u_m t^m / m) ∈ 1 + tℤ[[t]]` (`cubicPhi`), where `u_m` is the number of
closed walks of length `m` on `ℤ³`. Then, modulo two,

`Ḡ(z)² = (1 + z²)³ Φ̄(z / (1 + z²))`, equivalently `Ḡ(z) = (1 + z)³ Φ̄₁(z / (1 + z²))`

with `Φ(t) = Φ₁(t²)`. This is equation (3.3) of the report
`partition_nonholonomicity_proved.tex`. The inputs are the characteristic-two determinant
identity on the odd torus (`EvenDetMain.lean`), the agreement of the torus even-subgraph
polynomial with `G^{L³}` below order `L` (`torusHt_coeff_eq`), and the agreement of
`det(1 - tA_L)` with `Φ^{L³}` below order `L` (`torusDet_coeff_eq`); they are combined in
`bulkModTwo_of_torus`.
-/

open PowerSeries

namespace Ising3D

/-- **Bulk identity modulo two.** For the integral series `E = exp p` of the three-dimensional
Ising model and the lattice return product `Φ = cubicPhi`:
`Ē(z²)² = (1 + z²)³ Φ̄(z / (1 + z²))` in `F₂[[z]]`. -/
theorem bulkModTwo (E : ℤ⟦X⟧) (hE1 : constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E) :
    ((map (Int.castRingHom (ZMod 2)) E).subst (X ^ 2 : (ZMod 2)⟦X⟧)) ^ 2 =
      (1 + X ^ 2) ^ 3 *
        (map (Int.castRingHom (ZMod 2)) cubicPhi).subst
          (X * (1 + X ^ 2 : (ZMod 2)⟦X⟧)⁻¹) :=
  bulkModTwo_of_torus E cubicPhi (fun k ↦ k + 1) hE1 cubicPhi_constantCoeff
    (fun L _ hL k hk ↦ torusHt_coeff_eq L hL E hE1 hE k (by omega))
    (fun L _ hL k hk ↦ torusDet_coeff_eq L hL k (by omega))

/-- **Bulk identity modulo two, Frobenius form:** `Ē(z⁴) = (1 + z²)³ Φ̄(z / (1 + z²))`. -/
theorem bulkModTwo_frobenius (E : ℤ⟦X⟧) (hE1 : constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E) :
    (map (Int.castRingHom (ZMod 2)) E).subst (X ^ 4 : (ZMod 2)⟦X⟧) =
      (1 + X ^ 2) ^ 3 *
        (map (Int.castRingHom (ZMod 2)) cubicPhi).subst
          (X * (1 + X ^ 2 : (ZMod 2)⟦X⟧)⁻¹) :=
  bulkModTwo_frobenius_of_torus E cubicPhi (fun k ↦ k + 1) hE1 cubicPhi_constantCoeff
    (fun L _ hL k hk ↦ torusHt_coeff_eq L hL E hE1 hE k (by omega))
    (fun L _ hL k hk ↦ torusDet_coeff_eq L hL k (by omega))

/-- **Bulk identity modulo two, square-root form.** There is an integral series `Φ₁` with
`Φ(t) = Φ₁(t²)` such that `Ḡ(z) = Ē(z²) = (1 + z)³ Φ̄₁(z / (1 + z²))` in `F₂[[z]]`. -/
theorem bulkModTwo_sqrt (E : ℤ⟦X⟧) (hE1 : constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E) :
    ∃ Φ₁ : ℤ⟦X⟧, constantCoeff Φ₁ = 1 ∧ (∀ n, coeff (2 * n) cubicPhi = coeff n Φ₁) ∧
      (∀ n, coeff (2 * n + 1) cubicPhi = 0) ∧
      (map (Int.castRingHom (ZMod 2)) E).subst (X ^ 2 : (ZMod 2)⟦X⟧) =
        (1 + X) ^ 3 *
          (map (Int.castRingHom (ZMod 2)) Φ₁).subst (X * (1 + X ^ 2 : (ZMod 2)⟦X⟧)⁻¹) := by
  obtain ⟨Φ₁, h1, heven, hodd⟩ := cubicPhi_even
  exact ⟨Φ₁, h1, heven, hodd,
    bulkModTwo_sqrt_of_torus E cubicPhi Φ₁ (fun k ↦ k + 1) hE1 cubicPhi_constantCoeff
      (fun L _ hL k hk ↦ torusHt_coeff_eq L hL E hE1 hE k (by omega))
      (fun L _ hL k hk ↦ torusDet_coeff_eq L hL k (by omega)) heven hodd⟩

end Ising3D
