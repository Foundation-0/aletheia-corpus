import Ising.Shared.Theta.HasseDerivatives.Main
import Ising.Shared.Arithmetic.Integrality.EulerIntegral

/-!
# A conditional obstruction to D-finiteness of the partition function per site

Let `E ∈ 1 + tℤ[[t]]` and `G(z) = E(z²)`. If the normalised Hasse derivatives of `G`, reduced
modulo two, generate field extensions of unbounded degree over `F₂(z)`, then none of the
following is D-finite: `E` (in the variable `t`), `G` (in the variable `z`), and any series
`𝒵` with `𝒵² (1 - z²)³ = 4 G²`.

For the Ising model `E = exp p` is the exponential of the isotropic high-temperature series
(`exp_isotropicSeries_integral`), `z = tanh K`, `t = z²`, and `𝒵 = 2 (1 - z²)^{-3/2} G` is the
partition function per site. The hypothesis on the Hasse derivatives is the field theorem of the
report `partition_nonholonomicity_proved.tex` (its Theorems 5.1 and 7.1); it is NOT proved in
this library, and the statements below are conditional on it.
-/

open PowerSeries

namespace Ising3D

/-- **Conditional obstruction.** Let `E` be an integral power series with constant coefficient
`1` and `G(z) = E(z²)`. Suppose that for every `n` finitely many of the normalised Hasse
derivatives `∂^{[j]}G / G`, reduced modulo two, generate an extension of `F₂(z)` of degree at
least `n`. Then `E` is not D-finite, `G` is not D-finite, and no power series `𝒵` with
`𝒵² (1 - z²)³ = 4 G²` is D-finite. -/
theorem partitionObs_not_isDFinite (E : ℤ⟦X⟧) (hE1 : constantCoeff E = 1)
    (h : ∀ n : ℕ, ∃ T : Finset ℕ, n ≤ Module.finrank (RatFunc (ZMod 2))
      (IntermediateField.adjoin (RatFunc (ZMod 2))
        (hasseObsJetBar 2 (expand 2 two_ne_zero E) '' (T : Set ℕ)))) :
    ¬ IsDFinite (map (Int.castRingHom ℂ) E) ∧
      ¬ IsDFinite (map (Int.castRingHom ℂ) (expand 2 two_ne_zero E)) ∧
      ∀ Zs : ℂ⟦X⟧,
        Zs ^ 2 * (1 - X ^ 2) ^ 3 = 4 * map (Int.castRingHom ℂ) (expand 2 two_ne_zero E) ^ 2 →
          ¬ IsDFinite Zs := by
  have hG1 : constantCoeff (expand 2 two_ne_zero E) = 1 := by
    rw [constantCoeff_expand, hE1]
  have hG : ¬ IsDFinite (map (Int.castRingHom ℂ) (expand 2 two_ne_zero E)) :=
    hasseObs_not_isDFinite_of_finrank 2 _ hG1 h
  refine ⟨fun hE ↦ hG ?_, hG, fun Zs hZ hD ↦ hG ?_⟩
  · rw [map_expand]
    exact (hasseObs_isDFinite_expand_two_iff _).2 hE
  · set Gc : ℂ⟦X⟧ := map (Int.castRingHom ℂ) (expand 2 two_ne_zero E) with hGc
    have hGc1 : constantCoeff Gc = 1 := by
      rw [hGc, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
        coeff_zero_eq_constantCoeff_apply, hG1]
      simp
    -- the constant coefficient of `Zs` is nonzero
    have hZ0 : constantCoeff Zs ≠ 0 := by
      intro h0
      have := congrArg constantCoeff hZ
      simp [h0, hGc1, map_ofNat] at this
    -- `A = Gc * Zs⁻¹` satisfies `A² = (1 - X²)³ / 4`, a polynomial, and `A * Zs = Gc`
    have hZinv : Zs * Zs⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hZ0
    set A : ℂ⟦X⟧ := Gc * Zs⁻¹ with hA
    have hAZ : A * Zs = Gc := by
      rw [hA, mul_assoc, mul_comm Zs⁻¹ Zs, hZinv, mul_one]
    have h4 : (4 : ℂ⟦X⟧) * A ^ 2 = (1 - X ^ 2) ^ 3 := by
      have : (4 : ℂ⟦X⟧) * A ^ 2 = 4 * Gc ^ 2 * (Zs⁻¹) ^ 2 := by rw [hA]; ring
      rw [this, ← hZ]
      calc Zs ^ 2 * (1 - X ^ 2) ^ 3 * Zs⁻¹ ^ 2
          = (Zs * Zs⁻¹) ^ 2 * (1 - X ^ 2) ^ 3 := by ring
        _ = (1 - X ^ 2) ^ 3 := by rw [hZinv]; ring
    have hC : PowerSeries.C (1 / 4 : ℂ) * 4 = 1 := by
      rw [← map_ofNat (PowerSeries.C (R := ℂ)) 4, ← map_mul]
      norm_num
    have hA2' : A ^ 2 = PowerSeries.C (1 / 4 : ℂ) * (1 - X ^ 2) ^ 3 := by
      calc A ^ 2 = PowerSeries.C (1 / 4 : ℂ) * 4 * A ^ 2 := by rw [hC, one_mul]
        _ = PowerSeries.C (1 / 4 : ℂ) * (1 - X ^ 2) ^ 3 := by rw [mul_assoc, h4]
    have hA2 : A ^ 2 = ((Polynomial.C (1 / 4 : ℂ) * (1 - Polynomial.X ^ 2) ^ 3 : Polynomial ℂ) :
        ℂ⟦X⟧) := by
      rw [hA2']
      push_cast
      rfl
    have hP : (Polynomial.C (1 / 4 : ℂ) * (1 - Polynomial.X ^ 2) ^ 3 : Polynomial ℂ) ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval 0) h0
      norm_num at this
    rw [← hAZ]
    exact (hasseObs_isDFinite_mul_iff_of_pow_eq A Zs 2 two_ne_zero _ hP hA2).2 hD

/-- **Conditional non-holonomicity for the Ising model.** Let `E` be the integral series with
`exp p = E`, `p` the isotropic high-temperature series in `t = tanh² K`. Under the unbounded
degree hypothesis on the Hasse derivatives of `G(z) = E(z²)` modulo two, the series `exp p`,
the bulk unit `G` and every `𝒵` with `𝒵² (1 - z²)³ = 4 G²` (the partition function per site
`2 (1 - z²)^{-3/2} G`) are not D-finite. -/
theorem ising_partition_not_isDFinite_of_jets (E : ℤ⟦X⟧) (hE1 : constantCoeff E = 1)
    (_hE : (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E)
    (h : ∀ n : ℕ, ∃ T : Finset ℕ, n ≤ Module.finrank (RatFunc (ZMod 2))
      (IntermediateField.adjoin (RatFunc (ZMod 2))
        (hasseObsJetBar 2 (expand 2 two_ne_zero E) '' (T : Set ℕ)))) :
    ¬ IsDFinite (map (Int.castRingHom ℂ) E) ∧
      ¬ IsDFinite (map (Int.castRingHom ℂ) (expand 2 two_ne_zero E)) ∧
      ∀ Zs : ℂ⟦X⟧,
        Zs ^ 2 * (1 - X ^ 2) ^ 3 = 4 * map (Int.castRingHom ℂ) (expand 2 two_ne_zero E) ^ 2 →
          ¬ IsDFinite Zs :=
  partitionObs_not_isDFinite E hE1 h

end Ising3D
