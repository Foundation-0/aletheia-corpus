import Ising.Shared.Theta.CharacteristicTwo.Gauge
import Ising.Shared.Isotropic.Partition.PartitionObstruction

/-!
# Stages E4-E5: the characteristic-two field theorem and non-holonomicity modulo the bridge

Assembly of the characteristic-two field theorem (see `ThetaTowerDefs.lean`): the fields of
fourth powers of the jets of `𝔍` have unbounded degree over `F₂(z)` (`thetaTower_unbounded4`,
proved from the statements of the earlier stages), the library's reduced jets of `G = E(z²)` are
fourth powers of jets of `𝔍` (`modTwo_jetBar_eq`), hence the hypothesis of
`ising_partition_not_isDFinite_of_jets` holds (`modTwo_discharge`, proved from
`modTwo_jetBar_eq` and `thetaTower_unbounded4` with the index set `{4i : i < K₀}`) and, under
the bridge hypothesis `modTwoBridgeHyp`, the partition function per site of the
three-dimensional Ising model is not D-finite (`modTwo_ising_not_isDFinite`).
-/

open PowerSeries

namespace Ising3D

/-- **Unbounded degree** of the fields of fourth powers of the jets of `𝔍`. -/
theorem thetaTower_unbounded4 :
    ∀ N : ℕ, ∃ K₀ : ℕ, N ≤ Module.finrank (RatFunc (ZMod 2)) (modTwoJetField4 modTwoJz K₀) :=
  thetaTower_stabilization (modTwoJetField4 modTwoJz) (thetaTowerField4 modTwoS)
    (modTwo_jetField4_mono _) (thetaTower_mono4 _)
    (fun n ↦ by
      have := thetaTower_finiteDimensional n
      exact FiniteDimensional.of_injective
        (IntermediateField.inclusion (thetaTower_field4_le modTwoS n)).toLinearMap
        (IntermediateField.inclusion (thetaTower_field4_le modTwoS n)).injective)
    thetaTower_finrank_ge4 thetaTower_actual_le4 thetaTower_actual_ge4

/-- The library's reduced jets of `G = E(z²)` are fourth powers of the jets of `𝔍`. -/
theorem modTwo_jetBar_eq (hB : modTwoBridgeHyp) (E : ℤ⟦X⟧) (hE1 : constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E) (j : ℕ) :
    hasseObsJetBar 2 (expand 2 two_ne_zero E) j =
      if 4 ∣ j then modTwoJet modTwoJz (j / 4) ^ 4 else 0 := by
  have hG1 : constantCoeff (expand 2 two_ne_zero E) = 1 := by
    rw [constantCoeff_expand, hE1]
  have h := modTwo_hasse_pow_two_pow modTwoJz 2 j
  rw [show (2 : ℕ) ^ 2 = 4 from rfl] at h
  rw [hasseObsJetBar_eq_div 2 _ hG1, modTwo_bridge_z hB E hE1 hE, h]
  split_ifs with hd
  · rw [modTwoJet, div_pow, map_pow, map_pow]
  · rw [map_zero, zero_div]

/-- **The characteristic-two field theorem** (discharges the hypothesis of
`ising_partition_not_isDFinite_of_jets`, given the bridge). -/
theorem modTwo_discharge (hB : modTwoBridgeHyp) (E : ℤ⟦X⟧) (hE1 : constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E) :
    ∀ n : ℕ, ∃ T : Finset ℕ, n ≤ Module.finrank (RatFunc (ZMod 2))
      (IntermediateField.adjoin (RatFunc (ZMod 2))
        (hasseObsJetBar 2 (expand 2 two_ne_zero E) '' (T : Set ℕ))) := by
  intro n
  obtain ⟨K₀, hK⟩ := thetaTower_unbounded4 n
  refine ⟨(Finset.range K₀).image (4 * ·), ?_⟩
  have hset : hasseObsJetBar 2 (expand 2 two_ne_zero E) ''
      (((Finset.range K₀).image (4 * ·) : Finset ℕ) : Set ℕ) =
      (fun j ↦ modTwoJet modTwoJz j ^ 4) '' Set.Iio K₀ := by
    ext x
    constructor
    · rintro ⟨_, hj, rfl⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hj)
      refine ⟨i, Finset.mem_range.mp hi, ?_⟩
      rw [modTwo_jetBar_eq hB E hE1 hE]
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left i (by norm_num : 0 < 4)]
    · rintro ⟨i, hi, rfl⟩
      refine ⟨4 * i, Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨i, Finset.mem_range.mpr hi, rfl⟩), ?_⟩
      rw [modTwo_jetBar_eq hB E hE1 hE]
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left i (by norm_num : 0 < 4)]
  rw [hset]
  exact hK

/-- **Non-holonomicity modulo the bridge**: under `modTwoBridgeHyp` (Proposition 4.1), `exp p`,
the bulk unit `G` and the per-site partition function are not D-finite. -/
theorem modTwo_ising_not_isDFinite (hB : modTwoBridgeHyp) (E : ℤ⟦X⟧) (hE1 : constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E) :
    ¬ IsDFinite (map (Int.castRingHom ℂ) E) ∧
      ¬ IsDFinite (map (Int.castRingHom ℂ) (expand 2 two_ne_zero E)) ∧
      ∀ Zs : ℂ⟦X⟧,
        Zs ^ 2 * (1 - X ^ 2) ^ 3 = 4 * map (Int.castRingHom ℂ) (expand 2 two_ne_zero E) ^ 2 →
          ¬ IsDFinite Zs :=
  ising_partition_not_isDFinite_of_jets E hE1 hE (modTwo_discharge hB E hE1 hE)

end Ising3D
