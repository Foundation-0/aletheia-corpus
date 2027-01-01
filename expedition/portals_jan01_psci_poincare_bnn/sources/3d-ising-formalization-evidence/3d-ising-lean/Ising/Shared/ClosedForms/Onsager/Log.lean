import Ising.Shared.ClosedForms.Onsager.LogEuler

/-!
# Onsager-type closed forms: the logarithmic derivative

If `F = c + Σ_i λ_i ⟨log P_i⟩` is of Onsager type (`⟨·⟩` the torus mean), then every Euler
derivative `δ_j F` is the torus mean of the rational series `A/B` with `B = Π_i P_i` and
`A = Σ_i λ_i (δ_j P_i) Π_{l ≠ i} P_l`: the Euler operator commutes with the torus mean, kills
the constant, and `B · δ_j(log B) = δ_j B` for `B(0) = 1`.
-/

namespace Ising3D

/-- **Logarithmic derivative of an Onsager-type series.** If `F` is of Onsager type then for each
coupling `j` the Euler derivative `δ_j F` is the torus mean of a rational series `A/B` with
`B(0, z) = 1`. -/
theorem onsager_euler_of_type {n : ℕ} {F : MvPowerSeries (Fin n) ℂ} (hF : OnsagerType F)
    (j : Fin n) : ∃ (m : ℕ) (g : onsager_Ser n m), onsager_IsRat g ∧
      onsager_euler j F = onsager_torusMean g := by
  obtain ⟨m, k, c, lam, P, hP, rfl⟩ := hF
  refine ⟨m, ∑ i, lam i • onsager_euler j (onsager_log (P i)), ?_, ?_⟩
  · exact onsager_lg_isRat_sum _ fun i =>
      onsager_lg_isRat_smul _ (onsager_lg_isRat_euler_log j (P i) (hP i))
  · rw [← onsager_lg_torusMeanL_apply, map_sum]
    simp_rw [map_smul, onsager_lg_torusMeanL_apply, ← onsager_lg_euler_torusMean]
    rw [← onsager_lg_der_apply, map_add, map_sum, onsager_lg_der_apply, onsager_lg_euler_C,
      zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.map_smul, onsager_lg_der_apply]

end Ising3D
