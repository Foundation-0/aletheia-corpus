import Ising.Shared.Lattice.Coefficients.MixedDifference

/-!
# The mixed-difference formula on the diagonal
-/

namespace Ising3D

/-- The `n`-th coefficient of the isotropic series is the eight-box mixed difference of the
`n`-th coefficients of the isotropic logarithms, as soon as every side is at least `2n + 1`. -/
theorem coeff_isotropicSeries_eq_mixedDifference (n : ℕ) (L : Fin 3 → ℕ)
    (hL : ∀ d, 2 * n + 1 ≤ L d) :
    PowerSeries.coeff n isotropicSeries =
      ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) *
        PowerSeries.coeff n (MvPowerSeries.rename (fun _ : Fin 3 ↦ ())
          (logSeries (bonds (box fun d ↦ L d - (ε d : ℕ)))) : PowerSeries ℚ) := by
  rw [isotropicSeries, PowerSeries.coeff_def (s := Finsupp.single () n) (n := n) (by simp)]
  simp only [MvPowerSeries.coeff_rename, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hm
  have hdeg : m.degree = n := by
    rw [← Finsupp.degree_mapDomain (fun _ : Fin 3 ↦ ()), hm, Finsupp.degree_single]
  exact coeff_htFreeEnergy_eq_mixedDifference m L fun d ↦ hdeg ▸ hL d

end Ising3D
