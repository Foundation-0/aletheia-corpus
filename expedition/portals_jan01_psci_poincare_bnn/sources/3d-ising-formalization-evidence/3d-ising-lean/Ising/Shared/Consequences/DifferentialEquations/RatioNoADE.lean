import Ising.Shared.Anisotropic.Poles.RatioPole
import Ising.Shared.Anisotropic.DifferentialEquations.Transverse

/-!
# No algebraic differential equation for `F^ρ(q, u)`: statement C26 of `Challenge_full.lean`

For every rational `ρ > 0` the plane germ `F^ρ(q, u) = f(q, u, ρ u)` of the anisotropic
high-temperature free energy (the plane `z² = ρ y²`) satisfies no algebraic differential
equation over `ℂ(q, u)`.

The coefficient of `u^n` is `T^ρ_n = Σ_{j+k=n} ρ^k R_{j,k}`. The direction-graded bridge
(`SliceGraded.lean`) and the strip normal form give, slice by slice, regularity at a primitive
`r`-th root of unity `ζ` for `j + k < 2r - 1` and the residue at `j + k = 2r - 1`
(`SlicePole.lean`). The weighted sum of the residues is half a sum of squares of real numbers,
`Σ_S [(Σ_J s^{n₂(J)} a_J)² + (Σ_J (-s)^{n₂(J)} a_J)²]` with `s = √ρ`, and the caterpillar makes it
positive (`RatioPole.lean`). Hence `T^ρ_n` is regular at `ζ` for `n < 2r - 1` and `T^ρ_{2r-1}`
is not, for every prime `r`, and `not_satisfiesADE₂_of_fresh_poles` (`ADECore.lean`) applies.
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-- The pole structure of the layers of `F^ρ`, `ρ > 0`: for `r ≥ 2` and a primitive `r`-th root
of unity `ζ`, every rational function with expansion `T^ρ_n`, `n < 2r - 1`, is regular at `ζ`,
and no rational function with expansion `T^ρ_{2r-1}` is. -/
theorem transverseRatio_poles {ρ : ℚ} (hρ : 0 < ρ) {r : ℕ} (hr : 2 ≤ r) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) :
    (∀ n < 2 * r - 1, ∀ R : RatFunc ℚ,
      (R : ℚ⸨X⸩) = ((uLayer n (transverseRatio ρ) : ℚ⟦X⟧) : ℚ⸨X⸩) → R ∈ regAt ζ) ∧
    ∀ R : RatFunc ℚ,
      (R : ℚ⸨X⸩) = ((uLayer (2 * r - 1) (transverseRatio ρ) : ℚ⟦X⟧) : ℚ⸨X⸩) → R ∉ regAt ζ := by
  refine ⟨fun n hn R hR ↦ ?_, fun R hR ↦ ?_⟩
  · rw [coe_ratFunc_injective (hR.trans (coe_ratioRat ρ n (2 * n) le_rfl).symm)]
    exact ratioRat_mem_regAt hζ ρ (by omega) _
  · rw [coe_ratFunc_injective
      (hR.trans (coe_ratioRat ρ (2 * r - 1) (2 * (2 * r - 1)) le_rfl).symm)]
    exact notMem_regAt_of_residue_ne_zero hζ
      (ratioRat_residue_ne_zero hζ hr hρ (by omega) (by omega))

/-- **C26** (Theorem A45 (N1), "the same holds for `F^ρ`", `z² = ρ y²`, `ρ ∈ ℚ_{>0}`). -/
theorem transverseRatio_no_ADE (ρ : ℚ) (hρ : 0 < ρ) :
    ¬ SatisfiesADE₂ (MvPowerSeries.map (algebraMap ℚ ℂ) (transverseRatio ρ)) := by
  refine not_satisfiesADE₂_of_fresh_poles _ (fun n ↦ ?_) fun r₀ ↦ ?_
  · rw [uLayer_map]
    exact ade_map_mem_ratSeriesC (coe_ratioRat ρ n (2 * n) le_rfl)
  · obtain ⟨r, hr₀, hr⟩ := Nat.exists_infinite_primes r₀
    refine ⟨r, hr₀, hr, fun ζ hζ ↦ ⟨fun m hm ↦ ?_, ?_⟩⟩
    · rw [uLayer_map, ade_map_mem_regSeries_iff (coe_ratioRat ρ m (2 * m) le_rfl)]
      exact (transverseRatio_poles hρ hr.two_le hζ).1 m hm _
        (coe_ratioRat ρ m (2 * m) le_rfl)
    · rw [uLayer_map, ade_map_mem_regSeries_iff
        (coe_ratioRat ρ (2 * r - 1) (2 * (2 * r - 1)) le_rfl)]
      exact (transverseRatio_poles hρ hr.two_le hζ).2 _
        (coe_ratioRat ρ (2 * r - 1) (2 * (2 * r - 1)) le_rfl)

end Ising3D
