import Ising.Shared.Strips.Slices.SlicePole
import Ising.Shared.Anisotropic.Poles.PoleCapLam

/-!
# The pole-order cap for the slices: statement C29 of `Challenge_full.lean`

Let `ζ` be a primitive `r`-th root of unity and `R_{j,k} = slice htFreeEnergy j k` the
coefficient of `u^j v^k` in the free energy, the expansion of a rational function of `q`. For
`j + k = (2r - 1) + l` the pole of `R_{j,k}` at `ζ` has order at most `2l + 1`.

The proof joins two developments. The bridge of `SlicePole.lean` writes `R_{j,k}` as a mixed
difference of sums of coefficients of `log λ` of per-bond strips at monomials of degree
`2j + 2k = 4r - 2 + 2l`. The cap of `PoleCapLam.lean` bounds the pole order of each of these
coefficients by `2l + 1` (`bondLogLam_poleCap`); pole-order bounds pass to finite integer
combinations (`polarAt` is an additive subgroup) and give the multiplicity of `ζ` as a root of
the reduced denominator (`polarAt_rootMultiplicity_le`).
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-- The graded sums of coefficients of `log λ` of total degree `N` have a pole of order at most
`N + 3 - 4r` at a primitive `r`-th root of unity. -/
theorem bondDirSum_mem_polarAt {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (Ω : Finset Site)
    (N K : ℕ) : bondDirSum Ω N K ∈ polarAt ζ r (N + 3 - 4 * r) := by
  refine sum_mem fun μ hμ ↦ ?_
  rw [mem_polarAt_iff, ← degree_eq_of_mem_finsuppAntidiag (Finset.mem_filter.mp hμ).1]
  exact bondLogLam_poleCap hζ Ω (bonds Ω) μ

/-- `sliceRat j k N` has a pole of order at most `2j + 2k + 3 - 4r` at a primitive `r`-th root
of unity. -/
theorem sliceRat_mem_polarAt {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (j k N : ℕ) :
    sliceRat j k N ∈ polarAt ζ r (2 * j + 2 * k + 3 - 4 * r) :=
  sum_mem fun _ _ ↦ sum_mem fun _ _ ↦ regAt_mul_mem_polarAt
    (Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) _)
    (bondDirSum_mem_polarAt hζ _ _ _)

/-- The pole-order cap in the form "regular after multiplication": for `0 < r` and
`j + k = (2r - 1) + l`, every rational function `R` with expansion `R_{j,k}` satisfies
`(1 - q^r)^(2l + 1) R ∈ regAt ζ`. -/
theorem slice_htFreeEnergy_poleCap {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r)
    {j k l : ℕ} (hjk : j + k = 2 * r - 1 + l) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ (2 * l + 1) * R ∈ regAt ζ := by
  rw [eq_sliceRat_of_coe_eq (N := 2 * j + 2 * k) (by omega) (by omega) hR]
  have h := sliceRat_mem_polarAt hζ j k (2 * j + 2 * k)
  rwa [mem_polarAt_iff, show 2 * j + 2 * k + 3 - 4 * r = 2 * l + 1 by omega] at h

/-- **C29** (Theorem TP (a), pole-order cap): for `r ≥ 2`, `ζ` a primitive `r`-th root of unity
and `j + k = (2r - 1) + l`, the pole order of `R_{j,k}` at `ζ` is at most `2l + 1`. -/
theorem toppole_cap (r : ℕ) (hr : 2 ≤ r) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ r) (j k l : ℕ)
    (hjk : j + k = 2 * r - 1 + l) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    (R.denom.map (algebraMap ℚ ℂ)).rootMultiplicity ζ ≤ 2 * l + 1 :=
  polarAt_rootMultiplicity_le hζ (by omega)
    (slice_htFreeEnergy_poleCap hζ (by omega) hjk R hR)

end Ising3D
