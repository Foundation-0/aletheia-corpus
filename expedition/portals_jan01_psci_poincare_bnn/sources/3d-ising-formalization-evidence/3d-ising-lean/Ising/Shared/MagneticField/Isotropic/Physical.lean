import Ising.Shared.MagneticField.Isotropic.Coefficients
import Ising.Shared.HighField.LatticeGas.MayerLimit
import Ising.Shared.HighField.LatticeGas.MayerBulkLimit
import Ising.Shared.MagneticField.Isotropic.PhysEval

/-!
# The isotropic model in a field: identification with the physical pressure (locked statements)

The formal series `f(μ, w)` of `IsoFldDefs` is defined from the plus-boundary polynomials
`Ξ_L(μ, w)`. The coefficient of `μ^n` is a polynomial `B̃_n(w)` of degree at most `3n` in `w`
(a set of `n` sites has at most `6n` boundary bonds). Evaluated at `w = e^{-4K}` it is the Mayer
coefficient `b_n(K)` of the high-field expansion of the library (`mayerCoeff`, defined from the
free-boundary lattice-gas polynomials): both are sums, over the same normalised clusters, of
cluster weights, and the bulk cluster weight `bulkWeight K T` is the evaluation at `w = e^{-4K}`
of the formal cluster weight `isoFldM_w T`, because for `S ⊆ T` the cut count of `S` in the
neighbourhood of `T` is the number `|∂S|` of all bonds of `ℤ³` with exactly one end in `S`.

Hence, by the Lee–Yang theorem of the library (`fieldPressureSeries_eq_pressure`), for every
coupling `K ≥ 0` and every field `h > 0` the pressure is
`Ψ(K, h) = 3K + h + Σ_n B̃_n(e^{-4K}) e^{-2hn}`.
-/

open Filter Topology

namespace Ising3D

/-- `B̃_n(w) = Σ_{m ≤ 3n} [μ^n w^m] f · w^m`: the coefficient of `μ^n` in the formal reduced
pressure, a polynomial in `w`. -/
noncomputable def isoFld_fieldCoeff (n : ℕ) : Polynomial ℚ :=
  ∑ m ∈ Finset.range (3 * n + 1),
    Polynomial.monomial m (MvPowerSeries.coeff (lowT_mono n m) isoFld_freeEnergy)

/-- A monomial `μ^n w^m` of `f` has `m ≤ 3n`: a set of `n` sites has at most `6n` boundary
bonds. -/
theorem isoFld_coeff_eq_zero_of_lt (n m : ℕ) (h : 3 * n < m) :
    MvPowerSeries.coeff (lowT_mono n m) isoFld_freeEnergy = 0 := by
  rw [isoFldM_coeff_freeEnergy]
  exact Finset.sum_eq_zero fun T₀ _ ↦ isoFldY_coeff_w_eq_zero T₀ (by simpa using h)

/-- **The Mayer coefficients are the field coefficients.** For every real `K`,
`b_n(K) = B̃_n(e^{-4K})`. -/
theorem isoFld_mayerCoeff_eq (n : ℕ) (K : ℝ) :
    mayerCoeff n K = Polynomial.aeval (Real.exp (-4 * K)) (isoFld_fieldCoeff n) := by
  have hβ : mayerCoeff n K = ∑ T ∈ normClusters n, PowerSeries.coeff n (bulkWeight K T) :=
    (tendsto_gasLogCoeff_box_div K n).limUnder_eq
  rw [hβ, isoFld_fieldCoeff, map_sum]
  simp only [isoFldY_coeff_bulkWeight, Polynomial.aeval_monomial, isoFldM_coeff_freeEnergy,
    isoFldM_lim, lowTM_mono_zero]
  rw [Finset.sum_comm]
  push_cast
  simp only [Finset.sum_mul]
  rfl

/-- **The formal series gives the pressure.** For `K ≥ 0` and `h > 0`,
`Ψ(K, h) = 3K + h + Σ_{n ≥ 1} B̃_n(e^{-4K}) e^{-2hn}`. -/
theorem isoFld_pressure_eq (K h : ℝ) (hK : 0 ≤ K) (hh : 0 < h) :
    pressure (fun _ ↦ K) h = 3 * K + h + ∑' n : ℕ,
      Polynomial.aeval (Real.exp (-4 * K)) (isoFld_fieldCoeff (n + 1)) *
        Real.exp (-2 * h * ((n : ℝ) + 1)) := by
  rw [← fieldPressureSeries_eq_pressure K hK h hh, fieldPressureSeries]
  simp only [isoFld_mayerCoeff_eq]

end Ising3D
