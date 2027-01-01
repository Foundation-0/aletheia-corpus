import Ising.Shared.LowTemperature.Expansion.CorSlice

/-!
# The low-temperature obstruction: formal corollaries (`LT-THERMODYNAMIC-COROLLARIES`,
`LT-FINITE-MINOR`, `LT-TRANSCENDENTAL-SLICES`)

Let `f = lowT_freeEnergy` be the formal reduced pressure, `F` its image in `ℂ⟦q, u⟧`, and
`δ = u ∂/∂u`.

* `lowTC_partition_not_ADEu`, `lowTC_partition_not_ADEuOrd`: the formal normalized partition
  function per site `G = exp f` satisfies no algebraic differential equation in `u` over
  `ℂ(q, u)`, for the Euler and for the ordinary derivative. The top coefficients of `exp f - 1`
  come from `f` alone (strict superadditivity of `d`), so the differential lemma applies to
  `exp f - 1` (`LowTCorExp.lean`).
* `lowTC_jet_not_ADEu`, `lowTC_jet_not_ADEuOrd`: the same for every `δ^j f`; a relation among the
  jets of `δ^j f` is a relation among the jets of `f`, shifted by `j`.
* `lowTC_slice_not_ADE`, `lowTC_slice_not_ADEEuler` (`LT-TRANSCENDENTAL-SLICES`): for every
  `q₀ ∈ ℂ` transcendental over `ℚ`, the slice `f(q₀, u) = Σ_m a_m(q₀) uᵐ` satisfies no algebraic
  differential equation over `ℂ(u)`, for the ordinary and for the Euler derivative
  (`LowTCorSlice.lean`, spreading out `q₀`).
* The same for the slices `θ^j f(q₀, u)` and for the coefficientwise evaluation of `exp f`.

All of these rest on the coefficient law `lowT_coeff_law` and the differential lemma
`lowT_not_ADEu_of_degree`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-! ## Two variables -/

/-- **Normalized partition function, Euler convention.** `G = exp f` satisfies no algebraic
differential equation in `u` over `ℂ(q, u)`. -/
theorem lowTC_partition_not_ADEu :
    ¬ lowT_SatisfiesADEu (MvPowerSeries.map (algebraMap ℚ ℂ) lowTC_partition) :=
  fun h ↦ lowTC_partition_sub_one_not_ADEu (lowTC_ADEu_sub_one _ h)

/-- **Normalized partition function, ordinary convention.** `G = exp f` satisfies no algebraic
differential equation in `∂/∂u` over `ℂ(q, u)`. -/
theorem lowTC_partition_not_ADEuOrd :
    ¬ lowT_SatisfiesADEuOrd (MvPowerSeries.map (algebraMap ℚ ℂ) lowTC_partition) :=
  fun h ↦ lowTC_partition_not_ADEu (lowT_ADEu_of_ADEuOrd _ h)

/-- **Euler derivatives, Euler convention.** For every `j` (in particular every `j ≥ 1`),
`δ^j f` satisfies no algebraic differential equation in `u` over `ℂ(q, u)`. -/
theorem lowTC_jet_not_ADEu (j : ℕ) :
    ¬ lowT_SatisfiesADEu (mixedJet (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) j 0) :=
  fun h ↦ lowTC_freeEnergy_not_ADEu (lowTC_ADEu_of_jet _ j h)

/-- **Euler derivatives, ordinary convention.** For every `j`, `δ^j f` satisfies no algebraic
differential equation in `∂/∂u` over `ℂ(q, u)`. -/
theorem lowTC_jet_not_ADEuOrd (j : ℕ) :
    ¬ lowT_SatisfiesADEuOrd
      (mixedJet (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) j 0) :=
  fun h ↦ lowTC_jet_not_ADEu j (lowT_ADEu_of_ADEuOrd _ h)

/-! ## Transcendental slices -/

/-- `[q^a uᵐ] f = 0` for `a > d(m)`. -/
theorem lowTC_freeEnergy_van (m a : ℕ) (h : lowT_d m < a) :
    MvPowerSeries.coeff (lowT_mono a m) lowT_freeEnergy = 0 := by
  by_contra hne
  have := (lowT_coeff_law.1 a m hne).2
  omega

/-- The slice is the evaluation of the polynomials `a_m`:
`[uᵐ] f(q₀, u) = Σ_{a ≤ d(m)} [q^a uᵐ] f · q₀^a`. -/
theorem lowTC_slice_coeff (q₀ : ℂ) (m : ℕ) :
    PowerSeries.coeff m (lowTC_slice q₀) = ∑ a ∈ Finset.range (lowT_d m + 1),
      ((MvPowerSeries.coeff (lowT_mono a m) lowT_freeEnergy : ℚ) : ℂ) * q₀ ^ a :=
  lowTC_evalSlice_coeff _ lowT_d lowTC_freeEnergy_van q₀ m

/-- **Transcendental slices, ordinary convention** (`LT-TRANSCENDENTAL-SLICES`). For every
`q₀ ∈ ℂ` transcendental over `ℚ`, `f(q₀, u) = Σ_m a_m(q₀) uᵐ` satisfies no algebraic
differential equation over `ℂ(u)`. -/
theorem lowTC_slice_not_ADE (q₀ : ℂ) (hq₀ : Transcendental ℚ q₀) :
    ¬ SatisfiesADE (lowTC_slice q₀) :=
  lowTC_evalSlice_not_ADE _ lowT_d lowTC_freeEnergy_van lowTC_freeEnergy_not_ADEu q₀ hq₀

/-- **Transcendental slices, Euler convention.** For every `q₀ ∈ ℂ` transcendental over `ℚ`,
`f(q₀, u)` satisfies no algebraic differential equation in `θ = u d/du` over `ℂ(u)`. -/
theorem lowTC_slice_not_ADEEuler (q₀ : ℂ) (hq₀ : Transcendental ℚ q₀) :
    ¬ lowTC_SatisfiesADEEuler (lowTC_slice q₀) :=
  lowTC_evalSlice_not_ADEEuler _ lowT_d lowTC_freeEnergy_van lowTC_freeEnergy_not_ADEu q₀ hq₀

/-- **Euler derivatives of the slices.** For transcendental `q₀` and every `j`,
`θ^j f(q₀, u)`, `θ = u d/du`, satisfies no algebraic differential equation over `ℂ(u)` in
`θ`. -/
theorem lowTC_slice_iterTheta_not_ADEEuler (q₀ : ℂ) (hq₀ : Transcendental ℚ q₀) (j : ℕ) :
    ¬ lowTC_SatisfiesADEEuler (spread_iterTheta j (lowTC_slice q₀)) :=
  fun h ↦ lowTC_slice_not_ADEEuler q₀ hq₀ (lowTC_ADEEuler_of_iterTheta _ j h)

/-- The same in `d/du`: `θ^j f(q₀, u)` satisfies no algebraic differential equation over
`ℂ(u)`. -/
theorem lowTC_slice_iterTheta_not_ADE (q₀ : ℂ) (hq₀ : Transcendental ℚ q₀) (j : ℕ) :
    ¬ SatisfiesADE (spread_iterTheta j (lowTC_slice q₀)) :=
  fun h ↦ lowTC_slice_iterTheta_not_ADEEuler q₀ hq₀ j (lowTC_ADEEuler_of_ADE _ h)

/-- `[q^a uᵐ] exp f = 0` for `a > d(m)`. -/
theorem lowTC_partition_van_deg (m a : ℕ) (h : lowT_d m < a) :
    MvPowerSeries.coeff (lowT_mono a m) lowTC_partition = 0 := by
  by_contra hne
  have hne0 : lowT_mono a m ≠ 0 := by
    intro h0
    have := congrArg (fun e : Fin 2 →₀ ℕ ↦ e 0) h0
    simp only [lowTC_mono_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    omega
  have := (lowTC_partition_van _ hne0 hne).2
  rw [lowTC_mono_zero, lowTC_mono_one] at this
  omega

/-- **Slices of the normalized partition function.** For transcendental `q₀`, the coefficientwise
evaluation of `exp f` at `q = q₀` satisfies no algebraic differential equation over `ℂ(u)`. -/
theorem lowTC_partitionSlice_not_ADE (q₀ : ℂ) (hq₀ : Transcendental ℚ q₀) :
    ¬ SatisfiesADE (lowTC_evalSlice lowTC_partition q₀) :=
  lowTC_evalSlice_not_ADE _ lowT_d lowTC_partition_van_deg lowTC_partition_not_ADEu q₀ hq₀

/-- The same in `θ = u d/du`. -/
theorem lowTC_partitionSlice_not_ADEEuler (q₀ : ℂ) (hq₀ : Transcendental ℚ q₀) :
    ¬ lowTC_SatisfiesADEEuler (lowTC_evalSlice lowTC_partition q₀) :=
  lowTC_evalSlice_not_ADEEuler _ lowT_d lowTC_partition_van_deg lowTC_partition_not_ADEu q₀ hq₀

end Ising3D
