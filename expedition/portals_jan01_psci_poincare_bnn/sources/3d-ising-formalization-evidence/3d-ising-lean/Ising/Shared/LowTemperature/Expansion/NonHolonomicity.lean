import Ising.Shared.LowTemperature.Expansion.DerivativeConventions

/-!
# Low-temperature corollaries: derivative conventions and non-D-finiteness

Clauses of the corollaries `lt:cor:thermo` and `lt:cor:slices` of
`manuscript/ising_obstructions_combined.tex` (l.1307-1360) for the reduced pressure `𝓕_LT`
(formal series `lowT_freeEnergy`, analytic sum `lowTA_F`), `𝒢_LT = e^{𝓕_LT}`, the full pressure
`𝒫_LT = -¼ log Q - ½ log V + 𝓕_LT` and the full partition function per site `𝒵_LT`
(`Q = e^{-4K_x}`, `V = e^{-4K_⊥}`, `δ = V ∂_V`; slit polydisc of radius `0 < r ≤ e^{-24}`).

* `combR_lowT_full_not_ADEuOrd`: `𝒫_LT` and `𝒵_LT` satisfy no algebraic differential equation
  in the ordinary derivative `∂_V` over `ℂ(Q, V)` on the slit polydisc. A relation specialises
  at a generic real transcendental `Q = t` to the slit disc, where
  `V^k ∂_V^k = δ(δ - 1)⋯(δ - k + 1)` holds pointwise for holomorphic functions and turns it into
  a relation for `δ`, excluded by the Euler-form results of `LowTExtraSlit*.lean`.
* `combR_lowT_partition_not_DFinite`, `combR_lowT_jet_not_DFinite`,
  `combR_lowT_response_not_DFinite`, `combR_lowT_full_not_DFinite`: `𝒢_LT`, every `δ^j 𝓕_LT`
  (`j = 0` included), the transverse response `2 - 4δ𝓕_LT` (formal series) and `𝒫_LT`, `𝒵_LT`
  (on the slit polydisc) are not D-finite in `V`, for `δ` and for `∂_V`: a nonzero linear
  relation `Σ_i a_i Y_i` is a nonzero polynomial relation.
* `combR_lowT_responseSlice_not_ADE`, `combR_lowT_slices_not_DFinite`: for transcendental `Q₀`
  (no bound on `|Q₀|`) the slice `2 - 4θ𝓕_LT(Q₀, ·)` of the response, an affine image of the
  `θ`-slice, satisfies no algebraic ordinary differential equation over `ℂ(V)` for `d/dV` and for
  `θ = V d/dV`, and the slices of `𝓕_LT`, `𝒢_LT`, every `δ^j 𝓕_LT` and the response are not
  D-finite over `ℂ(V)`.
* `combR_lowT_fullSlice_not_ADE`: for transcendental `Q₀` with `|Q₀| < e^{-24}` and any argument
  (`log Q₀` and `Q₀^{-1/4}` are constants, the latter nonzero) the slices `V ↦ 𝒫_LT(Q₀, V)` and
  `V ↦ 𝒵_LT(Q₀, V)` satisfy no algebraic ordinary differential equation over `ℂ(V)` on any slit
  disc of radius `0 < r ≤ e^{-24}`, for `θ` and for `d/dV`, and are not D-finite there.
* `combR_lowT_slice_zero` (the remark at `Q₀ = 0`, l.1358): `[Q^0 V^m] 𝓕_LT = 0` for every `m`,
  because every nonempty set of sites has `A(S) ≥ 1`; hence the slice at the algebraic point
  `Q₀ = 0` vanishes, satisfies the algebraic differential equation `Y₀ = 0`, and
  `𝓕_LT(0, V) = 0` for `|V| < e^{-24}`.

Auxiliary lemmas (derivative conventions, reduction to slices, linear relations, affine images,
the coefficients at `Q^0`): `CombRLowTFormsConv.lean`.
-/

open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

/-- `G` satisfies an algebraic differential equation in `V` for the ordinary derivative `∂_V`
(`Q` held fixed) on the set `S`, with coefficients in `ℂ[Q, V]`. -/
def combR_ADEuOrdOnSet (G : ℂ × ℂ → ℂ) (S : Set (ℂ × ℂ)) : Prop :=
  ∃ P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧ ∀ x ∈ S,
    MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2]) (fun a ↦ (lowTA_derivU^[a] G) x) P = 0

/-- **Corollary `lt:cor:thermo`, `∂_V` form** (l.1307-1313): on every slit polydisc of radius
`0 < r ≤ e^{-24}` neither the full pressure `𝒫_LT` nor the full partition function per site
`𝒵_LT` satisfies an algebraic differential equation in the ordinary derivative `∂_V` over
`ℂ(Q, V)` (the library has the Euler form `lowTX_full_main`). -/
theorem combR_lowT_full_not_ADEuOrd {r : ℝ} (hr : 0 < r) (hrρ : r ≤ lowTA_rho) :
    ¬ combR_ADEuOrdOnSet lowTX_pressure (lowTX_slit r) ∧
      ¬ combR_ADEuOrdOnSet lowTX_partitionZ (lowTX_slit r) := by
  have hnorm : ∀ t : ℝ, 0 < t → t < r → ‖(t : ℂ)‖ < lowTA_rho := fun t ht0 htr ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    linarith
  exact ⟨combR_lowTF_not_ordOnSlit hr
      (fun t ht0 htr ↦ combR_lowTF_analytic_pressureSlice (hnorm t ht0 htr) hrρ)
      fun t ht0 htr htt ↦ lowTX_pressureSlice_not_ADE t htt (hnorm t ht0 htr) r hr hrρ,
    combR_lowTF_not_ordOnSlit hr
      (fun t ht0 htr ↦ combR_lowTF_analytic_partitionZSlice (hnorm t ht0 htr) hrρ)
      fun t ht0 htr htt ↦ lowTX_sqrtSlice_not_ADE t htt (hnorm t ht0 htr) r hr hrρ
        (Complex.exp_ne_zero _) fun v _ ↦ lowTX_partitionZ_slice _ v⟩

/-- A formal series is D-finite in `V` (Euler form): a nonzero linear relation
`Σ_i a_i(Q, V) δ^i G = 0` with polynomial coefficients. -/
def combR_DFiniteU (G : MvPowerSeries (Fin 2) ℂ) : Prop :=
  ∃ a : ℕ →₀ MvPolynomial (Fin 2) ℂ, a ≠ 0 ∧
    (a.sum fun i c ↦ (c : MvPowerSeries (Fin 2) ℂ) * mixedJet G i 0) = 0

/-- A formal series is D-finite in `V` (ordinary form): `Σ_i a_i(Q, V) ∂_V^i G = 0`. -/
def combR_DFiniteUOrd (G : MvPowerSeries (Fin 2) ℂ) : Prop :=
  ∃ a : ℕ →₀ MvPolynomial (Fin 2) ℂ, a ≠ 0 ∧
    (a.sum fun i c ↦ (c : MvPowerSeries (Fin 2) ℂ) * (⇑(MvPowerSeries.pderiv 1))^[i] G) = 0

/-- A formal series that is D-finite in `V` (Euler form) satisfies an algebraic differential
equation in `V`: the linear polynomial `Σ_i a_i Y_i`. -/
theorem combR_lowTF_ADEu_of_DFiniteU {G : MvPowerSeries (Fin 2) ℂ} (h : combR_DFiniteU G) :
    lowT_SatisfiesADEu G := by
  obtain ⟨a, ha, hG⟩ := h
  refine ⟨combR_lowTF_linPoly a, combR_lowTF_linPoly_ne_zero ha, ?_⟩
  rw [MvPolynomial.aeval_def, combR_lowTF_eval₂_linPoly, ← hG]
  simp only [lowTX_algebraMap_coe]

/-- The same for the ordinary derivative `∂_V`. -/
theorem combR_lowTF_ADEuOrd_of_DFiniteUOrd {G : MvPowerSeries (Fin 2) ℂ}
    (h : combR_DFiniteUOrd G) : lowT_SatisfiesADEuOrd G := by
  obtain ⟨a, ha, hG⟩ := h
  refine ⟨combR_lowTF_linPoly a, combR_lowTF_linPoly_ne_zero ha, ?_⟩
  rw [MvPolynomial.aeval_def, combR_lowTF_eval₂_linPoly, ← hG]
  simp only [lowTX_algebraMap_coe]

/-- **`lt:cor:thermo`, last sentence, for `𝒢_LT`** (l.1317): `𝒢_LT = e^{𝓕_LT}` is not D-finite
in `V` over `ℂ(Q, V)`, for either derivative convention. -/
theorem combR_lowT_partition_not_DFinite :
    ¬ combR_DFiniteU (MvPowerSeries.map (algebraMap ℚ ℂ) lowTC_partition) ∧
      ¬ combR_DFiniteUOrd (MvPowerSeries.map (algebraMap ℚ ℂ) lowTC_partition) :=
  ⟨fun h ↦ lowTC_partition_not_ADEu (combR_lowTF_ADEu_of_DFiniteU h),
    fun h ↦ lowTC_partition_not_ADEuOrd (combR_lowTF_ADEuOrd_of_DFiniteUOrd h)⟩

/-- **`lt:cor:thermo`, last sentence, for `δ^j 𝓕_LT`** (l.1312, l.1317): every Euler derivative
`δ^j 𝓕_LT` (`j = 0` included) is not D-finite in `V`, for either convention. -/
theorem combR_lowT_jet_not_DFinite (j : ℕ) :
    ¬ combR_DFiniteU (mixedJet (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) j 0) ∧
      ¬ combR_DFiniteUOrd
        (mixedJet (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) j 0) :=
  ⟨fun h ↦ lowTC_jet_not_ADEu j (combR_lowTF_ADEu_of_DFiniteU h),
    fun h ↦ lowTC_jet_not_ADEuOrd j (combR_lowTF_ADEuOrd_of_DFiniteUOrd h)⟩

/-- **`lt:cor:thermo`, last sentence, for the transverse response** (l.1314-1317):
`2 - 4δ𝓕_LT` is not D-finite in `V`, for either convention. -/
theorem combR_lowT_response_not_DFinite :
    ¬ combR_DFiniteU (MvPowerSeries.C (2 : ℂ) -
        (4 : ℂ) • mixedJet (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) 1 0) ∧
      ¬ combR_DFiniteUOrd (MvPowerSeries.C (2 : ℂ) -
        (4 : ℂ) • mixedJet (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) 1 0) :=
  ⟨fun h ↦ comb_lowT_response_not_ADEu (combR_lowTF_ADEu_of_DFiniteU h),
    fun h ↦ comb_lowT_response_not_ADEu
      (lowT_ADEu_of_ADEuOrd _ (combR_lowTF_ADEuOrd_of_DFiniteUOrd h))⟩

/-- A function on `S ⊆ ℂ²` is D-finite in `V` (Euler form) on `S`: a nonzero linear relation
`Σ_i a_i(Q, V) δ^i h = 0` with polynomial coefficients holds at every point of `S`. -/
def combR_DFiniteuOnSet (h : ℂ × ℂ → ℂ) (S : Set (ℂ × ℂ)) : Prop :=
  ∃ a : ℕ →₀ MvPolynomial (Fin 2) ℂ, a ≠ 0 ∧ ∀ x ∈ S,
    (a.sum fun i c ↦ MvPolynomial.eval ![x.1, x.2] c * (lowTA_deltaU^[i] h) x) = 0

/-- The same with the ordinary derivative `∂_V`. -/
def combR_DFiniteuOrdOnSet (h : ℂ × ℂ → ℂ) (S : Set (ℂ × ℂ)) : Prop :=
  ∃ a : ℕ →₀ MvPolynomial (Fin 2) ℂ, a ≠ 0 ∧ ∀ x ∈ S,
    (a.sum fun i c ↦ MvPolynomial.eval ![x.1, x.2] c * (lowTA_derivU^[i] h) x) = 0

/-- A function that is D-finite in `V` (Euler form) on `S` satisfies an algebraic differential
equation in `V` on `S`. -/
theorem combR_lowTF_ADEuOnSet_of_DFinite {h : ℂ × ℂ → ℂ} {S : Set (ℂ × ℂ)}
    (hD : combR_DFiniteuOnSet h S) : lowTX_ADEuOnSet h S := by
  obtain ⟨a, ha, hS⟩ := hD
  exact ⟨combR_lowTF_linPoly a, combR_lowTF_linPoly_ne_zero ha, fun x hx ↦ by
    rw [combR_lowTF_eval₂_linPoly]
    exact hS x hx⟩

/-- The same for the ordinary derivative `∂_V`. -/
theorem combR_lowTF_ADEuOrdOnSet_of_DFinite {h : ℂ × ℂ → ℂ} {S : Set (ℂ × ℂ)}
    (hD : combR_DFiniteuOrdOnSet h S) : combR_ADEuOrdOnSet h S := by
  obtain ⟨a, ha, hS⟩ := hD
  exact ⟨combR_lowTF_linPoly a, combR_lowTF_linPoly_ne_zero ha, fun x hx ↦ by
    rw [combR_lowTF_eval₂_linPoly]
    exact hS x hx⟩

/-- **`lt:cor:thermo`, last sentence, for `𝒫_LT` and `𝒵_LT`** (l.1317): on every slit polydisc
of radius `0 < r ≤ e^{-24}` neither the full pressure nor the full partition function per site
is D-finite in `V`, for either convention. -/
theorem combR_lowT_full_not_DFinite {r : ℝ} (hr : 0 < r) (hrρ : r ≤ lowTA_rho) :
    ¬ combR_DFiniteuOnSet lowTX_pressure (lowTX_slit r) ∧
      ¬ combR_DFiniteuOrdOnSet lowTX_pressure (lowTX_slit r) ∧
      ¬ combR_DFiniteuOnSet lowTX_partitionZ (lowTX_slit r) ∧
      ¬ combR_DFiniteuOrdOnSet lowTX_partitionZ (lowTX_slit r) := by
  have h1 := lowTX_full_not_ADEuOnSet r hr hrρ
  have h2 := combR_lowT_full_not_ADEuOrd hr hrρ
  exact ⟨fun h ↦ h1.1 (combR_lowTF_ADEuOnSet_of_DFinite h),
    fun h ↦ h2.1 (combR_lowTF_ADEuOrdOnSet_of_DFinite h),
    fun h ↦ h1.2 (combR_lowTF_ADEuOnSet_of_DFinite h),
    fun h ↦ h2.2 (combR_lowTF_ADEuOrdOnSet_of_DFinite h)⟩

/-- The `V`-slice at `Q₀` of the transverse response `2 - 4δ𝓕_LT`: `2 - 4θ 𝓕_LT(Q₀, ·)`. -/
def combR_responseSlice (q₀ : ℂ) : ℂ⟦X⟧ := 2 - 4 * spread_iterTheta 1 (lowTC_slice q₀)

/-- **Corollary `lt:cor:slices`, response slice** (l.1326 with l.1314): for transcendental `Q₀`
the slice of the transverse response satisfies no algebraic ordinary differential equation over
`ℂ(V)`, for `d/dV` and for `θ = V d/dV`. No bound on `|Q₀|` is needed (formal statement). -/
theorem combR_lowT_responseSlice_not_ADE (q₀ : ℂ) (hq₀ : Transcendental ℚ q₀) :
    ¬ SatisfiesADE (combR_responseSlice q₀) ∧
      ¬ lowTC_SatisfiesADEEuler (combR_responseSlice q₀) := by
  have hR : combR_responseSlice q₀ = PowerSeries.C (2 : ℂ) +
      PowerSeries.C (-4 : ℂ) * spread_iterTheta 1 (lowTC_slice q₀) := by
    rw [combR_responseSlice, map_neg, neg_mul, ← sub_eq_add_neg, map_ofNat, map_ofNat]
  rw [hR]
  refine ⟨fun ⟨P, hP0, hP⟩ ↦ ?_, fun ⟨P, hP0, hP⟩ ↦ ?_⟩
  · obtain ⟨Q, hQ0, hQ⟩ := combR_lowTF_ADE_of_affine (fun H ↦ PowerSeries.derivative H)
      combR_lowTF_derivative_affine _ 2 (-4) (by norm_num) P hP0 hP
    exact lowTC_slice_iterTheta_not_ADE q₀ hq₀ 1 ⟨Q, hQ0, hQ⟩
  · obtain ⟨Q, hQ0, hQ⟩ := combR_lowTF_ADE_of_affine
      (fun H ↦ PowerSeries.X * PowerSeries.derivative H)
      combR_lowTF_theta_affine _ 2 (-4) (by norm_num) P hP0 hP
    exact lowTC_slice_iterTheta_not_ADEEuler q₀ hq₀ 1 ⟨Q, hQ0, hQ⟩

/-- **Corollary `lt:cor:slices`, non-D-finiteness of the formal slices** (l.1326 with l.1317):
for transcendental `Q₀` the slices of `𝓕_LT`, `𝒢_LT`, every `δ^j 𝓕_LT` and the response are not
D-finite over `ℂ(V)`. No bound on `|Q₀|` is needed. -/
theorem combR_lowT_slices_not_DFinite (q₀ : ℂ) (hq₀ : Transcendental ℚ q₀) :
    ¬ IsDFinite (lowTC_slice q₀) ∧ ¬ IsDFinite (lowTC_evalSlice lowTC_partition q₀) ∧
      (∀ j : ℕ, ¬ IsDFinite (spread_iterTheta j (lowTC_slice q₀))) ∧
      ¬ IsDFinite (combR_responseSlice q₀) :=
  ⟨fun h ↦ lowTC_slice_not_ADE q₀ hq₀ (onsager_ade_satisfiesADE_of_isDFinite h),
    fun h ↦ lowTC_partitionSlice_not_ADE q₀ hq₀ (onsager_ade_satisfiesADE_of_isDFinite h),
    fun j h ↦ lowTC_slice_iterTheta_not_ADE q₀ hq₀ j (onsager_ade_satisfiesADE_of_isDFinite h),
    fun h ↦ (combR_lowT_responseSlice_not_ADE q₀ hq₀).1
      (onsager_ade_satisfiesADE_of_isDFinite h)⟩

/-- `g` satisfies an algebraic ordinary differential equation over `ℂ(V)` for `d/dV` on the slit
disc of radius `r`. -/
def combR_ADEOrdOnSlit (g : ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ P : MvPolynomial ℕ ℂ[X], P ≠ 0 ∧ ∀ u : ℂ, ‖u‖ < r → u ∈ Complex.slitPlane →
    MvPolynomial.eval₂ (Polynomial.evalRingHom u) (fun a ↦ (deriv^[a] g) u) P = 0

/-- `g` is D-finite over `ℂ(V)` on the slit disc of radius `r`. -/
def combR_DFiniteOnSlit (g : ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ a : ℕ →₀ ℂ[X], a ≠ 0 ∧ ∀ u : ℂ, ‖u‖ < r → u ∈ Complex.slitPlane →
    (a.sum fun i c ↦ c.eval u * (deriv^[i] g) u) = 0

/-- A function that is D-finite on the slit disc satisfies an algebraic ordinary differential
equation there. -/
theorem combR_lowTF_ADEOrdOnSlit_of_DFinite {g : ℂ → ℂ} {r : ℝ} (h : combR_DFiniteOnSlit g r) :
    combR_ADEOrdOnSlit g r := by
  obtain ⟨a, ha, hS⟩ := h
  exact ⟨combR_lowTF_linPoly a, combR_lowTF_linPoly_ne_zero ha, fun u hu hus ↦ by
    rw [combR_lowTF_eval₂_linPoly]
    exact hS u hu hus⟩

/-- **Corollary `lt:cor:slices`, the `𝒫`- and `𝒵`-slices** (l.1326-1327): for transcendental
`Q₀` with `|Q₀| < e^{-24}` (no slit-plane condition on `Q₀`: the factors `log Q₀`, `Q₀^{-1/4}`
are constants) the slices `V ↦ 𝒫_LT(Q₀, V)` and `V ↦ 𝒵_LT(Q₀, V)` satisfy no algebraic ordinary
differential equation over `ℂ(V)` on any slit disc of radius `0 < r ≤ e^{-24}`, for `θ` and for
`d/dV`, and are not D-finite there. -/
theorem combR_lowT_fullSlice_not_ADE (q₀ : ℂ) (hq₀ : Transcendental ℚ q₀)
    (hq₀ρ : ‖q₀‖ < lowTA_rho) {r : ℝ} (hr : 0 < r) (hrρ : r ≤ lowTA_rho) :
    ¬ comb_ADEOnSlit (fun u ↦ comb_lowT_P (q₀, u)) r ∧
      ¬ comb_ADEOnSlit (fun u ↦ comb_lowT_Z (q₀, u)) r ∧
      ¬ combR_ADEOrdOnSlit (fun u ↦ comb_lowT_P (q₀, u)) r ∧
      ¬ combR_ADEOrdOnSlit (fun u ↦ comb_lowT_Z (q₀, u)) r ∧
      ¬ combR_DFiniteOnSlit (fun u ↦ comb_lowT_P (q₀, u)) r ∧
      ¬ combR_DFiniteOnSlit (fun u ↦ comb_lowT_Z (q₀, u)) r := by
  have hq0 : q₀ ≠ 0 := fun h ↦ hq₀ (h ▸ isAlgebraic_zero)
  have hP : ¬ comb_ADEOnSlit (fun u ↦ comb_lowT_P (q₀, u)) r :=
    fun h ↦ lowTX_pressureSlice_not_ADE q₀ hq₀ hq₀ρ r hr hrρ h
  have hZ : ¬ comb_ADEOnSlit (fun u ↦ comb_lowT_Z (q₀, u)) r :=
    fun h ↦ lowTX_sqrtSlice_not_ADE q₀ hq₀ hq₀ρ r hr hrρ (comb_cpow_ne_zero hq0)
      (fun _v hv ↦ comb_lowT_Z_slice (Complex.slitPlane_ne_zero hv.2)) h
  have hPo : ¬ combR_ADEOrdOnSlit (fun u ↦ comb_lowT_P (q₀, u)) r := fun h ↦
    hP (combR_lowTF_eulerOnSlit_of_ord (combR_lowTF_analytic_pressureSlice hq₀ρ hrρ) h)
  have hZo : ¬ combR_ADEOrdOnSlit (fun u ↦ comb_lowT_Z (q₀, u)) r := fun h ↦
    hZ (combR_lowTF_eulerOnSlit_of_ord (combR_lowTF_analytic_ZSlice hq₀ρ hrρ) h)
  exact ⟨hP, hZ, hPo, hZo, fun h ↦ hPo (combR_lowTF_ADEOrdOnSlit_of_DFinite h),
    fun h ↦ hZo (combR_lowTF_ADEOrdOnSlit_of_DFinite h)⟩

/-- **The remark at `Q₀ = 0`** (l.1358): the reduced low-temperature pressure vanishes
identically on `Q = 0` (every polymer has `A(γ) ≥ 1`; equivalently `Ξ_L(0, V) = 1`), so the
slice at the algebraic point `Q₀ = 0` satisfies the algebraic differential equation `Y₀ = 0`. -/
theorem combR_lowT_slice_zero :
    (∀ m : ℕ, MvPowerSeries.coeff (lowT_mono 0 m) lowT_freeEnergy = 0) ∧ lowTC_slice 0 = 0 ∧
      SatisfiesADE (lowTC_slice 0) ∧ ∀ u : ℂ, ‖u‖ < lowTA_rho → lowTA_F (0, u) = 0 := by
  have hslice : lowTC_slice 0 = 0 := by
    ext m
    rw [lowTC_slice_coeff, map_zero]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rcases a with _ | a
    · rw [combR_lowTF_coeff_zero_left, Rat.cast_zero, zero_mul]
    · rw [zero_pow (Nat.succ_ne_zero a), mul_zero]
  refine ⟨combR_lowTF_coeff_zero_left, hslice, ?_, fun u _ ↦ ?_⟩
  · rw [hslice]
    refine ⟨MvPolynomial.X 0, MvPolynomial.X_ne_zero 0, ?_⟩
    rw [MvPolynomial.aeval_X]
    simp [iterDeriv]
  · have h0 : ∀ e : Fin 2 →₀ ℕ, ((MvPowerSeries.coeff e lowT_freeEnergy : ℚ) : ℂ) *
        (0 : ℂ) ^ e 0 * u ^ e 1 = 0 := by
      intro e
      by_cases he : e 0 = 0
      · have hmono : lowT_mono 0 (e 1) = e := by
          rw [← he]
          exact lowTC_mono_eta e
        rw [← hmono, combR_lowTF_coeff_zero_left, Rat.cast_zero, zero_mul, zero_mul]
      · rw [zero_pow he, mul_zero, zero_mul]
    rw [lowTA_F]
    simp only [h0, tsum_zero]

end

end Ising3D
