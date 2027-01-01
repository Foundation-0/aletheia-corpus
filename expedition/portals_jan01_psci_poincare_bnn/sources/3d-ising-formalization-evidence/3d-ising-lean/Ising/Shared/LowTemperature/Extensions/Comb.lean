import Ising.Shared.LowTemperature.Extensions.Full

/-!
# The low-temperature obstruction, supplements: the audit statements (section B)

The target statements of section "B. Low temperature" of the combined-manuscript audit skeleton
(`Skeleton_CombinedGaps.lean`), copied verbatim with their definitions (prefix `comb_`), and
derived from the `lowTX_` results:

* `comb_lowT_locallyUniform`: `exp ℓ_L = Ξ_L` and `L^{-3} ℓ_L → F` locally uniformly on the open
  polydisc of radius `ρ` (uniform convergence on each closed polydisc of radius `r < ρ`);
* `comb_lowT_full_not_ADEu`: the full pressure and the full partition function per site on the
  slit polydisc (`lowTX_not_ADEuOnSet_of_slices`);
* `comb_lowT_response_not_ADEu`, `comb_lowT_not_DFiniteU`: formal statements;
* `comb_lowT_slice_convergent`, `comb_lowT_slice_full_not_ADE`: slices at `q₀`.
-/

open scoped PowerSeries Polynomial
open Filter Topology

namespace Ising3D

noncomputable section

/-- **B1 (Theorem `lt:thm:main`, "the limit is locally uniform").** On the polydisc
`|Q|, |V| < e^{-24}` the branch at the origin of `log Ξ_L` (the sum of the formal series
`lowT_logXi L`) exponentiates to `Ξ_L`, and `L^{-3} log Ξ_L → 𝓕_LT` locally uniformly. -/
theorem comb_lowT_locallyUniform :
    (∀ L : ℕ, ∀ x ∈ lowTA_polydisc lowTA_rho,
      Complex.exp (∑' e : Fin 2 →₀ ℕ,
        ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1) =
        MvPolynomial.aeval ![x.1, x.2] (lowT_Xi L)) ∧
    TendstoLocallyUniformlyOn (fun (L : ℕ) (x : ℂ × ℂ) ↦ (∑' e : Fin 2 →₀ ℕ,
        ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1) /
          (L : ℂ) ^ 3)
      lowTA_F atTop (lowTA_polydisc lowTA_rho) := by
  refine ⟨fun L x hx ↦ lowTX_exp_ell L x hx, ?_⟩
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx ↦ ?_
  set r : ℝ := (max ‖x.1‖ ‖x.2‖ + lowTA_rho) / 2 with hr
  have hm0 : 0 ≤ max ‖x.1‖ ‖x.2‖ := le_max_of_le_left (norm_nonneg _)
  have hmρ : max ‖x.1‖ ‖x.2‖ < lowTA_rho := max_lt hx.1 hx.2
  have hr0 : 0 < r := by
    have := lowTA_rho_pos
    rw [hr]
    linarith
  have hrρ : r < lowTA_rho := by
    rw [hr]
    linarith
  have hxr : max ‖x.1‖ ‖x.2‖ < r := by
    rw [hr]
    linarith
  refine ⟨lowTX_closedPolydisc r, mem_nhdsWithin_of_mem_nhds ?_,
    lowTX_tendstoUniformlyOn r hr0 hrρ⟩
  have hopen : IsOpen (lowTA_polydisc r) :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨(le_max_left _ _).trans_lt hxr,
    (le_max_right _ _).trans_lt hxr⟩) fun y hy ↦ ⟨hy.1.le, hy.2.le⟩

/-- The polydisc of radius `r` with both coordinates in the slit plane (where the principal
branches of `log Q`, `log V`, `Q^{-1/4}`, `V^{-1/2}` are holomorphic). -/
def comb_slitPolydisc (r : ℝ) : Set (ℂ × ℂ) :=
  {x | ‖x.1‖ < r ∧ ‖x.2‖ < r ∧ x.1 ∈ Complex.slitPlane ∧ x.2 ∈ Complex.slitPlane}

/-- `G` satisfies an algebraic differential equation in `V` alone (Euler derivative
`δ = V ∂_V`, `Q` held fixed) on the set `U`: a nonzero polynomial with coefficients in
`ℂ[Q, V]` vanishes on `G, δG, δ²G, …` at every point of `U`. -/
def comb_ADEuOnSet (G : ℂ × ℂ → ℂ) (U : Set (ℂ × ℂ)) : Prop :=
  ∃ P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧ ∀ x ∈ U,
    MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2]) (fun a ↦ (lowTA_deltaU^[a] G) x) P = 0

/-- The full low-temperature pressure `𝒫_LT = -¼ log Q - ½ log V + 𝓕_LT` (principal
branches). -/
def comb_lowT_P (x : ℂ × ℂ) : ℂ :=
  -(1 / 4) * Complex.log x.1 - (1 / 2) * Complex.log x.2 + lowTA_F x

/-- The full low-temperature partition function per site `𝒵_LT = Q^{-1/4} V^{-1/2} e^{𝓕_LT}`
(principal branches). -/
def comb_lowT_Z (x : ℂ × ℂ) : ℂ :=
  x.1 ^ (-(1 / 4) : ℂ) * x.2 ^ (-(1 / 2) : ℂ) * Complex.exp (lowTA_F x)

/-- The two slit polydiscs agree. -/
theorem comb_slitPolydisc_eq (r : ℝ) : comb_slitPolydisc r = lowTX_slit r := by
  ext x
  simp [comb_slitPolydisc, lowTX_slit, lowTA_polydisc, and_assoc]

/-- On slices through `q₀ ≠ 0`, `𝒵_LT(q₀, u) = q₀^{-1/4} e^{-½ log u} e^{F(q₀, u)}` off
`u = 0`. -/
theorem comb_lowT_Z_slice {q₀ v : ℂ} (hv : v ≠ 0) :
    comb_lowT_Z (q₀, v) = lowTX_sqrtFactor (q₀ ^ (-(1 / 4) : ℂ)) v *
      Complex.exp (lowTA_F (q₀, v)) := by
  rw [comb_lowT_Z, lowTX_sqrtFactor, Complex.cpow_def_of_ne_zero hv]
  simp only
  ring_nf

/-- `q₀^{-1/4} ≠ 0` for `q₀ ≠ 0`. -/
theorem comb_cpow_ne_zero {q₀ : ℂ} (hq : q₀ ≠ 0) : q₀ ^ (-(1 / 4) : ℂ) ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hq]
  exact Complex.exp_ne_zero _

/-- **B2 (Corollary `lt:cor:thermo`, `𝒫_LT` and `𝒵_LT`).** On every slit polydisc of radius
`r ≤ e^{-24}` neither the full pressure nor the full partition function per site satisfies an
algebraic differential equation in `V` over `ℂ(Q, V)`. -/
theorem comb_lowT_full_not_ADEu (r : ℝ) (hr : 0 < r) (hrρ : r ≤ lowTA_rho) :
    ¬ comb_ADEuOnSet comb_lowT_P (comb_slitPolydisc r) ∧
      ¬ comb_ADEuOnSet comb_lowT_Z (comb_slitPolydisc r) := by
  rw [comb_slitPolydisc_eq]
  have hnorm : ∀ t : ℝ, 0 < t → t < r → ‖(t : ℂ)‖ < lowTA_rho := fun t ht0 htr ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    linarith
  refine ⟨fun h ↦ (lowTX_full_not_ADEuOnSet r hr hrρ).1 h,
    fun h ↦ lowTX_not_ADEuOnSet_of_slices hr (fun t ht0 htr htt ↦ ?_) h⟩
  exact lowTX_sqrtSlice_not_ADE t htt (hnorm t ht0 htr) r hr hrρ
    (comb_cpow_ne_zero (Complex.ofReal_ne_zero.2 ht0.ne'))
    fun v hv ↦ comb_lowT_Z_slice (Complex.slitPlane_ne_zero hv.2)

/-- **B3 (Corollary `lt:cor:thermo`, transverse response).** The transverse response
`∂𝒫_LT/∂K_⊥ = 2 - 4 δ𝓕_LT` satisfies no algebraic differential equation in `V`. -/
theorem comb_lowT_response_not_ADEu :
    ¬ lowT_SatisfiesADEu (MvPowerSeries.C (2 : ℂ) -
      (4 : ℂ) • mixedJet (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) 1 0) := by
  rw [MvPowerSeries.smul_eq_C_mul, sub_eq_add_neg, ← neg_mul, ← map_neg]
  exact lowTX_response_not_ADEu

/-- **B4 (Corollary `lt:cor:thermo`, last sentence).** `𝓕_LT` is not D-finite in `V` over
`ℂ(Q, V)`: no nonzero linear relation `Σ_i a_i(Q, V) δ^i 𝓕_LT = 0`. -/
theorem comb_lowT_not_DFiniteU :
    ¬ ∃ a : ℕ →₀ MvPolynomial (Fin 2) ℂ, a ≠ 0 ∧
      (a.sum fun i c ↦ (c : MvPowerSeries (Fin 2) ℂ) *
        mixedJet (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) i 0) = 0 :=
  lowTX_not_DFiniteU

/-- **B5 (Corollary `lt:cor:slices`, convergence clause).** For `|Q₀|, |V| < e^{-24}` the formal
slice `𝓕_LT(Q₀, V)` converges to the analytic pressure `𝓕_LT(Q₀, V)`. -/
theorem comb_lowT_slice_convergent (q₀ u : ℂ) (hq₀ : ‖q₀‖ < lowTA_rho) (hu : ‖u‖ < lowTA_rho) :
    HasSum (fun m ↦ PowerSeries.coeff m (lowTC_slice q₀) * u ^ m) (lowTA_F (q₀, u)) :=
  lowTX_hasSum_slice q₀ u hq₀ hu

/-- `g` satisfies an algebraic ordinary differential equation in `θ = V d/dV` over `ℂ(V)` on
the slit disc of radius `r`. -/
def comb_ADEOnSlit (g : ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ P : MvPolynomial ℕ ℂ[X], P ≠ 0 ∧ ∀ u : ℂ, ‖u‖ < r → u ∈ Complex.slitPlane →
    MvPolynomial.eval₂ (Polynomial.evalRingHom u)
      (fun a ↦ ((fun (g' : ℂ → ℂ) (v : ℂ) ↦ v * deriv g' v)^[a] g) u) P = 0

/-- **B6 (Corollary `lt:cor:slices`, last sentence).** For transcendental `Q₀` in the slit disc
of radius `e^{-24}`, the slices `V ↦ 𝒫_LT(Q₀, V)` and `V ↦ 𝒵_LT(Q₀, V)` satisfy no algebraic
ordinary differential equation over `ℂ(V)` on any slit disc of radius `r ≤ e^{-24}`. -/
theorem comb_lowT_slice_full_not_ADE (q₀ : ℂ) (hq₀ : Transcendental ℚ q₀)
    (hq₀ρ : ‖q₀‖ < lowTA_rho) (hq₀s : q₀ ∈ Complex.slitPlane) (r : ℝ) (hr : 0 < r)
    (hrρ : r ≤ lowTA_rho) :
    ¬ comb_ADEOnSlit (fun u ↦ comb_lowT_P (q₀, u)) r ∧
      ¬ comb_ADEOnSlit (fun u ↦ comb_lowT_Z (q₀, u)) r :=
  ⟨fun h ↦ lowTX_pressureSlice_not_ADE q₀ hq₀ hq₀ρ r hr hrρ h,
    fun h ↦ lowTX_sqrtSlice_not_ADE q₀ hq₀ hq₀ρ r hr hrρ
      (comb_cpow_ne_zero (Complex.slitPlane_ne_zero hq₀s))
      (fun _v hv ↦ comb_lowT_Z_slice (Complex.slitPlane_ne_zero hv.2)) h⟩

end

end Ising3D
