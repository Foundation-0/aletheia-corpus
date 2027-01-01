import Ising.Shared.Criticality.PlusStates.Definitions
import Ising.Shared.Criticality.PlusStates.Chord
import Ising.Shared.Lattice.Graphs.FieldMonotone

/-!
# The spontaneous magnetization is the limit of the plus-boundary magnetizations

For the isotropic nearest-neighbour Ising model on `ℤ³` at inverse temperature `β ≥ 0`, let
`p(h) = pressure (fun _ ↦ β) h` and `m∞ = ⨅ M, adcsPlusMag β M`, the infimum over `M` of the
plus-boundary magnetizations at the origin of the cubes `cube M`. The chord bounds of
`PlusMagChord`,

`h · m∞ ≤ p(h) - p(0) ≤ h · ⟨σ_0⟩⁺_{cube M, h}`   (`h > 0`, every `M`),

and the continuity of `h ↦ ⟨σ_0⟩⁺_{cube M, h}` at `h = 0` show that the slopes
`(p(h) - p(0)) / h` tend to `m∞` as `h ↓ 0`. Hence, for every `β ≥ 0`:

* `hasDerivWithinAt_pressure_field`: `p` has a right derivative at `0`, equal to
  `spontaneousMagnetization β` (the `derivWithin` in its definition is a genuine derivative);
* `spontaneousMagnetization_eq_iInf` (P4): `spontaneousMagnetization β = ⨅ M, adcsPlusMag β M`;
* `spontaneousMagnetization_le_adcsPlusMag` (P3): `spontaneousMagnetization β ≤ adcsPlusMag β M`;
* `adcsPlusMag_antitone`, `tendsto_adcsPlusMag` (P4): `M ↦ adcsPlusMag β M` is antitone and
  converges to `spontaneousMagnetization β`;
* `tendsto_adcsPlusMag_activity` (P4 in the variable `u = e^{-4β}`, `0 < u ≤ 1`).

For every real `β`, `spontaneousMagnetization_mem_Icc` (P5):
`0 ≤ spontaneousMagnetization β ≤ 1`.

No convexity of the limiting pressure, no integral representation and no infinite-volume state
in a field is used.
-/

open Finset Filter Topology

namespace Ising3D

/-! ### The right derivative of the pressure in the field -/

/-- **Right derivative of the pressure, infimum form.** For `β ≥ 0` the pressure
`h ↦ pressure (fun _ ↦ β) h` has, at `h = 0` and within `[0, ∞)`, the derivative
`⨅ M, adcsPlusMag β M`. The slopes `(p(h) - p(0)) / h`, `h > 0`, are at least the infimum by
the lower chord bound; and for each `M` they are at most `⟨σ_0⟩⁺_{cube M, h}`, which tends to
`adcsPlusMag β M` as `h ↓ 0`. -/
theorem plusMag_hasDerivWithinAt_pressure {β : ℝ} (hβ : 0 ≤ β) :
    HasDerivWithinAt (fun h ↦ pressure (fun _ ↦ β) h) (⨅ M, adcsPlusMag β M) (Set.Ici 0) 0 := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope,
    Set.sdiff_singleton_eq_self (lt_irrefl (0 : ℝ))]
  set m := ⨅ M, adcsPlusMag β M with hm
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : (0 : ℝ) < h := hh
    rw [slope_def_field, sub_zero, lt_div_iff₀ hh']
    nlinarith [plusMag_mul_iInf_le_pressure_sub hβ hh']
  · intro a ha
    obtain ⟨M, hM⟩ := exists_lt_of_ciInf_lt ha
    have hc := (plusMag_continuous_siteField_mag (cube M) (siteField_latticeCoupling β)
      (adcsPlusField β (cube M)) 0).tendsto 0
    have h0 : siteField_mag (cube M) (siteField_latticeCoupling β)
        (adcsPlusField β (cube M) + fun _ ↦ (0 : ℝ)) 0 < a := by
      have := plusMagM_zero_cube β M
      rw [plusMagM] at this
      rw [this]
      exact hM
    have hev := hc.eventually (gt_mem_nhds h0)
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with h h1 h2
    have hh' : (0 : ℝ) < h := h2
    rw [slope_def_field, sub_zero, div_lt_iff₀ hh']
    have := pressure_sub_le_mul_plusMagM hβ hh' M
    rw [plusMagM] at this
    nlinarith

/-- **(P4) Identification.** For `β ≥ 0` the spontaneous magnetization is the infimum over `M`
of the plus-boundary magnetizations at the origin of the cubes `cube M`:
`spontaneousMagnetization β = ⨅ M, adcsPlusMag β M`. -/
theorem spontaneousMagnetization_eq_iInf {β : ℝ} (hβ : 0 ≤ β) :
    spontaneousMagnetization β = ⨅ M, adcsPlusMag β M :=
  (plusMag_hasDerivWithinAt_pressure hβ).derivWithin (uniqueDiffWithinAt_Ici 0)

/-- **Right derivative of the pressure in the field.** For `β ≥ 0` the pressure
`h ↦ pressure (fun _ ↦ β) h` is differentiable at `h = 0` within `[0, ∞)`, with derivative
`spontaneousMagnetization β`: the `derivWithin` in the definition of the spontaneous
magnetization is a genuine right derivative. -/
theorem hasDerivWithinAt_pressure_field {β : ℝ} (hβ : 0 ≤ β) :
    HasDerivWithinAt (fun h ↦ pressure (fun _ ↦ β) h) (spontaneousMagnetization β)
      (Set.Ici 0) 0 := by
  rw [spontaneousMagnetization_eq_iInf hβ]
  exact plusMag_hasDerivWithinAt_pressure hβ

/-! ### Domination, monotonicity and convergence -/

/-- **(P3) Domination.** For `β ≥ 0` and every `M`, the spontaneous magnetization is at most
the plus-boundary magnetization at the origin of `cube M`:
`spontaneousMagnetization β ≤ adcsPlusMag β M`. -/
theorem spontaneousMagnetization_le_adcsPlusMag {β : ℝ} (hβ : 0 ≤ β) (M : ℕ) :
    spontaneousMagnetization β ≤ adcsPlusMag β M := by
  rw [spontaneousMagnetization_eq_iInf hβ]
  exact ciInf_le (adcsPlusMag_bddBelow hβ) M

/-- For `β ≥ 0` the plus-boundary magnetization at the origin of `cube M` is a nonincreasing
function of `M` (plus states decrease with the region). -/
theorem adcsPlusMag_antitone {β : ℝ} (hβ : 0 ≤ β) : Antitone (adcsPlusMag β) := by
  refine antitone_nat_of_succ_le fun M ↦ ?_
  rw [adcsPlusMag_eq_siteField, adcsPlusMag_eq_siteField]
  exact adcs_siteField_mag_anti hβ (cube_subset_cube (Nat.le_succ M))
    (lebowitzProd_zero_mem_cube M)

/-- **(P4) Convergence.** For `β ≥ 0` the plus-boundary magnetizations at the origin of the
cubes `cube M` converge, as `M → ∞`, to the spontaneous magnetization. -/
theorem tendsto_adcsPlusMag {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (adcsPlusMag β) atTop (𝓝 (spontaneousMagnetization β)) := by
  rw [spontaneousMagnetization_eq_iInf hβ]
  exact tendsto_atTop_ciInf (adcsPlusMag_antitone hβ) (adcsPlusMag_bddBelow hβ)

/-- **(P4) in the low-temperature variable.** For `0 < u ≤ 1` the plus-boundary magnetizations
at `β = -log u / 4` (i.e. `u = e^{-4β}`) converge, as `M → ∞`, to
`magnetizationOfActivity u`. -/
theorem tendsto_adcsPlusMag_activity {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    Tendsto (fun M ↦ adcsPlusMag (-Real.log u / 4) M) atTop (𝓝 (magnetizationOfActivity u)) :=
  tendsto_adcsPlusMag (by have := Real.log_nonpos hu0.le hu1; linarith)

/-! ### The spontaneous magnetization lies in `[0, 1]`, for every real `β` -/

/-- **(P5).** For every real `β`, `0 ≤ spontaneousMagnetization β ≤ 1`. If the pressure is
differentiable at `h = 0` within `[0, ∞)`, the derivative is the limit of the slopes
`(p(h) - p(0)) / h`, `h > 0`, which lie in `[0, 1]` because `p(0) ≤ p(h) ≤ p(0) + h`
(`FieldMonotone`); otherwise `derivWithin` takes the value `0`. -/
theorem spontaneousMagnetization_mem_Icc (β : ℝ) :
    spontaneousMagnetization β ∈ Set.Icc (0 : ℝ) 1 := by
  unfold spontaneousMagnetization
  by_cases hd : DifferentiableWithinAt ℝ (fun h ↦ pressure (fun _ ↦ β) h) (Set.Ici 0) 0
  · have hD := hd.hasDerivWithinAt.Ioi_of_Ici
    rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (lt_irrefl (0 : ℝ))]
      at hD
    have hmem : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        slope (fun h ↦ pressure (fun _ ↦ β) h) 0 h ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : (0 : ℝ) < h := hh
      rw [slope_def_field, sub_zero]
      have h1 := isoPressure_le_pressure_field β h hh'.le
      have h2 := pressure_field_sub_le β h hh'.le
      unfold isoPressure at h1 h2
      exact ⟨div_nonneg (by linarith) hh'.le, (div_le_one hh').2 (by linarith)⟩
    exact isClosed_Icc.mem_of_tendsto hD hmem
  · rw [derivWithin_zero_of_not_differentiableWithinAt hd]
    exact ⟨le_rfl, zero_le_one⟩

/-- The spontaneous magnetization is nonnegative, for every real `β`. -/
theorem spontaneousMagnetization_nonneg (β : ℝ) : 0 ≤ spontaneousMagnetization β :=
  (spontaneousMagnetization_mem_Icc β).1

/-- The spontaneous magnetization is at most `1`, for every real `β`. -/
theorem spontaneousMagnetization_le_one (β : ℝ) : spontaneousMagnetization β ≤ 1 :=
  (spontaneousMagnetization_mem_Icc β).2

end Ising3D
