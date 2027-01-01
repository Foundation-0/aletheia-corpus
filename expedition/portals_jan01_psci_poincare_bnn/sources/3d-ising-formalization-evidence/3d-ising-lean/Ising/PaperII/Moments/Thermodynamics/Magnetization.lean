import Ising.PaperII.Moments.Thermodynamics.Definitions
import Ising.Shared.Pressure.ZeroField.Endpoint
import Ising.Shared.Criticality.PlusStates.Main
import Ising.Shared.HighField.Scalar.Main
import Ising.Shared.Lattice.Graphs.FieldMonotone
import Ising.Shared.Consequences.Correlations.Misc

/-!
# Stage ExAG: the pressure in a field is convex and one-Lipschitz; the magnetization

Tex 652-655 of `cubic_ising_onsager.tex` (inventory entry J46, the part that does not involve the
thermodynamic measure): "The pressure is convex and one-Lipschitz in `h` since the magnetization
per site is bounded by one in every finite volume. Thus `m(K, h) ≤ 1` and
`lim_{h ↓ 0} m(K, h) = m_+(K)`, the right derivative of the pressure at zero field (the
spontaneous magnetization of the ferromagnetic plus state)."

Here `ψ₃(K, h) = pressure (fun _ ↦ K) h`, `ψ₃(K) = isoPressure K`,
`m(K, h) = exAG_mag K h = ∂_h ψ₃(K, h)` and `m_+(K) = spontaneousMagnetization K`.

* `exAG_pressure_convex`, `exAG_pressure_lipschitz`: convexity and the Lipschitz constant `1`,
  for every real `K`;
* `exAG_mag_hasDerivAt`, `exAG_mag_bounds`: for `K ≥ 0`, `h > 0` the magnetization is a genuine
  derivative and `0 ≤ m(K, h) ≤ 1`;
* `exAG_mag_tendsto`: `m(K, h) → m_+(K)` as `h ↓ 0`;
* `exAG_pressure_tendsto_zero`: `ψ₃(K, h) → ψ₃(K)` as `h ↓ 0`;
* `exAG_mag_props`: the statements of J46 that do not involve `ν_K`, in one theorem.
-/

open Filter Topology

set_option autoImplicit false

namespace Ising3D

/-- The pressure `h ↦ ψ₃(K, h)` is convex on the real line (every real `K`). -/
theorem exAG_pressure_convex (K : ℝ) :
    ConvexOn ℝ Set.univ (fun h : ℝ ↦ pressure (fun _ ↦ K) h) := by
  exact zeroField_pressure_convexOn (fun _ ↦ K)

/-- `ψ₃(K) ≤ ψ₃(K, h)` for every real field `h`. -/
theorem exAG_isoPressure_le (K h : ℝ) : isoPressure K ≤ pressure (fun _ ↦ K) h := by
  rcases le_or_gt 0 h with hh | hh
  · exact isoPressure_le_pressure_field K h hh
  · have hneg := isoPressure_le_pressure_field K (-h) (by linarith)
    rwa [pressure_neg_field] at hneg

/-- `ψ₃(K, h) ≤ ψ₃(K) + |h|` for every real field `h`. -/
theorem exAG_pressure_le_abs (K h : ℝ) : pressure (fun _ ↦ K) h ≤ isoPressure K + |h| := by
  rcases le_or_gt 0 h with hh | hh
  · have hpos := pressure_field_sub_le K h hh
    rw [abs_of_nonneg hh]
    linarith
  · have hneg := pressure_field_sub_le K (-h) (by linarith)
    rw [pressure_neg_field] at hneg
    rw [abs_of_neg hh]
    linarith

/-- Upper slope bound for the pressure in the field: for `a < b`,
`ψ₃(K, b) - ψ₃(K, a) ≤ b - a`. If the slope `s` of the chord over `[a, b]` exceeded `1`, then
by convexity `ψ₃(K, c) ≥ ψ₃(K, b) + s (c - b)` for all `c > b`, which contradicts the linear
bound `ψ₃(K, c) ≤ ψ₃(K) + c` for `c` large. -/
theorem exAG_mg_slope_le (K a b : ℝ) (hab : a < b) :
    pressure (fun _ ↦ K) b - pressure (fun _ ↦ K) a ≤ b - a := by
  by_contra hcon
  push Not at hcon
  have hba : 0 < b - a := sub_pos.2 hab
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (pressure (fun _ ↦ K) b - pressure (fun _ ↦ K) a) / (b - a) :=
    ⟨_, rfl⟩
  have hs1 : 1 < s := by
    rw [hs, lt_div_iff₀ hba]
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = s - 1 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = isoPressure K - pressure (fun _ ↦ K) b + b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = |b| + 1 + |X| / δ := ⟨_, rfl⟩
  have hXδ : 0 ≤ |X| / δ := div_nonneg (abs_nonneg _) hδ0.le
  have hbb : b ≤ |b| := le_abs_self b
  have hb0 : 0 ≤ |b| := abs_nonneg b
  have hbc : b < c := by linarith
  have hc0 : 0 < c := by linarith
  have hcb : 0 < c - b := sub_pos.2 hbc
  have hslope : (pressure (fun _ ↦ K) b - pressure (fun _ ↦ K) a) / (b - a) ≤
      (pressure (fun _ ↦ K) c - pressure (fun _ ↦ K) b) / (c - b) :=
    (exAG_pressure_convex K).slope_mono_adjacent (Set.mem_univ a) (Set.mem_univ c) hab hbc
  rw [← hs, le_div_iff₀ hcb] at hslope
  have hle := exAG_pressure_le_abs K c
  rw [abs_of_pos hc0] at hle
  have h1 : δ * (c - b) ≤ X := by
    have hsplit : s * (c - b) = (c - b) + δ * (c - b) := by
      rw [hδ]
      ring
    linarith
  have h2 : δ + |X| ≤ δ * (c - b) := by
    have hcancel : δ * (|X| / δ) = |X| := by
      field_simp
    have h3 : 1 + |X| / δ ≤ c - b := by linarith
    nlinarith
  have hXabs : X ≤ |X| := le_abs_self X
  linarith

/-- **The pressure is one-Lipschitz in the field (tex 654).** For every real `K`,
`|ψ₃(K, h₁) - ψ₃(K, h₂)| ≤ |h₁ - h₂|`. -/
theorem exAG_pressure_lipschitz (K : ℝ) :
    LipschitzWith 1 (fun h : ℝ ↦ pressure (fun _ ↦ K) h) := by
  refine LipschitzWith.of_le_add fun x y ↦ ?_
  change pressure (fun _ ↦ K) x ≤ pressure (fun _ ↦ K) y + dist x y
  rw [Real.dist_eq]
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have hsl := exAG_mg_slope_le K (-y) (-x) (by linarith)
    rw [pressure_neg_field, pressure_neg_field] at hsl
    rw [abs_of_neg (by linarith)]
    linarith
  · simp
  · have hsl := exAG_mg_slope_le K y x hxy
    rw [abs_of_pos (by linarith)]
    linarith

/-- For `K ≥ 0` and `h > 0` the magnetization `m(K, h) = exAG_mag K h` is a genuine derivative
of the pressure in the field. -/
theorem exAG_mag_hasDerivAt (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    HasDerivAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (exAG_mag K h) h := by
  exact (zeroField_pressure_hasDerivAt_field hK hh).differentiableAt.hasDerivAt

/-- Bridge to the library form of the magnetization: for `K ≥ 0` and `h > 0`,
`m(K, h) = 1 - 2 Re (x F_K'(x))` at `x = e^{-2h}`, with `F_K = hfScalar K`
(`zeroField_pressure_hasDerivAt_field`). -/
theorem exAG_mag_eq (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    exAG_mag K h = 1 - 2 * (((Real.exp (-2 * h) : ℝ) : ℂ) *
        deriv (hfScalar K) ((Real.exp (-2 * h) : ℝ) : ℂ)).re := by
  exact (zeroField_pressure_hasDerivAt_field hK hh).deriv

/-- **`0 ≤ m(K, h) ≤ 1` (tex 654).** For `K ≥ 0` and `h > 0`. -/
theorem exAG_mag_bounds (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    0 ≤ exAG_mag K h ∧ exAG_mag K h ≤ 1 := by
  have hx0 : 0 < Real.exp (-2 * h) := Real.exp_pos _
  have hx1 : Real.exp (-2 * h) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hnorm : ‖((Real.exp (-2 * h) : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    exact hx1
  have hcls := hfScalar_mem_class hK
  have h0 := hcls.mag_re_nonneg _ hnorm
  have h1 := hcls.mag_re_le_one _ hx0 hx1
  have hre : (hfScalarMag (hfScalar K) ((Real.exp (-2 * h) : ℝ) : ℂ)).re = exAG_mag K h := by
    rw [exAG_mag_eq K hK h hh, hfScalarMag, mul_assoc, Complex.sub_re, Complex.one_re,
      Complex.mul_re 2, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  rw [hre] at h0 h1
  exact ⟨h0, h1⟩

/-- **`lim_{h ↓ 0} m(K, h) = m_+(K)` (tex 654).** For `K ≥ 0` the magnetization tends to the
spontaneous magnetization as the field decreases to zero. -/
theorem exAG_mag_tendsto (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (exAG_mag K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) := by
  have hexp : Tendsto (fun h : ℝ ↦ Real.exp (-2 * h)) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous fun h : ℝ ↦ Real.exp (-2 * h) := by fun_prop
      have hlim := hcont.tendsto 0
      simp only [mul_zero, Real.exp_zero] at hlim
      exact hlim.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh0 : (0 : ℝ) < h := hh
      exact Real.exp_lt_one_iff.2 (by linarith)
  have h1 := (zeroField_endpoint_density hK).comp hexp
  have h2 : Tendsto (fun h : ℝ ↦ 1 - 2 * (((Real.exp (-2 * h) : ℝ) : ℂ) *
      deriv (hfScalar K) ((Real.exp (-2 * h) : ℝ) : ℂ)).re) (𝓝[>] 0)
      (𝓝 (spontaneousMagnetization K)) := by
    have h3 := (h1.const_mul 2).const_sub 1
    have hval : 1 - 2 * ((1 - spontaneousMagnetization K) / 2) = spontaneousMagnetization K := by
      ring
    rw [hval] at h3
    exact h3
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (exAG_mag_eq K hK h hh).symm

/-- **`ψ₃(K, h) → ψ₃(K)` as `h ↓ 0` (tex 671).** By the field Lipschitz estimate; every real
`K`. -/
theorem exAG_pressure_tendsto_zero (K : ℝ) :
    Tendsto (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (𝓝[>] 0) (𝓝 (isoPressure K)) := by
  have hup : Tendsto (fun h : ℝ ↦ isoPressure K + h) (𝓝[>] 0) (𝓝 (isoPressure K)) := by
    have hlim : Tendsto (fun h : ℝ ↦ isoPressure K + h) (𝓝 0) (𝓝 (isoPressure K + 0)) :=
      (continuous_const.add continuous_id).tendsto 0
    rw [add_zero] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact Eventually.of_forall fun h ↦ exAG_isoPressure_le K h
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hle := exAG_pressure_le_abs K h
    rwa [abs_of_pos (show (0 : ℝ) < h from hh)] at hle

/-- **Inventory entry J46 (tex 652-655), the statements that do not involve `ν_K`.** For
`K ≥ 0`: the pressure is convex and one-Lipschitz in the field; for `h > 0` the magnetization
`m(K, h)` is its derivative and `0 ≤ m(K, h) ≤ 1`; `m(K, h) → m_+(K)` as `h ↓ 0`; `m_+(K)` is
the right derivative of the pressure at zero field; and `m_+(K)` is the magnetization of the
plus state (the infimum over `M` of the plus-boundary magnetizations at the origin of the cubes
of radius `M`). -/
theorem exAG_mag_props (K : ℝ) (hK : 0 ≤ K) :
    ConvexOn ℝ Set.univ (fun h : ℝ ↦ pressure (fun _ ↦ K) h) ∧
    LipschitzWith 1 (fun h : ℝ ↦ pressure (fun _ ↦ K) h) ∧
    (∀ h : ℝ, 0 < h → HasDerivAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (exAG_mag K h) h ∧
      0 ≤ exAG_mag K h ∧ exAG_mag K h ≤ 1) ∧
    Tendsto (exAG_mag K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) ∧
    HasDerivWithinAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (spontaneousMagnetization K)
      (Set.Ici 0) 0 ∧
    spontaneousMagnetization K = ⨅ M, adcsPlusMag K M := by
  exact ⟨exAG_pressure_convex K, exAG_pressure_lipschitz K,
    fun h hh ↦ ⟨exAG_mag_hasDerivAt K hK h hh, exAG_mag_bounds K hK h hh⟩,
    exAG_mag_tendsto K hK, hasDerivWithinAt_pressure_field hK,
    spontaneousMagnetization_eq_iInf hK⟩

end Ising3D
