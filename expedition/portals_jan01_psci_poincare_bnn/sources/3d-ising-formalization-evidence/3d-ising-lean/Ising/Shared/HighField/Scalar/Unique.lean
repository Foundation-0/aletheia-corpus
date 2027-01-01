import Ising.Shared.HighField.Scalar.Radial

/-!
# Local-to-global uniqueness (Proposition 4.1 of the source), relative to the operator interface

The source's operator `R_{w,z}` and scalar extraction `c_{w,z}` (the "AOO maps") are not
constructed in this library. Everything here is RELATIVE to the interface through which the
source uses them, packaged as the hypothesis bundle `HfScalarInterface K R c uStar`:
on the anchor `|z| ≤ 1/32` the map `R z` sends the closed ball of radius `1/4` of `X` into
itself and is a `1/2`-contraction there, `c z` is `1`-Lipschitz there, and for `|z| < 1/32`
there is a fixed point `uStar z` in that ball with `hfScalar K z = c z (uStar z)` (the physical
identification on the anchor).

Under this interface, a function `F` holomorphic on the unit disc that is represented near `0`
as `F z = c z (u z)` by fixed points `u z = R z (u z)` with `‖u z‖ → 0` coincides with the
physical scalar `hfScalar K` on the whole unit disc; in particular its radial limit is
`ψ(K) - 3K`.
-/

open Filter Topology Metric

namespace Ising3D

/-- **The operator interface of the source** (a hypothesis bundle, not a construction): on the
anchor `|z| ≤ 1/32`, `R z` maps the closed `1/4`-ball of `X` into itself with Lipschitz constant
`1/2` and `c z` is `1`-Lipschitz on that ball; for `|z| < 1/32`, `uStar z` is a fixed point of
`R z` in that ball and the physical scalar is `hfScalar K z = c z (uStar z)`. -/
structure HfScalarInterface {X : Type*} [NormedAddCommGroup X] (K : ℝ) (R : ℂ → X → X)
    (c : ℂ → X → ℂ) (uStar : ℂ → X) : Prop where
  /-- `R z` maps the closed `1/4`-ball into itself. -/
  maps_ball : ∀ z : ℂ, ‖z‖ ≤ 1 / 32 → ∀ u : X, ‖u‖ ≤ 1 / 4 → ‖R z u‖ ≤ 1 / 4
  /-- `R z` is a `1/2`-contraction on the closed `1/4`-ball. -/
  contraction : ∀ z : ℂ, ‖z‖ ≤ 1 / 32 → ∀ u v : X, ‖u‖ ≤ 1 / 4 → ‖v‖ ≤ 1 / 4 →
    ‖R z u - R z v‖ ≤ 1 / 2 * ‖u - v‖
  /-- `c z` is `1`-Lipschitz on the closed `1/4`-ball. -/
  scalar_lipschitz : ∀ z : ℂ, ‖z‖ ≤ 1 / 32 → ∀ u v : X, ‖u‖ ≤ 1 / 4 → ‖v‖ ≤ 1 / 4 →
    ‖c z u - c z v‖ ≤ ‖u - v‖
  /-- The fixed-point family lies in the closed `1/4`-ball. -/
  star_mem : ∀ z : ℂ, ‖z‖ < 1 / 32 → ‖uStar z‖ ≤ 1 / 4
  /-- `uStar z` is a fixed point of `R z`. -/
  star_fixed : ∀ z : ℂ, ‖z‖ < 1 / 32 → uStar z = R z (uStar z)
  /-- Physical identification on the anchor: `F*_K(z) = c z (uStar z)`. -/
  physical : ∀ z : ℂ, ‖z‖ < 1 / 32 → hfScalar K z = c z (uStar z)

variable {X : Type*} [NormedAddCommGroup X]

/-- A map that is a `1/2`-contraction on a ball has at most one fixed point in that ball. -/
theorem hfScalar_fixed_point_unique {T : X → X} {ρ : ℝ}
    (hT : ∀ u v : X, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖T u - T v‖ ≤ 1 / 2 * ‖u - v‖) {u v : X}
    (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ) (hfu : u = T u) (hfv : v = T v) : u = v := by
  have h := hT u v hu hv
  rw [← hfu, ← hfv] at h
  have h0 : ‖u - v‖ ≤ 0 := by linarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-- Under the interface, every fixed point of `R z` in the closed `1/4`-ball, `|z| < 1/32`, is
`uStar z`. -/
theorem hfScalarInterface_fixed_eq {K : ℝ} {R : ℂ → X → X} {c : ℂ → X → ℂ} {uStar : ℂ → X}
    (hI : HfScalarInterface K R c uStar) {z : ℂ} (hz : ‖z‖ < 1 / 32) {u : X}
    (hu : ‖u‖ ≤ 1 / 4) (hfix : u = R z u) : u = uStar z :=
  hfScalar_fixed_point_unique (hI.contraction z hz.le) hu (hI.star_mem z hz) hfix
    (hI.star_fixed z hz)

/-- **Proposition 4.1 (local-to-global uniqueness), punctured form.** Under the interface, let
`F` be holomorphic on the unit disc and suppose that on a punctured neighbourhood of `0` there
are fixed points `u z = R z (u z)` with `‖u z‖ → 0` and `F z = c z (u z)`. Then `F = F*_K` on
the whole unit disc. Neither holomorphy of `u`, nor its value at `0`, nor `F 0 = 0` is
required. -/
theorem hfScalar_eqOn_of_local_fixed_point {K : ℝ} (hK : 0 ≤ K) {R : ℂ → X → X}
    {c : ℂ → X → ℂ} {uStar : ℂ → X} (hI : HfScalarInterface K R c uStar) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) {u : ℂ → X}
    (hu0 : Tendsto (fun z ↦ ‖u z‖) (𝓝[≠] 0) (𝓝 0))
    (hufix : ∀ᶠ z in 𝓝[≠] (0 : ℂ), u z = R z (u z))
    (huF : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F z = c z (u z)) :
    Set.EqOn F (hfScalar K) (ball 0 1) := by
  have hsmall : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖u z‖ ≤ 1 / 4 :=
    hu0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hanchor : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ < 1 / 32 := by
    have h : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) (1 / 32) :=
      ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 32)
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun z hz ↦ mem_ball_zero_iff.1 hz
  have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F z = hfScalar K z := by
    filter_upwards [hsmall, hanchor, hufix, huF] with z h1 h2 h3 h4
    rw [h4, hI.physical z h2, hfScalarInterface_fixed_eq hI h2 h1 h3]
  exact (hF.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hfScalar_analyticOnNhd hK) (convex_ball 0 1).isPreconnected (mem_ball_self one_pos)
    hev.frequently

/-- If `F` agrees with the physical scalar on the unit disc, then its radial limit along the
real axis is `ψ(K) - 3K`, the zero-field value attached to it is `ψ(K)`, and it gives the
pressure in every real field `h > 0` by `Ψ(K, h) = 3K + h + F(e^{-2h})`. -/
theorem hfScalar_radial_of_eqOn {K : ℝ} (hK : 0 ≤ K) {F : ℂ → ℂ}
    (hF : Set.EqOn F (hfScalar K) (ball 0 1)) :
    Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1) (𝓝 ((isoPressure K - 3 * K : ℝ) : ℂ)) ∧
      hfScalarZeroField K F = isoPressure K ∧
      ∀ h : ℝ, 0 < h →
        pressure (fun _ ↦ K) h = 3 * K + h + (F ((Real.exp (-2 * h) : ℝ) : ℂ)).re ∧
          (F ((Real.exp (-2 * h) : ℝ) : ℂ)).im = 0 := by
  have hmem : ∀ x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 → (x : ℂ) ∈ ball (0 : ℂ) 1 := by
    intro x hx
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2
  have hev : ∀ᶠ x : ℝ in 𝓝[<] 1, F (x : ℂ) = hfScalar K (x : ℂ) := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
    exact hF (hmem x hx)
  have hC := hfScalar_mem_class hK
  refine ⟨?_, ?_, fun h hh ↦ ?_⟩
  · have h := hfScalarRadial_tendsto hC
    rw [hfScalarRadial_hfScalar hK] at h
    exact h.congr' (hev.mono fun x hx ↦ hx.symm)
  · have h := hfScalarRadial_tendsto_re hC
    rw [hfScalarRadial_hfScalar hK] at h
    have h' : Tendsto (fun x : ℝ ↦ (F (x : ℂ)).re) (𝓝[<] 1) (𝓝 (isoPressure K - 3 * K)) :=
      h.congr' (hev.mono fun x hx ↦ (congrArg Complex.re hx).symm)
    rw [hfScalarZeroField, hfScalarRadial, h'.limUnder_eq]
    ring
  · rw [hF (hmem _ ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩)]
    exact hfScalar_pressure_eq hK hh

/-- **Membership of the physical scalar in the class `C_K`.** Under the interface, if moreover
`‖uStar z‖ → 0` as `z → 0`, then `F*_K` itself is represented near `0` by fixed points tending
to `0`: the class of Proposition 4.1 is not empty. -/
theorem hfScalar_local_fixed_point {K : ℝ} {R : ℂ → X → X} {c : ℂ → X → ℂ} {uStar : ℂ → X}
    (hI : HfScalarInterface K R c uStar)
    (hStar0 : Tendsto (fun z ↦ ‖uStar z‖) (𝓝 0) (𝓝 0)) :
    ∃ u : ℂ → X, Tendsto (fun z ↦ ‖u z‖) (𝓝 0) (𝓝 0) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), u z = R z (u z)) ∧ ∀ᶠ z in 𝓝 (0 : ℂ), hfScalar K z = c z (u z) := by
  have h : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) (1 / 32) :=
    ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 32)
  exact ⟨uStar, hStar0, h.mono fun z hz ↦ hI.star_fixed z (mem_ball_zero_iff.1 hz),
    h.mono fun z hz ↦ hI.physical z (mem_ball_zero_iff.1 hz)⟩

end Ising3D
