import Ising.Shared.HighField.Operator.Main

/-!
# The global scalar theorem for the AOO operator (unconditional form)

`AooMain.lean` proves that the AOO maps — the operator `aooR w z` on the weighted space `AooX`
of translation-invariant layer interactions, the scalar `aooC w z` and the fixed point
`aooUStar w z`, at `w = e^{-2K}` — satisfy the contraction interface of the global scalar
theorem (`aoo_interface`), and that the physical high-field scalar is the scalar of the fixed
point on the anchor disc (`hfScalar_eq_aooScalar`). Feeding this instance into the abstract
statements G2 and G3 of `HfScalarMain.lean` gives the theorems below, in which no hypothesis on
an abstract operator is left.
-/

open Filter Topology Metric

namespace Ising3D

/-- **G2 for the AOO operator (uniqueness, unconditional).** Let `K ≥ 0` and `w = e^{-2K}`. If
`F` is holomorphic on the unit disc with `F 0 = 0` and, on a neighbourhood of `0`, there are
fixed points `u z = R_{w,z}(u z)` of the AOO operator with `‖u z‖ → 0` as `z → 0` and
`F z = c_{w,z}(u z)`, then `F` is the physical scalar `F*_K` on the whole disc; its radial
limit at `1` is `ψ(K) - 3K`, and it gives the pressure in every field `h > 0`. Neither
holomorphy of `u` nor its existence away from `0` is assumed. -/
theorem hfScalar_G2_aoo {K : ℝ} (hK : 0 ≤ K) (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hF0 : F 0 = 0) (u : ℂ → AooX)
    (hu0 : Tendsto (fun z ↦ ‖u z‖) (𝓝 0) (𝓝 0))
    (hufix : ∀ᶠ z in 𝓝 (0 : ℂ), u z = aooR (Real.exp (-2 * K)) z (u z))
    (huF : ∀ᶠ z in 𝓝 (0 : ℂ), F z = aooC (Real.exp (-2 * K)) z (u z)) :
    (∀ z : ℂ, ‖z‖ < 1 → F z = hfScalar K z) ∧
      Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1) (𝓝 ((isoPressure K - 3 * K : ℝ) : ℂ)) ∧
      hfScalarZeroField K F = isoPressure K ∧
      ∀ h : ℝ, 0 < h →
        pressure (fun _ ↦ K) h = 3 * K + h + (F ((Real.exp (-2 * h) : ℝ) : ℂ)).re ∧
          (F ((Real.exp (-2 * h) : ℝ) : ℂ)).im = 0 := by
  have hI := aoo_interface hK
  exact hfScalar_G2_uniqueness hK _ _ _ hI.maps_ball hI.contraction hI.scalar_lipschitz
    hI.star_mem hI.star_fixed hI.physical F hF hF0 u hu0 hufix huF

/-- **G3 for the AOO operator (interior stability bound, unconditional).** Let `K ≥ 0`,
`w = e^{-2K}`, `F` in the class `HfScalarClass`, `0 < r₀ < 1/32`, and let `v` be any map from
`{|z| ≤ r₀}` to the ball of radius `1/4` of `AooX` with residuals
`‖v z - R_{w,z}(v z)‖ ≤ ε` and `‖F z - c_{w,z}(v z)‖ ≤ η` there. Then for `r₀ < r < ρ < 1` and
`|z| ≤ r`: `‖F z - F*_K z‖ ≤ (η + 2ε)^α (-2 log(1 - ρ))^{1-α}`,
`α = log(ρ/r)/log(ρ/r₀)`. -/
theorem hfScalar_G3_aoo_interior_bound {K : ℝ} (hK : 0 ≤ K) (F : ℂ → ℂ) (hF : HfScalarClass F)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₀' : r₀ < 1 / 32) (v : ℂ → AooX)
    (hv : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖v z‖ ≤ 1 / 4) (ε η : ℝ)
    (hε : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖v z - aooR (Real.exp (-2 * K)) z (v z)‖ ≤ ε)
    (hη : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖F z - aooC (Real.exp (-2 * K)) z (v z)‖ ≤ η) (r ρ : ℝ)
    (hr : r₀ < r) (hrρ : r < ρ) (hρ : ρ < 1) (z : ℂ) (hz : ‖z‖ ≤ r) :
    ‖F z - hfScalar K z‖ ≤ (η + 2 * ε) ^ (Real.log (ρ / r) / Real.log (ρ / r₀)) *
      (-2 * Real.log (1 - ρ)) ^ (1 - Real.log (ρ / r) / Real.log (ρ / r₀)) := by
  have hI := aoo_interface hK
  exact hfScalar_G3_interior_bound hK _ _ _ hI.maps_ball hI.contraction hI.scalar_lipschitz
    hI.star_mem hI.star_fixed hI.physical F hF r₀ hr₀ hr₀' v hv ε η hε hη r ρ hr hrρ hρ z hz

/-- **G3 for the AOO operator (zero-field stability bound, unconditional).** Same data as in
`hfScalar_G3_aoo_interior_bound`. For `0 < h < log(1/r₀)/2`:
`|p_F - ψ(K)| ≤ h + (η + 2ε)^{α_h} (-2 log(1 - e^{-h}))^{1-α_h}`, where
`p_F = 3K + F(1⁻)` and `α_h = h/(log(1/r₀) - h)`. -/
theorem hfScalar_G3_aoo_zero_field_bound {K : ℝ} (hK : 0 ≤ K) (F : ℂ → ℂ)
    (hF : HfScalarClass F) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₀' : r₀ < 1 / 32) (v : ℂ → AooX)
    (hv : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖v z‖ ≤ 1 / 4) (ε η : ℝ)
    (hε : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖v z - aooR (Real.exp (-2 * K)) z (v z)‖ ≤ ε)
    (hη : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖F z - aooC (Real.exp (-2 * K)) z (v z)‖ ≤ η) (h : ℝ)
    (hh : 0 < h) (hh' : h < Real.log (1 / r₀) / 2) :
    |hfScalarZeroField K F - isoPressure K| ≤
      h + (η + 2 * ε) ^ (h / (Real.log (1 / r₀) - h)) *
        (-2 * Real.log (1 - Real.exp (-h))) ^ (1 - h / (Real.log (1 / r₀) - h)) := by
  have hI := aoo_interface hK
  exact hfScalar_G3_zero_field_bound hK _ _ _ hI.maps_ball hI.contraction hI.scalar_lipschitz
    hI.star_mem hI.star_fixed hI.physical F hF r₀ hr₀ hr₀' v hv ε η hε hη h hh hh'

/-- **The pressure from the AOO fixed point.** For `K ≥ 0` and a field `h > (log 32)/2` (so
that `z = e^{-2h}` lies in the anchor disc), the pressure is
`Ψ(K, h) = 3K + h + Re c_{w,z}(u_*(w, z))`, `w = e^{-2K}`: the scalar of the fixed point of the
AOO operator. -/
theorem pressure_eq_aooScalar {K : ℝ} (hK : 0 ≤ K) {h : ℝ} (hh : Real.log 32 / 2 < h) :
    pressure (fun _ ↦ K) h = 3 * K + h +
      (aooC (Real.exp (-2 * K)) ((Real.exp (-2 * h) : ℝ) : ℂ)
        (aooUStar (Real.exp (-2 * K)) ((Real.exp (-2 * h) : ℝ) : ℂ))).re := by
  have hpos : 0 < h := lt_trans (by positivity) hh
  have hz : ‖((Real.exp (-2 * h) : ℝ) : ℂ)‖ < 1 / 32 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h32 : Real.exp (-2 * h) < Real.exp (-Real.log 32) := by
      apply Real.exp_lt_exp.2
      linarith
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at h32
    simpa using h32
  rw [← hfScalar_eq_aooScalar hK hz]
  exact (hfScalar_pressure_eq hK hpos).1

end Ising3D
