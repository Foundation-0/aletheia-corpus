import Ising.Shared.HighField.Scalar.Stability

/-!
# Global scalar existence, uniqueness and transport (HF-GLOBAL-SCALAR-v1): main statements

The three claims G1, G2, G3 of `hf_scalar_statement.md`, with the proofs of
`hf_scalar_proof.md`.

* **G1** (`hfScalar_G1_physical`, `hfScalar_G1_class`, `hfScalar_G1_schwarz`): the physical
  scalar `F*_K = hfScalar K` is holomorphic on the unit disc, vanishes at `0`, gives the
  pressure `Ψ(K, h) = 3K + h + F*_K(e^{-2h})`, belongs to the class `H`, and `p_{F*_K} = ψ(K)`;
  every `F` in `H` has a finite real radial limit with `0 ≤ F(1⁻) - F(e^{-2h}) ≤ h`; the
  Schwarz-lemma bounds hold for every holomorphic `F` with `F 0 = 0` and `Re M_F ≥ 0`.
* **G2** (`hfScalar_G2_uniqueness`, `hfScalar_G2_class_iff`): local-to-global uniqueness.
* **G3** (`hfScalar_G3_interior_bound`, `hfScalar_G3_zero_field_bound`): stability.

G2 and G3 are RELATIVE TO THE OPERATOR INTERFACE of the source: the maps `R z` ("`R_{w,z}`") and
`c z` ("`c_{w,z}`") and the fixed-point family `uStar z` are not constructed in this library;
their properties, including the physical identification `hfScalar K z = c z (uStar z)` on the
anchor `|z| < 1/32`, appear as explicit hypotheses of each statement.
-/

open Filter Topology Metric

namespace Ising3D

/-! ### G1 -/

/-- **G1, the physical scalar.** For `K ≥ 0`: `F*_K = hfScalar K` is analytic on the open unit
disc, belongs to the class `H` (so `F*_K(0) = 0`, `Re M ≥ 0` on the disc, `0 ≤ M ≤ 1` on
`(0, 1)`), its zero-field value is the zero-field pressure, `3K + F*_K(1⁻) = ψ(K)`, and for
every real field `h > 0`, `Ψ(K, h) = 3K + h + F*_K(e^{-2h})` with `F*_K(e^{-2h})` real. -/
theorem hfScalar_G1_physical {K : ℝ} (hK : 0 ≤ K) :
    AnalyticOnNhd ℂ (hfScalar K) (ball 0 1) ∧ HfScalarClass (hfScalar K) ∧
      hfScalarZeroField K (hfScalar K) = isoPressure K ∧
      ∀ h : ℝ, 0 < h →
        pressure (fun _ ↦ K) h = 3 * K + h + (hfScalar K ((Real.exp (-2 * h) : ℝ) : ℂ)).re ∧
          (hfScalar K ((Real.exp (-2 * h) : ℝ) : ℂ)).im = 0 :=
  ⟨hfScalar_analyticOnNhd hK, hfScalar_mem_class hK, hfScalarZeroField_hfScalar hK,
    fun _ hh ↦ hfScalar_pressure_eq hK hh⟩

/-- **G1, the class `H`.** Every `F` in `H` has the finite real radial limit
`F(1⁻) = hfScalarRadial F`; for every `h > 0` the value `F(e^{-2h})` is real,
`0 ≤ F(1⁻) - F(e^{-2h}) ≤ h`, and with `p_F = 3K + F(1⁻)`,
`0 ≤ 3K + h + F(e^{-2h}) - p_F ≤ h`. -/
theorem hfScalar_G1_class {F : ℂ → ℂ} (hF : HfScalarClass F) (K : ℝ) :
    Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1) (𝓝 ((hfScalarRadial F : ℝ) : ℂ)) ∧
      ∀ h : ℝ, 0 < h →
        (F ((Real.exp (-2 * h) : ℝ) : ℂ)).im = 0 ∧
        0 ≤ hfScalarRadial F - (F ((Real.exp (-2 * h) : ℝ) : ℂ)).re ∧
        hfScalarRadial F - (F ((Real.exp (-2 * h) : ℝ) : ℂ)).re ≤ h ∧
        0 ≤ 3 * K + h + (F ((Real.exp (-2 * h) : ℝ) : ℂ)).re - hfScalarZeroField K F ∧
        3 * K + h + (F ((Real.exp (-2 * h) : ℝ) : ℂ)).re - hfScalarZeroField K F ≤ h := by
  refine ⟨hfScalarRadial_tendsto hF, fun h hh ↦ ?_⟩
  have h1 := hfScalarRadial_sub_exp_mem hF hh
  have h2 := hfScalarClass_im_eq_zero hF (Real.exp_pos (-2 * h)).le
    (Real.exp_lt_one_iff.2 (by linarith))
  unfold hfScalarZeroField
  exact ⟨h2, h1.1, h1.2, by linarith [h1.2], by linarith [h1.1]⟩

/-- **G1, Schwarz-lemma bounds (Lemma 3.1).** For ANY `F` holomorphic on the open unit disc
with `F 0 = 0` and `Re M_F ≥ 0` (no real-axis hypothesis):
`‖F'(z)‖ ≤ 1/(1 - ‖z‖)` and `‖F(z)‖ ≤ -log(1 - ‖z‖)` for `|z| < 1`. -/
theorem hfScalar_G1_schwarz {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) (hF0 : F 0 = 0)
    (hre : ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ (hfScalarMag F z).re) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖deriv F z‖ ≤ 1 / (1 - ‖z‖) ∧ ‖F z‖ ≤ -Real.log (1 - ‖z‖) :=
  ⟨hfScalar_norm_deriv_le hF hre hz, hfScalar_norm_le hF hF0 hre hz⟩

/-! ### G2 -/

/-- **G2 (Proposition 4.1, local-to-global uniqueness), relative to the operator interface.**
Let `X` be a complex Banach space and `K ≥ 0`. INTERFACE HYPOTHESES (the source's "AOO maps",
not constructed here): for `|z| ≤ 1/32`, `R z` maps the closed `1/4`-ball of `X` into itself
with Lipschitz constant `1/2` and `c z` is `1`-Lipschitz on that ball; for `|z| < 1/32`,
`uStar z` is a fixed point of `R z` in that ball and `hfScalar K z = c z (uStar z)` (physical
identification on the anchor).

CONCLUSION: if `F` is holomorphic on the unit disc, `F 0 = 0`, and near `0` there are fixed
points `u z = R z (u z)` with `‖u z‖ → 0` and `F z = c z (u z)`, then `F = F*_K` on the whole
unit disc; its radial limit is `ψ(K) - 3K`, its zero-field value is `ψ(K)`, and it gives the
pressure `Ψ(K, h) = 3K + h + F(e^{-2h})` in every real field `h > 0`. Holomorphy of `u` is not
required. (The proof uses neither completeness of `X`, nor `F 0 = 0`, nor the self-mapping and
`c`-Lipschitz hypotheses; see `hfScalar_eqOn_of_local_fixed_point` for the punctured form.) -/
theorem hfScalar_G2_uniqueness {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {K : ℝ} (hK : 0 ≤ K) (R : ℂ → X → X) (c : ℂ → X → ℂ) (uStar : ℂ → X)
    (hR_maps : ∀ z : ℂ, ‖z‖ ≤ 1 / 32 → ∀ u : X, ‖u‖ ≤ 1 / 4 → ‖R z u‖ ≤ 1 / 4)
    (hR_lip : ∀ z : ℂ, ‖z‖ ≤ 1 / 32 → ∀ u v : X, ‖u‖ ≤ 1 / 4 → ‖v‖ ≤ 1 / 4 →
      ‖R z u - R z v‖ ≤ 1 / 2 * ‖u - v‖)
    (hc_lip : ∀ z : ℂ, ‖z‖ ≤ 1 / 32 → ∀ u v : X, ‖u‖ ≤ 1 / 4 → ‖v‖ ≤ 1 / 4 →
      ‖c z u - c z v‖ ≤ ‖u - v‖)
    (hStar_mem : ∀ z : ℂ, ‖z‖ < 1 / 32 → ‖uStar z‖ ≤ 1 / 4)
    (hStar_fix : ∀ z : ℂ, ‖z‖ < 1 / 32 → uStar z = R z (uStar z))
    (hphys : ∀ z : ℂ, ‖z‖ < 1 / 32 → hfScalar K z = c z (uStar z))
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (ball 0 1)) (_hF0 : F 0 = 0) (u : ℂ → X)
    (hu0 : Tendsto (fun z ↦ ‖u z‖) (𝓝 0) (𝓝 0))
    (hufix : ∀ᶠ z in 𝓝 (0 : ℂ), u z = R z (u z))
    (huF : ∀ᶠ z in 𝓝 (0 : ℂ), F z = c z (u z)) :
    (∀ z : ℂ, ‖z‖ < 1 → F z = hfScalar K z) ∧
      Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1) (𝓝 ((isoPressure K - 3 * K : ℝ) : ℂ)) ∧
      hfScalarZeroField K F = isoPressure K ∧
      ∀ h : ℝ, 0 < h →
        pressure (fun _ ↦ K) h = 3 * K + h + (F ((Real.exp (-2 * h) : ℝ) : ℂ)).re ∧
          (F ((Real.exp (-2 * h) : ℝ) : ℂ)).im = 0 := by
  have hI : HfScalarInterface K R c uStar :=
    ⟨hR_maps, hR_lip, hc_lip, hStar_mem, hStar_fix, hphys⟩
  have heq : Set.EqOn F (hfScalar K) (ball 0 1) :=
    hfScalar_eqOn_of_local_fixed_point hK hI hF (hu0.mono_left nhdsWithin_le_nhds)
      (hufix.filter_mono nhdsWithin_le_nhds) (huF.filter_mono nhdsWithin_le_nhds)
  exact ⟨fun z hz ↦ heq (mem_ball_zero_iff.2 hz), hfScalar_radial_of_eqOn hK heq⟩

/-- **G2, the class `C_K` consists of exactly `F*_K`.** Under the operator interface of
`hfScalar_G2_uniqueness` and the additional interface hypothesis `‖uStar z‖ → 0` as `z → 0`
(the source's `u_*(w, 0) = 0` with continuity), a function `F` belongs to the class `C_K`
(holomorphic on the unit disc, `F 0 = 0`, represented near `0` by fixed points tending to `0`)
if and only if it coincides with `F*_K` on the open unit disc. -/
theorem hfScalar_G2_class_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {K : ℝ} (hK : 0 ≤ K) (R : ℂ → X → X) (c : ℂ → X → ℂ) (uStar : ℂ → X)
    (hR_maps : ∀ z : ℂ, ‖z‖ ≤ 1 / 32 → ∀ u : X, ‖u‖ ≤ 1 / 4 → ‖R z u‖ ≤ 1 / 4)
    (hR_lip : ∀ z : ℂ, ‖z‖ ≤ 1 / 32 → ∀ u v : X, ‖u‖ ≤ 1 / 4 → ‖v‖ ≤ 1 / 4 →
      ‖R z u - R z v‖ ≤ 1 / 2 * ‖u - v‖)
    (hc_lip : ∀ z : ℂ, ‖z‖ ≤ 1 / 32 → ∀ u v : X, ‖u‖ ≤ 1 / 4 → ‖v‖ ≤ 1 / 4 →
      ‖c z u - c z v‖ ≤ ‖u - v‖)
    (hStar_mem : ∀ z : ℂ, ‖z‖ < 1 / 32 → ‖uStar z‖ ≤ 1 / 4)
    (hStar_fix : ∀ z : ℂ, ‖z‖ < 1 / 32 → uStar z = R z (uStar z))
    (hphys : ∀ z : ℂ, ‖z‖ < 1 / 32 → hfScalar K z = c z (uStar z))
    (hStar0 : Tendsto (fun z ↦ ‖uStar z‖) (𝓝 0) (𝓝 0)) (F : ℂ → ℂ) :
    (DifferentiableOn ℂ F (ball 0 1) ∧ F 0 = 0 ∧
      ∃ u : ℂ → X, Tendsto (fun z ↦ ‖u z‖) (𝓝 0) (𝓝 0) ∧
        (∀ᶠ z in 𝓝 (0 : ℂ), u z = R z (u z)) ∧ ∀ᶠ z in 𝓝 (0 : ℂ), F z = c z (u z)) ↔
      ∀ z : ℂ, ‖z‖ < 1 → F z = hfScalar K z := by
  have hI : HfScalarInterface K R c uStar :=
    ⟨hR_maps, hR_lip, hc_lip, hStar_mem, hStar_fix, hphys⟩
  constructor
  · rintro ⟨hF, hF0, u, hu0, hufix, huF⟩
    exact (hfScalar_G2_uniqueness hK R c uStar hR_maps hR_lip hc_lip hStar_mem hStar_fix hphys
      F hF hF0 u hu0 hufix huF).1
  · intro heq
    have heq' : Set.EqOn F (hfScalar K) (ball 0 1) := fun z hz ↦ heq z (mem_ball_zero_iff.1 hz)
    obtain ⟨u, hu0, hufix, huF⟩ := hfScalar_local_fixed_point hI hStar0
    refine ⟨(hfScalar_differentiableOn hK).congr heq', ?_, u, hu0, hufix, ?_⟩
    · rw [heq 0 (by simp), hfScalar_zero hK]
    · have hball : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) 1 := ball_mem_nhds 0 one_pos
      filter_upwards [huF, hball] with z hz hzb
      rw [heq' hzb, hz]

/-! ### G3 -/

/-- **G3 (Theorem 5.2, interior bound), relative to the operator interface.** Interface
hypotheses as in `hfScalar_G2_uniqueness`. Let `F` be in the class `H`, `0 < r₀ < 1/32`, and let
`v` be ANY `X`-valued choice on `|z| ≤ r₀` (no continuity) with values in the closed `1/4`-ball
and with residual bounds `‖v z - R z (v z)‖ ≤ ε`, `‖F z - c z (v z)‖ ≤ η` for all `|z| ≤ r₀`;
`δ = η + 2ε`. Then for `r₀ < r < ρ < 1` and all `|z| ≤ r`,
`‖F z - F*_K z‖ ≤ δ^α B_ρ^{1-α}`, `α = log(ρ/r)/log(ρ/r₀)`, `B_ρ = -2 log(1 - ρ)`.
For `δ = 0` the right side is `0`. No constant depends on `K`. (Only holomorphy, `F 0 = 0` and
`Re M_F ≥ 0` are used of the class `H`: see `hfScalar_interior_bound`.) -/
theorem hfScalar_G3_interior_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {K : ℝ} (hK : 0 ≤ K) (R : ℂ → X → X) (c : ℂ → X → ℂ) (uStar : ℂ → X)
    (hR_maps : ∀ z : ℂ, ‖z‖ ≤ 1 / 32 → ∀ u : X, ‖u‖ ≤ 1 / 4 → ‖R z u‖ ≤ 1 / 4)
    (hR_lip : ∀ z : ℂ, ‖z‖ ≤ 1 / 32 → ∀ u v : X, ‖u‖ ≤ 1 / 4 → ‖v‖ ≤ 1 / 4 →
      ‖R z u - R z v‖ ≤ 1 / 2 * ‖u - v‖)
    (hc_lip : ∀ z : ℂ, ‖z‖ ≤ 1 / 32 → ∀ u v : X, ‖u‖ ≤ 1 / 4 → ‖v‖ ≤ 1 / 4 →
      ‖c z u - c z v‖ ≤ ‖u - v‖)
    (hStar_mem : ∀ z : ℂ, ‖z‖ < 1 / 32 → ‖uStar z‖ ≤ 1 / 4)
    (hStar_fix : ∀ z : ℂ, ‖z‖ < 1 / 32 → uStar z = R z (uStar z))
    (hphys : ∀ z : ℂ, ‖z‖ < 1 / 32 → hfScalar K z = c z (uStar z))
    (F : ℂ → ℂ) (hF : HfScalarClass F) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₀' : r₀ < 1 / 32)
    (v : ℂ → X) (hv : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖v z‖ ≤ 1 / 4) (ε η : ℝ)
    (hε : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖v z - R z (v z)‖ ≤ ε)
    (hη : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖F z - c z (v z)‖ ≤ η) (r ρ : ℝ) (hr : r₀ < r) (hrρ : r < ρ)
    (hρ : ρ < 1) (z : ℂ) (hz : ‖z‖ ≤ r) :
    ‖F z - hfScalar K z‖ ≤ (η + 2 * ε) ^ (Real.log (ρ / r) / Real.log (ρ / r₀)) *
      (-2 * Real.log (1 - ρ)) ^ (1 - Real.log (ρ / r) / Real.log (ρ / r₀)) :=
  hfScalar_interior_bound hK ⟨hR_maps, hR_lip, hc_lip, hStar_mem, hStar_fix, hphys⟩
    hF.differentiableOn hF.map_zero hF.mag_re_nonneg hr₀ hr₀' hv hε hη hr hrρ hρ hz

/-- **G3 (Corollary 5.3, zero-field bound), relative to the operator interface.** Same
hypotheses as `hfScalar_G3_interior_bound`. With `A = log(1/r₀)` and `0 < h < A/2`,
`|p_F - ψ(K)| ≤ h + δ^{α_h} B_h^{1-α_h}`, where `p_F = 3K + F(1⁻)`, `δ = η + 2ε`,
`α_h = h/(A - h)` and `B_h = -2 log(1 - e^{-h})`. -/
theorem hfScalar_G3_zero_field_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {K : ℝ} (hK : 0 ≤ K) (R : ℂ → X → X) (c : ℂ → X → ℂ) (uStar : ℂ → X)
    (hR_maps : ∀ z : ℂ, ‖z‖ ≤ 1 / 32 → ∀ u : X, ‖u‖ ≤ 1 / 4 → ‖R z u‖ ≤ 1 / 4)
    (hR_lip : ∀ z : ℂ, ‖z‖ ≤ 1 / 32 → ∀ u v : X, ‖u‖ ≤ 1 / 4 → ‖v‖ ≤ 1 / 4 →
      ‖R z u - R z v‖ ≤ 1 / 2 * ‖u - v‖)
    (hc_lip : ∀ z : ℂ, ‖z‖ ≤ 1 / 32 → ∀ u v : X, ‖u‖ ≤ 1 / 4 → ‖v‖ ≤ 1 / 4 →
      ‖c z u - c z v‖ ≤ ‖u - v‖)
    (hStar_mem : ∀ z : ℂ, ‖z‖ < 1 / 32 → ‖uStar z‖ ≤ 1 / 4)
    (hStar_fix : ∀ z : ℂ, ‖z‖ < 1 / 32 → uStar z = R z (uStar z))
    (hphys : ∀ z : ℂ, ‖z‖ < 1 / 32 → hfScalar K z = c z (uStar z))
    (F : ℂ → ℂ) (hF : HfScalarClass F) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₀' : r₀ < 1 / 32)
    (v : ℂ → X) (hv : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖v z‖ ≤ 1 / 4) (ε η : ℝ)
    (hε : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖v z - R z (v z)‖ ≤ ε)
    (hη : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖F z - c z (v z)‖ ≤ η) (h : ℝ) (hh : 0 < h)
    (hh' : h < Real.log (1 / r₀) / 2) :
    |hfScalarZeroField K F - isoPressure K| ≤
      h + (η + 2 * ε) ^ (h / (Real.log (1 / r₀) - h)) *
        (-2 * Real.log (1 - Real.exp (-h))) ^ (1 - h / (Real.log (1 / r₀) - h)) :=
  hfScalar_zero_field_bound hK ⟨hR_maps, hR_lip, hc_lip, hStar_mem, hStar_fix, hphys⟩ hF hr₀
    hr₀' hv hε hη hh hh'

end Ising3D
