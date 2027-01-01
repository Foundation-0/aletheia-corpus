import Ising.Shared.HighField.Scalar.Unique
import Ising.Shared.HighField.Scalar.Schwarz

/-!
# A global a posteriori bound from the local operator residual (§5 of the source)

Relative to the operator interface `HfScalarInterface K R c uStar` (see `HfScalarUnique`), let
`0 < r₀ < 1/32` and let `v` be any `X`-valued choice on `|z| ≤ r₀` with values in the closed
`1/4`-ball, with residual bounds `‖v z - R z (v z)‖ ≤ ε` and `‖F z - c z (v z)‖ ≤ η` there;
put `δ = η + 2ε`.

* `hfScalar_anchor_bound` (5.3): `‖F - F*_K‖ ≤ δ` on `|z| ≤ r₀`, for an arbitrary function `F`.
* `hfScalar_three_circles`: Hadamard's three-circles inequality on the unit disc, from the
  three-lines theorem after `z = e^w`.
* `hfScalar_interior_bound` (Theorem 5.2): for `r₀ < r < ρ < 1`,
  `sup_{|z| ≤ r} ‖F - F*_K‖ ≤ δ^α B_ρ^{1-α}`, `α = log(ρ/r)/log(ρ/r₀)`, `B_ρ = -2 log(1-ρ)`.
* `hfScalar_zero_field_bound` (Corollary 5.3): `|p_F - ψ(K)| ≤ h + δ^{α_h} B_h^{1-α_h}`.
* `hfScalar_interior_bound_sSup`: the same with the suprema `ε = sup ‖v - R(v)‖`,
  `η = sup ‖F - c(v)‖` of the source, which are finite (`hfScalar_residual_bddAbove`).
* `hfScalar_eqOn_of_witnesses`: residuals tending to `0` on a fixed anchor force `F = F*_K`.
* `hfScalar_zero_field_log_modulus` (5.5): the explicit logarithmic modulus
  `|p_F - ψ(K)| ≤ (log(1/r₀) + 4) log L / L`, `L = log(1/δ) ≥ e`.
-/

open Filter Topology Metric

namespace Ising3D

variable {X : Type*} [NormedAddCommGroup X]

/-- **Residual bound on the anchor, (5.3).** Under the interface, if `v` takes values in the
closed `1/4`-ball on `|z| ≤ r₀ < 1/32` with `‖v - R(v)‖ ≤ ε` and `‖F - c(v)‖ ≤ η` there, then
`‖F z - F*_K z‖ ≤ η + 2ε` for `|z| ≤ r₀`. No hypothesis on `F` is needed. -/
theorem hfScalar_anchor_bound {K : ℝ} {R : ℂ → X → X} {c : ℂ → X → ℂ} {uStar : ℂ → X}
    (hI : HfScalarInterface K R c uStar) {F : ℂ → ℂ} {r₀ : ℝ} (hr₀' : r₀ < 1 / 32)
    {v : ℂ → X} (hv : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖v z‖ ≤ 1 / 4) {ε η : ℝ}
    (hε : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖v z - R z (v z)‖ ≤ ε)
    (hη : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖F z - c z (v z)‖ ≤ η) {z : ℂ} (hz : ‖z‖ ≤ r₀) :
    ‖F z - hfScalar K z‖ ≤ η + 2 * ε := by
  have hz' : ‖z‖ < 1 / 32 := hz.trans_lt hr₀'
  have h1 : ‖v z - uStar z‖ ≤ 2 * ε := by
    have hc := hI.contraction z hz'.le (v z) (uStar z) (hv z hz) (hI.star_mem z hz')
    rw [← hI.star_fixed z hz'] at hc
    have htri : ‖v z - uStar z‖ ≤ ‖v z - R z (v z)‖ + ‖R z (v z) - uStar z‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith [hε z hz]
  have h2 := hI.scalar_lipschitz z hz'.le (v z) (uStar z) (hv z hz) (hI.star_mem z hz')
  rw [hI.physical z hz']
  calc ‖F z - c z (uStar z)‖ ≤ ‖F z - c z (v z)‖ + ‖c z (v z) - c z (uStar z)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ η + 2 * ε := by linarith [hη z hz]

/-- **Hadamard's three-circles inequality** on the unit disc: if `D` is holomorphic on the open
unit disc, `‖D‖ ≤ a` on `|z| = r₀` and `‖D‖ ≤ b` on `|z| = ρ`, `0 < r₀ < ρ < 1`, then for
`r₀ ≤ |z| ≤ ρ`, `‖D z‖ ≤ a^α b^{1-α}` with `α = log(ρ/|z|)/log(ρ/r₀)`. (For `a = 0` and
`|z| < ρ` the right side is `0`.) -/
theorem hfScalar_three_circles {D : ℂ → ℂ} (hD : DifferentiableOn ℂ D (ball 0 1))
    {r₀ ρ a b : ℝ} (hr₀ : 0 < r₀) (hρ : r₀ < ρ) (hρ1 : ρ < 1)
    (ha : ∀ z : ℂ, ‖z‖ = r₀ → ‖D z‖ ≤ a) (hb : ∀ z : ℂ, ‖z‖ = ρ → ‖D z‖ ≤ b) {z : ℂ}
    (hz0 : r₀ ≤ ‖z‖) (hz1 : ‖z‖ ≤ ρ) :
    ‖D z‖ ≤ a ^ (Real.log (ρ / ‖z‖) / Real.log (ρ / r₀)) *
      b ^ (1 - Real.log (ρ / ‖z‖) / Real.log (ρ / r₀)) := by
  have hρ0 : 0 < ρ := hr₀.trans hρ
  have hzpos : 0 < ‖z‖ := hr₀.trans_le hz0
  have hzne : z ≠ 0 := norm_pos_iff.1 hzpos
  have hlu : Real.log r₀ < Real.log ρ := Real.log_lt_log hr₀ hρ
  have hexp : ∀ w : ℂ, w.re ≤ Real.log ρ → ‖Complex.exp w‖ ≤ ρ := by
    intro w hw
    rw [Complex.norm_exp]
    calc Real.exp w.re ≤ Real.exp (Real.log ρ) := Real.exp_le_exp.2 hw
      _ = ρ := Real.exp_log hρ0
  have hfd : ∀ w : ℂ, w.re ≤ Real.log ρ →
      DifferentiableAt ℂ (fun w : ℂ ↦ D (Complex.exp w)) w := by
    intro w hw
    have hmem : Complex.exp w ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.2 ((hexp w hw).trans_lt hρ1)
    exact (hD.differentiableAt (isOpen_ball.mem_nhds hmem)).comp w Complex.differentiableAt_exp
  have hcl : closure (Complex.HadamardThreeLines.verticalStrip (Real.log r₀) (Real.log ρ)) ⊆
      Complex.HadamardThreeLines.verticalClosedStrip (Real.log r₀) (Real.log ρ) :=
    closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
      (isClosed_Icc.preimage Complex.continuous_re)
  have hdc : DiffContOnCl ℂ (fun w : ℂ ↦ D (Complex.exp w))
      (Complex.HadamardThreeLines.verticalStrip (Real.log r₀) (Real.log ρ)) :=
    DifferentiableOn.diffContOnCl fun w hw ↦ (hfd w (hcl hw).2).differentiableWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hD.continuousOn.mono (closedBall_subset_ball hρ1))
  have hB : BddAbove ((norm ∘ fun w : ℂ ↦ D (Complex.exp w)) ''
      Complex.HadamardThreeLines.verticalClosedStrip (Real.log r₀) (Real.log ρ)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hC _ (mem_closedBall_zero_iff.2 (hexp w hw.2))
  have ha' : ∀ w ∈ Complex.re ⁻¹' {Real.log r₀}, ‖D (Complex.exp w)‖ ≤ a := by
    intro w hw
    refine ha _ ?_
    rw [Complex.norm_exp, show w.re = Real.log r₀ from hw, Real.exp_log hr₀]
  have hb' : ∀ w ∈ Complex.re ⁻¹' {Real.log ρ}, ‖D (Complex.exp w)‖ ≤ b := by
    intro w hw
    refine hb _ ?_
    rw [Complex.norm_exp, show w.re = Real.log ρ from hw, Real.exp_log hρ0]
  have hw0 : Complex.log z ∈
      Complex.HadamardThreeLines.verticalClosedStrip (Real.log r₀) (Real.log ρ) := by
    change (Complex.log z).re ∈ Set.Icc (Real.log r₀) (Real.log ρ)
    rw [Complex.log_re]
    exact ⟨Real.log_le_log hr₀ hz0, Real.log_le_log hzpos hz1⟩
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := fun w : ℂ ↦ D (Complex.exp w)) hlu hw0 hdc hB ha' hb'
  simp only [Complex.exp_log hzne, Complex.log_re] at key
  have hul : Real.log ρ - Real.log r₀ ≠ 0 := (sub_pos.2 hlu).ne'
  have e1 : Real.log (ρ / ‖z‖) / Real.log (ρ / r₀) =
      1 - (Real.log ‖z‖ - Real.log r₀) / (Real.log ρ - Real.log r₀) := by
    rw [Real.log_div hρ0.ne' hzpos.ne', Real.log_div hρ0.ne' hr₀.ne']
    field_simp
    ring
  rw [e1, sub_sub_cancel]
  exact key

/-- **Theorem 5.2 (interior bound).** Under the interface, let `F` be holomorphic on the unit
disc with `F 0 = 0` and `Re M_F ≥ 0`, and let `v` be a witness on `|z| ≤ r₀`, `0 < r₀ < 1/32`,
with values in the closed `1/4`-ball and residual bounds `ε`, `η`. Then for `r₀ < r < ρ < 1` and
`|z| ≤ r`,
`‖F z - F*_K z‖ ≤ (η + 2ε)^α (-2 log(1 - ρ))^{1-α}`, `α = log(ρ/r)/log(ρ/r₀)`.
For `η + 2ε = 0` the right side is `0` (real powers: `0 ^ α = 0` for `α > 0`). -/
theorem hfScalar_interior_bound {K : ℝ} (hK : 0 ≤ K) {R : ℂ → X → X} {c : ℂ → X → ℂ}
    {uStar : ℂ → X} (hI : HfScalarInterface K R c uStar) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hF0 : F 0 = 0)
    (hre : ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ (hfScalarMag F z).re) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀' : r₀ < 1 / 32) {v : ℂ → X} (hv : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖v z‖ ≤ 1 / 4) {ε η : ℝ}
    (hε : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖v z - R z (v z)‖ ≤ ε)
    (hη : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖F z - c z (v z)‖ ≤ η) {r ρ : ℝ} (hr : r₀ < r) (hrρ : r < ρ)
    (hρ : ρ < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖F z - hfScalar K z‖ ≤ (η + 2 * ε) ^ (Real.log (ρ / r) / Real.log (ρ / r₀)) *
      (-2 * Real.log (1 - ρ)) ^ (1 - Real.log (ρ / r) / Real.log (ρ / r₀)) := by
  have hC := hfScalar_mem_class hK
  have hDd : DifferentiableOn ℂ (fun w : ℂ ↦ F w - hfScalar K w) (ball 0 1) :=
    hF.sub hC.differentiableOn
  have ha : ∀ w : ℂ, ‖w‖ = r₀ → ‖F w - hfScalar K w‖ ≤ η + 2 * ε := fun w hw ↦
    hfScalar_anchor_bound hI hr₀' hv hε hη hw.le
  have hb : ∀ w : ℂ, ‖w‖ = ρ → ‖F w - hfScalar K w‖ ≤ -2 * Real.log (1 - ρ) := by
    intro w hw
    have hw1 : ‖w‖ < 1 := by rw [hw]; exact hρ
    have h1 := hfScalar_norm_le hF hF0 hre hw1
    have h2 := hfScalar_norm_le hC.differentiableOn hC.map_zero hC.mag_re_nonneg hw1
    rw [hw] at h1 h2
    calc ‖F w - hfScalar K w‖ ≤ ‖F w‖ + ‖hfScalar K w‖ := norm_sub_le _ _
      _ ≤ -2 * Real.log (1 - ρ) := by linarith
  have hr0 : 0 < r := hr₀.trans hr
  have hsphere : ∀ w : ℂ, ‖w‖ = r →
      ‖F w - hfScalar K w‖ ≤ (η + 2 * ε) ^ (Real.log (ρ / r) / Real.log (ρ / r₀)) *
        (-2 * Real.log (1 - ρ)) ^ (1 - Real.log (ρ / r) / Real.log (ρ / r₀)) := by
    intro w hw
    have h := hfScalar_three_circles hDd hr₀ (hr.trans hrρ) hρ ha hb (z := w)
      (by rw [hw]; exact hr.le) (by rw [hw]; exact hrρ.le)
    rwa [hw] at h
  have hdc : DiffContOnCl ℂ (fun w : ℂ ↦ F w - hfScalar K w) (ball 0 r) :=
    (hDd.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (hrρ.trans hρ)))).diffContOnCl
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun w : ℂ ↦ F w - hfScalar K w)
    isBounded_ball hdc (fun w hw ↦ ?_) ?_
  · rw [frontier_ball _ hr0.ne'] at hw
    exact hsphere w (mem_sphere_zero_iff_norm.1 hw)
  · rw [closure_ball _ hr0.ne']
    exact mem_closedBall_zero_iff.2 hz

/-- **The suprema of the source are finite.** Under the interface, for `F` holomorphic on the
unit disc and a choice `v` with values in the closed `1/4`-ball on `|z| ≤ r₀ < 1/32`, the
residuals `‖v z - R z (v z)‖` and `‖F z - c z (v z)‖`, `|z| ≤ r₀`, are bounded above. (This is
where the self-mapping property of `R z` is used.) -/
theorem hfScalar_residual_bddAbove {K : ℝ} (hK : 0 ≤ K) {R : ℂ → X → X} {c : ℂ → X → ℂ}
    {uStar : ℂ → X} (hI : HfScalarInterface K R c uStar) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) {r₀ : ℝ} (hr₀' : r₀ < 1 / 32) {v : ℂ → X}
    (hv : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖v z‖ ≤ 1 / 4) :
    BddAbove ((fun w : ℂ ↦ ‖v w - R w (v w)‖) '' closedBall 0 r₀) ∧
      BddAbove ((fun w : ℂ ↦ ‖F w - c w (v w)‖) '' closedBall 0 r₀) := by
  have hsub : closedBall (0 : ℂ) r₀ ⊆ ball 0 1 := closedBall_subset_ball (by linarith)
  constructor
  · refine ⟨1 / 4 + 1 / 4, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hw' : ‖w‖ ≤ r₀ := mem_closedBall_zero_iff.1 hw
    exact (norm_sub_le _ _).trans
      (add_le_add (hv w hw') (hI.maps_ball w (hw'.trans hr₀'.le) _ (hv w hw')))
  · obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_bound_of_continuousOn
      (hF.continuousOn.mono hsub)
    obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_bound_of_continuousOn
      ((hfScalar_differentiableOn hK).continuousOn.mono hsub)
    refine ⟨C₁ + (C₂ + (1 / 4 + 1 / 4)), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hw' : ‖w‖ ≤ r₀ := mem_closedBall_zero_iff.1 hw
    have hw'' : ‖w‖ < 1 / 32 := hw'.trans_lt hr₀'
    have h1 := hI.scalar_lipschitz w hw''.le (uStar w) (v w) (hI.star_mem w hw'') (hv w hw')
    rw [← hI.physical w hw''] at h1
    have h2 : ‖uStar w - v w‖ ≤ 1 / 4 + 1 / 4 :=
      (norm_sub_le _ _).trans (add_le_add (hI.star_mem w hw'') (hv w hw'))
    have h3 : ‖c w (v w)‖ ≤ C₂ + (1 / 4 + 1 / 4) := by
      have e : c w (v w) = hfScalar K w - (hfScalar K w - c w (v w)) := by ring
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add (hC₂ w hw) (h1.trans h2))
    exact (norm_sub_le _ _).trans (add_le_add (hC₁ w hw) h3)

/-- **Theorem 5.2 with the suprema of the source.** Under the interface, for `F` holomorphic on
the unit disc with `F 0 = 0` and `Re M_F ≥ 0`, any choice `v` with values in the closed
`1/4`-ball on `|z| ≤ r₀`, `0 < r₀ < 1/32`, and `r₀ < r < ρ < 1`: with
`ε = sup_{|w| ≤ r₀} ‖v w - R w (v w)‖`, `η = sup_{|w| ≤ r₀} ‖F w - c w (v w)‖`, `δ = η + 2ε`,
`‖F z - F*_K z‖ ≤ δ^α (-2 log(1 - ρ))^{1-α}` for `|z| ≤ r`, `α = log(ρ/r)/log(ρ/r₀)`. -/
theorem hfScalar_interior_bound_sSup {K : ℝ} (hK : 0 ≤ K) {R : ℂ → X → X} {c : ℂ → X → ℂ}
    {uStar : ℂ → X} (hI : HfScalarInterface K R c uStar) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hF0 : F 0 = 0)
    (hre : ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ (hfScalarMag F z).re) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀' : r₀ < 1 / 32) {v : ℂ → X} (hv : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖v z‖ ≤ 1 / 4) {r ρ : ℝ}
    (hr : r₀ < r) (hrρ : r < ρ) (hρ : ρ < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖F z - hfScalar K z‖ ≤
      (sSup ((fun w : ℂ ↦ ‖F w - c w (v w)‖) '' closedBall 0 r₀) +
          2 * sSup ((fun w : ℂ ↦ ‖v w - R w (v w)‖) '' closedBall 0 r₀)) ^
          (Real.log (ρ / r) / Real.log (ρ / r₀)) *
        (-2 * Real.log (1 - ρ)) ^ (1 - Real.log (ρ / r) / Real.log (ρ / r₀)) := by
  obtain ⟨hbε, hbη⟩ := hfScalar_residual_bddAbove hK hI hF hr₀' hv
  exact hfScalar_interior_bound hK hI hF hF0 hre hr₀ hr₀' hv
    (fun w hw ↦ le_csSup hbε (Set.mem_image_of_mem _ (mem_closedBall_zero_iff.2 hw)))
    (fun w hw ↦ le_csSup hbη (Set.mem_image_of_mem _ (mem_closedBall_zero_iff.2 hw)))
    hr hrρ hρ hz

/-- **Corollary 5.3 (zero-field bound).** Under the interface, for `F` in the class `H` and a
witness `v` on `|z| ≤ r₀`, `0 < r₀ < 1/32`, with residual bounds `ε`, `η`: with
`A = log(1/r₀)` and `0 < h < A/2`,
`|p_F - ψ(K)| ≤ h + (η + 2ε)^{α_h} B_h^{1-α_h}`, `α_h = h/(A - h)`,
`B_h = -2 log(1 - e^{-h})`, where `p_F = 3K + F(1⁻)`. -/
theorem hfScalar_zero_field_bound {K : ℝ} (hK : 0 ≤ K) {R : ℂ → X → X} {c : ℂ → X → ℂ}
    {uStar : ℂ → X} (hI : HfScalarInterface K R c uStar) {F : ℂ → ℂ} (hF : HfScalarClass F)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ < 1 / 32) {v : ℂ → X}
    (hv : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖v z‖ ≤ 1 / 4) {ε η : ℝ}
    (hε : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖v z - R z (v z)‖ ≤ ε)
    (hη : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖F z - c z (v z)‖ ≤ η) {h : ℝ} (hh : 0 < h)
    (hh' : h < Real.log (1 / r₀) / 2) :
    |hfScalarZeroField K F - isoPressure K| ≤
      h + (η + 2 * ε) ^ (h / (Real.log (1 / r₀) - h)) *
        (-2 * Real.log (1 - Real.exp (-h))) ^ (1 - h / (Real.log (1 / r₀) - h)) := by
  have hA : Real.log (1 / r₀) = -Real.log r₀ := by rw [one_div, Real.log_inv]
  have hr : r₀ < Real.exp (-2 * h) := by
    rw [hA] at hh'
    calc r₀ = Real.exp (Real.log r₀) := (Real.exp_log hr₀).symm
      _ < Real.exp (-2 * h) := Real.exp_lt_exp.2 (by linarith)
  have hrρ : Real.exp (-2 * h) < Real.exp (-h) := Real.exp_lt_exp.2 (by linarith)
  have hρ : Real.exp (-h) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hnorm : ‖((Real.exp (-2 * h) : ℝ) : ℂ)‖ ≤ Real.exp (-2 * h) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hbound := hfScalar_interior_bound hK hI hF.differentiableOn hF.map_zero hF.mag_re_nonneg
    hr₀ hr₀' hv hε hη hr hrρ hρ hnorm
  have e1 : Real.log (Real.exp (-h) / Real.exp (-2 * h)) = h := by
    rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    ring
  have e2 : Real.log (Real.exp (-h) / r₀) = Real.log (1 / r₀) - h := by
    rw [Real.log_div (Real.exp_pos _).ne' hr₀.ne', Real.log_exp, hA]
    ring
  rw [e1, e2] at hbound
  have hre : |(F ((Real.exp (-2 * h) : ℝ) : ℂ)).re -
      (hfScalar K ((Real.exp (-2 * h) : ℝ) : ℂ)).re| ≤
      ‖F ((Real.exp (-2 * h) : ℝ) : ℂ) - hfScalar K ((Real.exp (-2 * h) : ℝ) : ℂ)‖ := by
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have h1 := hfScalarRadial_sub_exp_mem hF hh
  have h2 := hfScalarRadial_sub_exp_mem (hfScalar_mem_class hK) hh
  have h3 := abs_le.1 (hre.trans hbound)
  rw [← hfScalarZeroField_hfScalar hK, hfScalarZeroField, hfScalarZeroField, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **Residuals tending to zero force the physical scalar.** Under the interface, if `F` is
holomorphic on the unit disc and, on a fixed anchor disc `|z| ≤ r₀`, `0 < r₀ < 1/32`, has
witnesses with `η + 2ε` arbitrarily small, then `F = F*_K` on the whole unit disc. -/
theorem hfScalar_eqOn_of_witnesses {K : ℝ} (hK : 0 ≤ K) {R : ℂ → X → X} {c : ℂ → X → ℂ}
    {uStar : ℂ → X} (hI : HfScalarInterface K R c uStar) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ < 1 / 32)
    (hw : ∀ δ : ℝ, 0 < δ → ∃ (v : ℂ → X) (ε η : ℝ),
      (∀ z : ℂ, ‖z‖ ≤ r₀ → ‖v z‖ ≤ 1 / 4) ∧
      (∀ z : ℂ, ‖z‖ ≤ r₀ → ‖v z - R z (v z)‖ ≤ ε) ∧
      (∀ z : ℂ, ‖z‖ ≤ r₀ → ‖F z - c z (v z)‖ ≤ η) ∧ η + 2 * ε < δ) :
    Set.EqOn F (hfScalar K) (ball 0 1) := by
  have heq : ∀ z : ℂ, ‖z‖ ≤ r₀ → F z = hfScalar K z := by
    intro z hz
    have h0 : ‖F z - hfScalar K z‖ ≤ 0 := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨v, ε, η, hv, hε, hη, hlt⟩ := hw δ hδ
      have := hfScalar_anchor_bound hI hr₀' hv hε hη hz
      linarith
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), F z = hfScalar K z :=
    Filter.mem_of_superset (ball_mem_nhds 0 hr₀) fun z hz ↦ heq z (mem_ball_zero_iff.1 hz).le
  exact (hF.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hfScalar_analyticOnNhd hK) (convex_ball 0 1).isPreconnected (mem_ball_self one_pos)
    (hev.filter_mono nhdsWithin_le_nhds).frequently

/-- **Logarithmic boundary modulus, (5.5) of the source with explicit constants.** Under the
interface, for `F` in the class `H` and a witness with `δ = η + 2ε > 0` so small that
`L = log(1/δ) ≥ e`:
`|p_F - ψ(K)| ≤ (log(1/r₀) + 4) · log L / L`
(the choice `h = A log L / L`, `A = log(1/r₀)`, in Corollary 5.3). The constant depends only
on `r₀`, not on `K`. -/
theorem hfScalar_zero_field_log_modulus {K : ℝ} (hK : 0 ≤ K) {R : ℂ → X → X} {c : ℂ → X → ℂ}
    {uStar : ℂ → X} (hI : HfScalarInterface K R c uStar) {F : ℂ → ℂ} (hF : HfScalarClass F)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ < 1 / 32) {v : ℂ → X}
    (hv : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖v z‖ ≤ 1 / 4) {ε η : ℝ}
    (hε : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖v z - R z (v z)‖ ≤ ε)
    (hη : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖F z - c z (v z)‖ ≤ η) (hδ : 0 < η + 2 * ε)
    (hL : Real.exp 1 ≤ Real.log (1 / (η + 2 * ε))) :
    |hfScalarZeroField K F - isoPressure K| ≤
      (Real.log (1 / r₀) + 4) *
        (Real.log (Real.log (1 / (η + 2 * ε))) / Real.log (1 / (η + 2 * ε))) := by
  set δ : ℝ := η + 2 * ε with hδdef
  set L : ℝ := Real.log (1 / δ) with hLdef
  set A : ℝ := Real.log (1 / r₀) with hAdef
  have he : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hL2 : 2 < L := he.trans_le hL
  have hL0 : 0 < L := by linarith
  have hlogL : 1 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos 1) hL
    rwa [Real.log_exp] at this
  have hA1 : 1 < A := by
    have h32 : (32 : ℝ) < 1 / r₀ := by
      rw [lt_div_iff₀ hr₀]
      linarith
    have he3 : Real.exp 1 < 32 := by
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_lt_log (Real.exp_pos 1) (he3.trans h32)
    rwa [Real.log_exp] at this
  have hAlog : 1 ≤ A * Real.log L := one_le_mul_of_one_le_of_one_le hA1.le hlogL
  set h : ℝ := A * Real.log L / L with hhdef
  have hhL : h * L = A * Real.log L := div_mul_cancel₀ _ hL0.ne'
  have hh0 : 0 < h := div_pos (by linarith) hL0
  have hlogL_lt : Real.log L < L / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < L / 2)
    have h2 : Real.log (L / 2) = Real.log L - Real.log 2 := Real.log_div hL0.ne' two_ne_zero
    have h3 := Real.log_two_lt_d9
    linarith
  have hhA : h < A / 2 := by
    rw [hhdef, div_lt_div_iff₀ hL0 two_pos]
    nlinarith
  have hmain := hfScalar_zero_field_bound hK hI hF hr₀ hr₀' hv hε hη hh0 hhA
  have hAh : 0 < A - h := by linarith
  have hα_lo : Real.log L / L ≤ h / (A - h) := by
    have e : Real.log L / L = h / A := by
      rw [hhdef]
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_left hh0.le hAh (by linarith)
  have hα1 : h / (A - h) ≤ 1 := (div_le_one hAh).2 (by linarith)
  have hlogδ : Real.log δ = -L := by
    rw [hLdef, one_div, Real.log_inv, neg_neg]
  have hpow : δ ^ (h / (A - h)) ≤ 1 / L := by
    rw [Real.rpow_def_of_pos hδ, hlogδ]
    have h1 : -L * (h / (A - h)) ≤ -Real.log L := by
      have h2 : L * (Real.log L / L) ≤ L * (h / (A - h)) :=
        mul_le_mul_of_nonneg_left hα_lo hL0.le
      rw [mul_div_cancel₀ _ hL0.ne'] at h2
      linarith
    calc Real.exp (-L * (h / (A - h))) ≤ Real.exp (-Real.log L) := Real.exp_le_exp.2 h1
      _ = 1 / L := by rw [Real.exp_neg, Real.exp_log hL0, one_div]
  have hexp_lt : Real.exp (-h) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hBpos : 0 < -2 * Real.log (1 - Real.exp (-h)) := by
    have := Real.log_neg (by linarith : 0 < 1 - Real.exp (-h))
      (by linarith [Real.exp_pos (-h)])
    linarith
  have hB : -2 * Real.log (1 - Real.exp (-h)) ≤ 4 * Real.log L := by
    have h1h : 0 < 1 + h := by linarith
    have he1 : Real.exp (-h) ≤ (1 + h)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ h1h (by linarith [Real.add_one_le_exp h])
    have hhL1 : 1 ≤ h * L := by rw [hhL]; exact hAlog
    have h6 : L ≤ h * L * (L ^ 2 - 1) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hhL1) (by nlinarith : (0 : ℝ) ≤ L ^ 2 - 1 - L)]
    have h7 : 1 ≤ h * (L ^ 2 - 1) := by
      have : 1 * L ≤ h * (L ^ 2 - 1) * L := by
        calc 1 * L = L := one_mul L
          _ ≤ h * L * (L ^ 2 - 1) := h6
          _ = h * (L ^ 2 - 1) * L := by ring
      exact le_of_mul_le_mul_right this hL0
    have h8 : 1 / L ^ 2 ≤ h / (1 + h) := by
      rw [div_le_div_iff₀ (by positivity) h1h]
      nlinarith
    have h9 : 1 / L ^ 2 ≤ 1 - Real.exp (-h) := by
      have e : h / (1 + h) = 1 - (1 + h)⁻¹ := by
        field_simp
        ring
      rw [e] at h8
      linarith
    have h10 := Real.log_le_log (by positivity : (0 : ℝ) < 1 / L ^ 2) h9
    have e2 : Real.log (1 / L ^ 2) = -(2 * Real.log L) := by
      rw [one_div, Real.log_inv, Real.log_pow]
      norm_num
    rw [e2] at h10
    linarith
  have hBpow : (-2 * Real.log (1 - Real.exp (-h))) ^ (1 - h / (A - h)) ≤ 4 * Real.log L := by
    rcases le_total (-2 * Real.log (1 - Real.exp (-h))) 1 with hB1 | hB1
    · exact (Real.rpow_le_one hBpos.le hB1 (sub_nonneg.2 hα1)).trans (by linarith)
    · have hα0 : 0 ≤ h / (A - h) := div_nonneg hh0.le hAh.le
      have := Real.rpow_le_rpow_of_exponent_le hB1 (by linarith : 1 - h / (A - h) ≤ 1)
      rw [Real.rpow_one] at this
      exact this.trans hB
  have hprod : δ ^ (h / (A - h)) * (-2 * Real.log (1 - Real.exp (-h))) ^ (1 - h / (A - h)) ≤
      1 / L * (4 * Real.log L) :=
    mul_le_mul hpow hBpow (Real.rpow_nonneg hBpos.le _) (by positivity)
  refine hmain.trans ?_
  have e3 : (A + 4) * (Real.log L / L) = h + 1 / L * (4 * Real.log L) := by
    rw [hhdef]
    ring
  rw [e3]
  linarith

end Ising3D
