import Ising.PaperI.ComplexAnalysis.Symmetry.Chart

/-!
# Symmetry of the Green function: the two-circle comparison lemma (all statements proved)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:green`, l.2466-2467 (the
symmetry of the Green function; overview in `CombQSMain.lean`).

The engine of the argument. Let `g = g_R(·, b)` be a Green function of `S_R`, `φ = chartAt ℂ b₀`
a chart containing `b`, `c = φ b`, and `0 < ρ₁ < ρ₂` two radii with
`max_{|z - c| = ρ₂} g ≤ θ · min_{|z - c| = ρ₁} g`, `θ < 1` (`combQS_GoodRadii`; such radii exist
because `g = -log |z - c| + O(1)`: `combQS_cmp_goodRadii_exists`).

**Two-circle lemma** (`combQS_two_circle`). Let `F` be harmonic on `S_R` outside the open
coordinate disc `D₁ = {|z - c| < ρ₁}`, with boundary values `0` on `∂S_R`, and let `H` be
harmonic near the closed disc `{|z - c| ≤ ρ₂}` with `F ≤ H + δ` on `|z - c| = ρ₁` and
`H ≤ F + δ` on `|z - c| = ρ₂`. Then `F ≤ 2δ/(1 - θ)` on `S_R \ D₁`.

Proof. Let `M = max (max_{|z - c| = ρ₁} F, 0)` and `m = min_{|z - c| = ρ₁} g > 0`.
1. `F ≤ M` on `W = S_R \ closure D₁` (`combRS_mharmonic_le_of_tendsto`: at `∂S_R` the limit is
   `0 ≤ M`, at the circle `F` is continuous with values `≤ M`).
2. `F ≤ (M/m) g` on `W` (the same principle for `F - (M/m) g`; `g → 0` at `∂S_R`, `g ≥ m` on
   the circle). Hence `F ≤ θ M` on the circle `|z - c| = ρ₂`.
3. `H ≤ θ M + δ` on `|z - c| = ρ₂`, hence on the closed disc (`combQS_plane_le_of_sphere`), in
   particular on `|z - c| = ρ₁`, where `F ≤ H + δ ≤ θ M + 2δ`.
4. So `M ≤ θ M + 2δ` (`δ ≥ 0` covers the case `M = 0`), i.e. `M ≤ 2δ/(1 - θ)`.
The frontier of `W` consists of points of `∂S_R` and of points `φ⁻¹ z`, `|z - c| = ρ₁`: a
point of `closure W ∩ S_R` outside `W` lies in the compact image of the closed disc and not in
the open image of the open disc (which is disjoint from `W`). `combRS_noncompactSpace hπ`
provides the instance needed by the maximum principle.

`combQS_cmp_goodRadii_exists`: by `combQS_chart_form`, `g ∘ φ⁻¹ = -log |z - c| + w` on a
punctured disc with `|w - w(c)| ≤ 1/4`; take `ρ₂` small with `A = -log ρ₂ + w(c) ≥ 0`,
`ρ₁ = ρ₂/e`, `m = A + 3/4`, `θ = (A + 1/4)/(A + 3/4)`.
-/

set_option autoImplicit false

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

section Defs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **Good radii** for the two-circle lemma: `0 < ρ₁ < ρ₂`, the closed coordinate disc of
radius `ρ₂` about `c` (chart at `b₀`) lies in `S_R`, and the positive function `g` satisfies
`g ≤ θ m` on the circle of radius `ρ₂` and `g ≥ m` on the circle of radius `ρ₁`, for some
`m > 0` and the contraction factor `0 ≤ θ < 1`. -/
def combQS_GoodRadii (π : S → ℂ) (R : ℝ) (b₀ : S) (c : ℂ) (g : S → ℝ) (ρ₁ ρ₂ θ : ℝ) : Prop :=
  0 < ρ₁ ∧ ρ₁ < ρ₂ ∧ 0 ≤ θ ∧ θ < 1 ∧ combQS_Disc π R b₀ c ρ₂ ∧
    ∃ m : ℝ, 0 < m ∧ (∀ z ∈ sphere c ρ₁, m ≤ g ((chartAt ℂ b₀).symm z)) ∧
      ∀ z ∈ sphere c ρ₂, g ((chartAt ℂ b₀).symm z) ≤ θ * m

end Defs

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {π : S → ℂ} {p : S}

/-- **Maximum principle outside a coordinate disc.** Let the closed coordinate disc of radius `ρ`
about `c` (chart `φ = chartAt ℂ b₀`) lie in `S_R`, and let `u` be harmonic on `S_R` outside the
open coordinate disc, with boundary values `0` at `∂S_R` and `u ∘ φ⁻¹ ≤ M` on the circle
`|z - c| = ρ`, where `M ≥ 0`. Then `u ≤ M` on `S_R` outside the open coordinate disc. -/
theorem combQS_cmp_max (hπ : combRS_CoverData π p) {R : ℝ} {b₀ : S} {c : ℂ} {ρ : ℝ}
    (hD : combQS_Disc π R b₀ c ρ) {u : S → ℝ}
    (hu : ∀ x ∈ combRS_sublevel π R,
      x ∉ (chartAt ℂ b₀).symm '' ball c ρ → combRS_MHarmonicAt u x)
    (hub : ∀ x ∈ frontier (combRS_sublevel π R),
      Tendsto u (𝓝[combRS_sublevel π R] x) (𝓝 0))
    {M : ℝ} (hM : 0 ≤ M) (hs : ∀ z ∈ sphere c ρ, u ((chartAt ℂ b₀).symm z) ≤ M) :
    ∀ x ∈ combRS_sublevel π R, x ∉ (chartAt ℂ b₀).symm '' ball c ρ → u x ≤ M := by
  have := combRS_noncompactSpace hπ
  set φ := chartAt ℂ b₀ with hφ
  have hUo : IsOpen (combRS_sublevel π R) := isOpen_ball.preimage hπ.holo.continuous
  have hUc := combRS_isCompact_closure_sublevel hπ R
  have hKcl : IsClosed (φ.symm '' closedBall c ρ) :=
    ((isCompact_closedBall c ρ).image_of_continuousOn (φ.continuousOn_symm.mono hD.1)).isClosed
  have hDo : IsOpen (φ.symm '' ball c ρ) :=
    φ.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans hD.1)
  have hDK : φ.symm '' ball c ρ ⊆ φ.symm '' closedBall c ρ := Set.image_mono ball_subset_closedBall
  -- a point of the closed image outside the open image lies over the circle
  have hsph : ∀ z ∈ closedBall c ρ, φ.symm z ∉ φ.symm '' ball c ρ → z ∈ sphere c ρ := by
    intro z hz hzD
    rw [mem_sphere]
    rw [mem_closedBall] at hz
    exact le_antisymm hz (not_lt.1 fun hlt ↦ hzD ⟨z, mem_ball.2 hlt, rfl⟩)
  have hWo : IsOpen (combRS_sublevel π R \ φ.symm '' closedBall c ρ) := hUo.sdiff hKcl
  have hWc : IsCompact (closure (combRS_sublevel π R \ φ.symm '' closedBall c ρ)) :=
    hUc.of_isClosed_subset isClosed_closure (closure_mono Set.sdiff_subset)
  have hWle : ∀ x ∈ combRS_sublevel π R \ φ.symm '' closedBall c ρ, u x ≤ M := by
    refine combRS_mharmonic_le_of_tendsto hWo hWc
      (fun x hx ↦ hu x hx.1 fun h ↦ hx.2 (hDK h)) ?_
    intro x hx ε hε
    rw [hWo.frontier_eq] at hx
    obtain ⟨hxcl, hxW⟩ := hx
    by_cases hxU : x ∈ combRS_sublevel π R
    · have hxK : x ∈ φ.symm '' closedBall c ρ := by
        by_contra h
        exact hxW ⟨hxU, h⟩
      have hxD : x ∉ φ.symm '' ball c ρ := by
        intro hxD
        obtain ⟨y, hyD, hyW⟩ := _root_.mem_closure_iff.1 hxcl _ hDo hxD
        exact hyW.2 (hDK hyD)
      obtain ⟨z, hz, rfl⟩ := hxK
      have hle := hs z (hsph z hz hxD)
      exact nhdsWithin_le_nhds ((combRS_continuousAt_of_mharmonicAt (hu _ hxU hxD)).eventually
        (gt_mem_nhds (by linarith)))
    · have hxfr : x ∈ frontier (combRS_sublevel π R) := by
        rw [hUo.frontier_eq]
        exact ⟨closure_mono Set.sdiff_subset hxcl, hxU⟩
      exact nhdsWithin_mono x Set.sdiff_subset
        ((hub x hxfr).eventually (gt_mem_nhds (by linarith)))
  intro x hxU hxD
  by_cases hxK : x ∈ φ.symm '' closedBall c ρ
  · obtain ⟨z, hz, rfl⟩ := hxK
    exact hs z (hsph z hz hxD)
  · exact hWle x ⟨hxU, hxK⟩

omit [T2Space S] [ConnectedSpace S] in
/-- **Good radii exist** and can be taken arbitrarily small: for a Green function `g` of `S_R`
with pole `b ∈ S_R` in the domain of the chart at `b₀` and every neighbourhood `N` of `b` there
are good radii `ρ₁ < ρ₂` about `chartAt ℂ b₀ b` whose closed coordinate disc of radius `ρ₂`
is mapped into `N`. -/
theorem combQS_cmp_goodRadii_exists (hπ : combRS_CoverData π p) {R : ℝ} {b₀ b : S}
    (hb : b ∈ (chartAt ℂ b₀).source) (hbU : b ∈ combRS_sublevel π R) {g : S → ℝ}
    (hg : combQX_IsGreenAt π R b g) {N : Set S} (hN : N ∈ 𝓝 b) :
    ∃ ρ₁ ρ₂ θ : ℝ, combQS_GoodRadii π R b₀ (chartAt ℂ b₀ b) g ρ₁ ρ₂ θ ∧
      (chartAt ℂ b₀).symm '' closedBall (chartAt ℂ b₀ b) ρ₂ ⊆ N := by
  obtain ⟨w, hw, hgw⟩ := combQS_chart_form hb hg
  set φ := chartAt ℂ b₀ with hφ
  set c := φ b with hc
  have hUo : IsOpen (combRS_sublevel π R) := isOpen_ball.preimage hπ.holo.continuous
  have hsymm : Tendsto φ.symm (𝓝 c) (𝓝 b) := φ.tendsto_symm hb
  have hwc : ContinuousAt w c := hw.1.continuousAt
  have hev : ∀ᶠ z in 𝓝 c, z ∈ φ.target ∧ φ.symm z ∈ combRS_sublevel π R ∧ φ.symm z ∈ N ∧
      |w z - w c| < 1 / 4 ∧ (z ≠ c → g (φ.symm z) = -Real.log ‖z - c‖ + w z) := by
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hb),
      hsymm.eventually (hUo.mem_nhds hbU), hsymm.eventually hN,
      Metric.tendsto_nhds.1 hwc.tendsto (1 / 4) (by norm_num),
      eventually_nhdsWithin_iff.1 hgw] with z h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, by rwa [Real.dist_eq] at h4, h5⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  -- the radii
  set ρ₂ := min (r₀ / 2) (Real.exp (w c)) with hρ₂def
  have hρ₂ : 0 < ρ₂ := lt_min (half_pos hr₀) (Real.exp_pos _)
  have hρ₂r : ρ₂ < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hlog : Real.log ρ₂ ≤ w c := by
    have h := Real.log_le_log hρ₂ (min_le_right (r₀ / 2) (Real.exp (w c)))
    rwa [Real.log_exp] at h
  have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hρ₁ : 0 < ρ₂ * Real.exp (-1) := mul_pos hρ₂ (Real.exp_pos _)
  have hρ₁₂ : ρ₂ * Real.exp (-1) < ρ₂ := by nlinarith
  have hlog1 : Real.log (ρ₂ * Real.exp (-1)) = Real.log ρ₂ - 1 := by
    rw [Real.log_mul hρ₂.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hA0 : 0 ≤ -Real.log ρ₂ + w c := by linarith
  have hne : ∀ {z : ℂ} {ρ : ℝ}, 0 < ρ → dist z c = ρ → z ≠ c := by
    intro z ρ hρ hz h
    rw [h, dist_self] at hz
    linarith
  refine ⟨ρ₂ * Real.exp (-1), ρ₂, (-Real.log ρ₂ + w c + 1 / 4) / (-Real.log ρ₂ + w c + 3 / 4),
    ⟨hρ₁, hρ₁₂, by positivity, ?_, ⟨?_, ?_⟩, -Real.log ρ₂ + w c + 3 / 4, by positivity, ?_, ?_⟩,
    ?_⟩
  · rw [div_lt_one (by positivity)]
    linarith
  · intro z hz
    exact (hball ((mem_closedBall.1 hz).trans_lt hρ₂r)).1
  · rintro _ ⟨z, hz, rfl⟩
    exact (hball ((mem_closedBall.1 hz).trans_lt hρ₂r)).2.1
  · intro z hz
    have hzd : dist z c = ρ₂ * Real.exp (-1) := mem_sphere.1 hz
    obtain ⟨-, -, -, h4, h5⟩ := hball (show dist z c < r₀ by rw [hzd]; linarith)
    rw [h5 (hne hρ₁ hzd), ← dist_eq_norm, hzd, hlog1]
    have h6 := abs_lt.1 h4
    linarith
  · intro z hz
    have hzd : dist z c = ρ₂ := mem_sphere.1 hz
    obtain ⟨-, -, -, h4, h5⟩ := hball (show dist z c < r₀ by rw [hzd]; exact hρ₂r)
    rw [h5 (hne hρ₂ hzd), ← dist_eq_norm, hzd, div_mul_cancel₀ _ (by positivity)]
    have h6 := abs_lt.1 h4
    linarith
  · rintro _ ⟨z, hz, rfl⟩
    exact (hball ((mem_closedBall.1 hz).trans_lt hρ₂r)).2.2.1

/-- **The two-circle comparison lemma.** Let `g` be a Green function of `S_R` with pole `b`,
`c = chartAt ℂ b₀ b`, and `ρ₁ < ρ₂` good radii with contraction factor `θ`. If `F` is harmonic
on `S_R` outside the open coordinate disc of radius `ρ₁`, tends to `0` at `∂S_R`, and `H` is
harmonic near the closed coordinate disc of radius `ρ₂` with `F ≤ H + δ` on the circle of
radius `ρ₁` and `H ≤ F + δ` on the circle of radius `ρ₂` (`δ ≥ 0`), then
`F ≤ 2δ/(1 - θ)` on `S_R` outside the open coordinate disc of radius `ρ₁`. -/
theorem combQS_two_circle (hπ : combRS_CoverData π p) {R : ℝ} {b₀ b : S}
    (hb : b ∈ (chartAt ℂ b₀).source) {g : S → ℝ} (hg : combQX_IsGreenAt π R b g)
    {ρ₁ ρ₂ θ : ℝ} (hrad : combQS_GoodRadii π R b₀ (chartAt ℂ b₀ b) g ρ₁ ρ₂ θ) {F : S → ℝ}
    (hF : ∀ x ∈ combRS_sublevel π R,
      x ∉ (chartAt ℂ b₀).symm '' ball (chartAt ℂ b₀ b) ρ₁ → combRS_MHarmonicAt F x)
    (hFb : ∀ x ∈ frontier (combRS_sublevel π R),
      Tendsto F (𝓝[combRS_sublevel π R] x) (𝓝 0))
    {H : ℂ → ℝ} (hH : InnerProductSpace.HarmonicOnNhd H (closedBall (chartAt ℂ b₀ b) ρ₂))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h₁ : ∀ z ∈ sphere (chartAt ℂ b₀ b) ρ₁, F ((chartAt ℂ b₀).symm z) ≤ H z + δ)
    (h₂ : ∀ z ∈ sphere (chartAt ℂ b₀ b) ρ₂, H z ≤ F ((chartAt ℂ b₀).symm z) + δ) :
    ∀ x ∈ combRS_sublevel π R,
      x ∉ (chartAt ℂ b₀).symm '' ball (chartAt ℂ b₀ b) ρ₁ → F x ≤ 2 * δ / (1 - θ) := by
  set φ := chartAt ℂ b₀ with hφ
  set c := φ b with hc
  obtain ⟨hρ₁, hρ₁₂, hθ0, hθ1, hD, m, hm, hm1, hm2⟩ := hrad
  have hρ₂ : 0 < ρ₂ := hρ₁.trans hρ₁₂
  have hcb : closedBall c ρ₁ ⊆ closedBall c ρ₂ := closedBall_subset_closedBall hρ₁₂.le
  have hD1 : combQS_Disc π R b₀ c ρ₁ := ⟨hcb.trans hD.1, (Set.image_mono hcb).trans hD.2⟩
  -- points of the closed disc of radius `ρ₂` outside the open disc of radius `ρ₁`
  have hout : ∀ z ∈ closedBall c ρ₂, z ∉ ball c ρ₁ → φ.symm z ∉ φ.symm '' ball c ρ₁ := by
    rintro z hz hzb ⟨y, hy, heq⟩
    have hyz : y = z := by
      rw [← φ.right_inv (hD.1 (hcb (ball_subset_closedBall hy))), heq, φ.right_inv (hD.1 hz)]
    exact hzb (hyz ▸ hy)
  have hbD : b ∈ φ.symm '' ball c ρ₁ := ⟨c, mem_ball_self hρ₁, φ.left_inv hb⟩
  have hgh : ∀ x ∈ combRS_sublevel π R, x ∉ φ.symm '' ball c ρ₁ → combRS_MHarmonicAt g x :=
    fun x hx hxD ↦ hg.1 x hx fun h ↦ hxD (h ▸ hbD)
  have hs : ∀ ρ : ℝ, ρ₁ ≤ ρ → ρ ≤ ρ₂ → ∀ z ∈ sphere c ρ,
      φ.symm z ∈ combRS_sublevel π R ∧ φ.symm z ∉ φ.symm '' ball c ρ₁ := by
    intro ρ h1 h2 z hz
    have hzc : z ∈ closedBall c ρ₂ := closedBall_subset_closedBall h2 (sphere_subset_closedBall hz)
    refine ⟨hD.2 ⟨z, hzc, rfl⟩, hout z hzc fun h ↦ ?_⟩
    rw [mem_sphere] at hz
    rw [mem_ball] at h
    linarith
  -- the maximum of `F` on the inner circle
  have hFc : ContinuousOn (fun z ↦ F (φ.symm z)) (sphere c ρ₁) := by
    intro z hz
    obtain ⟨hx, hxD⟩ := hs ρ₁ le_rfl hρ₁₂.le z hz
    exact (ContinuousAt.comp (f := φ.symm) (combRS_continuousAt_of_mharmonicAt (hF _ hx hxD))
      (φ.continuousAt_symm (hD.1 (hcb (sphere_subset_closedBall hz))))).continuousWithinAt
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_sphere c ρ₁).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 hρ₁.le) hFc
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = max (F (φ.symm z₀)) 0 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hMdef ▸ le_max_right _ _
  have hFM : ∀ z ∈ sphere c ρ₁, F (φ.symm z) ≤ M :=
    fun z hz ↦ (hmax hz).trans (hMdef ▸ le_max_left _ _)
  -- step 1: `F ≤ M` outside the open disc
  have step1 := combQS_cmp_max hπ hD1 hF hFb hM0 hFM
  -- step 2: `F ≤ (M / m) g` outside the open disc
  have step2 : ∀ x ∈ combRS_sublevel π R, x ∉ φ.symm '' ball c ρ₁ →
      F x - M / m * g x ≤ 0 := by
    refine combQS_cmp_max hπ hD1 (u := fun x ↦ F x - M / m * g x)
      (fun x hx hxD ↦ combRS_mharmonicAt_sub (hF x hx hxD)
        (combRS_mharmonicAt_const_mul _ (hgh x hx hxD))) (fun x hx ↦ ?_) le_rfl fun z hz ↦ ?_
    · have h := (hFb x hx).sub ((hg.2.2.1 x hx).const_mul (M / m))
      simpa using h
    · have h1 := hFM z hz
      have h3 : M / m * m ≤ M / m * g (φ.symm z) :=
        mul_le_mul_of_nonneg_left (hm1 z hz) (by positivity)
      rw [div_mul_cancel₀ _ hm.ne'] at h3
      show F (φ.symm z) - M / m * g (φ.symm z) ≤ 0
      linarith
  have hF2 : ∀ z ∈ sphere c ρ₂, F (φ.symm z) ≤ θ * M := by
    intro z hz
    obtain ⟨hx, hxD⟩ := hs ρ₂ hρ₁₂.le le_rfl z hz
    have h1 := step2 _ hx hxD
    have h3 : M / m * g (φ.symm z) ≤ M / m * (θ * m) :=
      mul_le_mul_of_nonneg_left (hm2 z hz) (by positivity)
    have h4 : M / m * (θ * m) = θ * M := by
      field_simp
    linarith
  -- step 3: `H ≤ θ M + δ` on the closed disc of radius `ρ₂`
  have hH2 : ∀ z ∈ closedBall c ρ₂, H z ≤ θ * M + δ :=
    combQS_plane_le_of_sphere hρ₂ hH fun z hz ↦ by linarith [h₂ z hz, hF2 z hz]
  -- step 4: `M ≤ θ M + 2δ`
  have hMle : M ≤ θ * M + 2 * δ := by
    have h3 := h₁ z₀ hz₀
    have h4 := hH2 z₀ (hcb (sphere_subset_closedBall hz₀))
    have h5 : 0 ≤ θ * M := mul_nonneg hθ0 hM0
    calc M = max (F (φ.symm z₀)) 0 := hMdef
      _ ≤ θ * M + 2 * δ := max_le (by linarith) (by linarith)
  have hMb : M ≤ 2 * δ / (1 - θ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  intro x hx hxD
  exact (step1 x hx hxD).trans hMb

end

end Ising3D
