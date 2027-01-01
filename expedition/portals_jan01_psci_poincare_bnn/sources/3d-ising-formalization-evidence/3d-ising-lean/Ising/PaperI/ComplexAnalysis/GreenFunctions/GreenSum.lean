import Ising.PaperI.ComplexAnalysis.Coverings.SurfMax

/-!
# Stage G1: the fibre-sum identity `Σ_{q ∈ π⁻¹(z)} g(q) = log (R/|z|)` (locked statements)

Repair of `manuscript/ising_obstructions_combined.tex` l.2447-2459. The manuscript forms
`B_R = log (R/|π|) - Σ_i e_i g_R(·, p_i)` with Green functions at all points `p_i` of `π⁻¹(0)` and
then uses the symmetry `g_R(p, p_i) = g_R(p_i, p)` (Green's identity on a bordered surface). Here
the Green function `g` with pole `p` is pushed forward to the disc instead:
`N_g(z) = Σ_{q ∈ π⁻¹(z)} g(q)` (`combRS_fiberSum`) is harmonic on `D_R` off `0` and the finitely
many critical values, bounded near them after subtracting `log (R/|z|)`, and tends to `0` at
`|z| = R`; the plane maximum principle with exceptional points gives `N_g = log (R/|z|)`. At a
fixed small regular `z₀` this yields `log (R/|z₀|) = g(s₀ z₀) + Σ_{other q} g(q)`, which replaces
(eq:greenfiber) without symmetry, without the Green functions with poles `p_i`, and without
ramification indices.

Routes.
* `combRS_fiberSum_harmonicAt`: `combRS_local_sections` writes `N_g` near `z₀` as the finite sum
  `Σ_j g ∘ s j`, harmonic by `combRS_harmonicAt_comp_mharmonic`.
* `combRS_fiberSum_sub_log_bdd`: near `z₁ ≠ 0` the fibre stays in a compact set avoiding `p`
  (properness), where `g` is continuous; near `0` the term of the section through `p` is
  `-log |z| + u(s₀ z)` and the other terms are bounded; at most `d` terms (`finDeg`).
* `combRS_fiberSum_tendsto_boundary`: every fibre point over `z` with `|z| → R` approaches the
  frontier `π⁻¹(|z| = R)` (properness, `combRS_frontier_sublevel`), where `g → 0`; at most `d`
  terms.
* `combRS_fiberSum_eq`: `combRS_harmonic_le_zero_of_finite` applied to `± (N_g - log (R/|z|))` on
  `U = ball 0 R`, `E = {0} ∪ {non-regular values in closedBall 0 R}` (finite by
  `combRS_nonRegular_finite`).

All four statements are proved from the upstream interfaces (`CombRSTools`, `CombRSSurfChart`,
`CombRSSurfMax`) with three small helpers: `combRS_greenSum_abs_finsum_le` (a sum over at most `d`
points of terms bounded by `M` is bounded by `d M`), `combRS_greenSum_harmonicAt_sum` (finite sums
of harmonic functions) and `combRS_greenSum_bound_off` (`g` is bounded on `π⁻¹(closedBall c ε)`
off a neighbourhood of `p`, by properness). For the boundary values the closed map `π` sends the
complement of the open set where `|g| < η` on `S_R` to a closed set missing `ζ`.
-/

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

/-- A finite sum of real numbers over a set with at most `d` elements, each of absolute value at
most `M ≥ 0`, has absolute value at most `d M`. -/
theorem combRS_greenSum_abs_finsum_le {X : Type} {T : Set X} {d : ℕ} (hT : T.encard ≤ d)
    {f : X → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ q ∈ T, |f q| ≤ M) :
    |∑ᶠ q ∈ T, f q| ≤ d * M := by
  have hfin : T.Finite := Set.finite_of_encard_le_coe hT
  have hcard : T.ncard ≤ d := (Set.encard_le_coe_iff_finite_ncard_le.1 hT).2
  rw [finsum_mem_eq_finite_toFinset_sum f hfin]
  calc |∑ q ∈ hfin.toFinset, f q| ≤ ∑ q ∈ hfin.toFinset, |f q| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ hfin.toFinset, M :=
        Finset.sum_le_sum fun q hq ↦ hf q (hfin.mem_toFinset.1 hq)
    _ = hfin.toFinset.card * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ d * M := by
        gcongr
        rw [← Set.ncard_eq_toFinset_card T hfin]
        exact_mod_cast hcard

/-- A finite sum of functions harmonic at `z₀` is harmonic at `z₀`. -/
theorem combRS_greenSum_harmonicAt_sum {k : ℕ} {f : Fin k → ℂ → ℝ} {z₀ : ℂ}
    (hf : ∀ j, InnerProductSpace.HarmonicAt (f j) z₀) :
    InnerProductSpace.HarmonicAt (fun z ↦ ∑ j, f j z) z₀ := by
  have h := Finset.sum_induction (s := Finset.univ) f
    (fun φ ↦ InnerProductSpace.HarmonicAt φ z₀)
    (fun a b ha hb ↦ ha.add hb) (InnerProductSpace.harmonicAt_const 0)
    (fun j _ ↦ hf j)
  convert h using 1
  ext z
  simp [Finset.sum_apply]

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {π : S → ℂ} {p : S}

omit [ConnectedSpace S] in
/-- **The fibre sum of a harmonic function is harmonic at regular values.** -/
theorem combRS_fiberSum_harmonicAt (hπ : combRS_CoverData π p) {R : ℝ} {g : S → ℝ}
    (hg : ∀ q ∈ combRS_sublevel π R, q ≠ p → combRS_MHarmonicAt g q) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) R) (h0 : z₀ ≠ 0) (hreg : combRS_RegularValue π z₀) :
    InnerProductSpace.HarmonicAt (combRS_fiberSum π g) z₀ := by
  obtain ⟨δ, hδ, k, s, hs, hfib⟩ := combRS_local_sections hπ hreg
  have heq : (fun z ↦ ∑ j, (g ∘ s j) z) =ᶠ[𝓝 z₀] combRS_fiberSum π g := by
    filter_upwards [ball_mem_nhds z₀ hδ] with z hz
    obtain ⟨hinj, hrange⟩ := hfib z hz
    simp only [combRS_fiberSum, hrange, Function.comp_apply]
    rw [finsum_mem_range hinj, finsum_eq_sum_of_fintype]
  refine (InnerProductSpace.harmonicAt_congr_nhds heq).1
    (combRS_greenSum_harmonicAt_sum fun j ↦ ?_)
  have hz₀δ : z₀ ∈ ball z₀ δ := mem_ball_self hδ
  have hπs : π (s j z₀) = z₀ := (hs j z₀ hz₀δ).1
  refine combRS_harmonicAt_comp_mharmonic g (s j) z₀ ?_ (hg _ ?_ ?_)
  · filter_upwards [ball_mem_nhds z₀ hδ] with z hz using (hs j z hz).2
  · show π (s j z₀) ∈ ball (0 : ℂ) R
    rw [hπs]
    exact hz₀
  · intro h
    apply h0
    rw [← hπs, h, hπ.over0]

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- A function `g` harmonic on `S_R \ {p}` is bounded on the part of `π⁻¹(closedBall c ε)` outside
an open neighbourhood `W` of `p`, when `closedBall c ε ⊆ ball 0 R` (properness of `π`). -/
theorem combRS_greenSum_bound_off (hπ : combRS_CoverData π p) {R : ℝ} {g : S → ℝ}
    (hg : ∀ q ∈ combRS_sublevel π R, q ≠ p → combRS_MHarmonicAt g q) {c : ℂ} {ε : ℝ}
    (hcε : closedBall c ε ⊆ ball (0 : ℂ) R) {W : Set S} (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q, π q ∈ closedBall c ε → q ∉ W → |g q| ≤ M := by
  have hK : IsCompact (π ⁻¹' closedBall c ε \ W) :=
    (hπ.proper.isCompact_preimage (isCompact_closedBall c ε)).diff hW
  have hcont : ContinuousOn g (π ⁻¹' closedBall c ε \ W) := by
    intro q hq
    refine (combRS_continuousAt_of_mharmonicAt (hg q (hcε hq.1) ?_)).continuousWithinAt
    rintro rfl
    exact hq.2 hpW
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun q hq hqW ↦ ?_⟩
  have h := hC q ⟨hq, hqW⟩
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

omit [T2Space S] [ConnectedSpace S] in
/-- **Boundedness near every point.** For a Green function `g` of `S_R`, the function
`N_g(z) - log (R/|z|)` is bounded on a punctured neighbourhood of every `z₁ ∈ D_R` (including
`z₁ = 0` and the critical values). -/
theorem combRS_fiberSum_sub_log_bdd (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R)
    {g : S → ℝ} {r : ℝ} (hg : combRS_IsGreenFn π p R g r) {z₁ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) R) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] z₁,
      |combRS_fiberSum π g z - (Real.log R - Real.log ‖z‖)| ≤ C := by
  obtain ⟨d, hd⟩ := hπ.finDeg
  obtain ⟨hharm, -, -, u, hu, hur, hgu⟩ := hg
  have hz₁R : ‖z₁‖ < R := mem_ball_zero_iff.1 hz₁
  by_cases h0 : z₁ = 0
  · subst h0
    obtain ⟨δ, hδ, s, hs0, hs, hsopen⟩ :=
      combRS_local_coord π p (Eventually.of_forall fun q ↦ hπ.holo q) hπ.unram
    rw [hπ.over0] at hs0 hs hsopen
    have h1 : ∀ᶠ q in 𝓝 p, |u q - u p| < 1 := by
      filter_upwards [Metric.tendsto_nhds.1 (combRS_continuousAt_of_mharmonicAt hu) 1 one_pos]
        with q hq
      simpa [Real.dist_eq] using hq
    have hP : ∀ᶠ q in 𝓝 p, q ∈ s '' ball 0 δ ∧ |u q| ≤ |r| + 1 ∧
        (q ≠ p → g q = -Real.log ‖π q‖ + u q) := by
      filter_upwards [hsopen.mem_nhds ⟨0, mem_ball_self hδ, hs0⟩, h1,
        eventually_nhdsWithin_iff.1 hgu] with q hq1 hq2 hq3
      refine ⟨hq1, ?_, hq3⟩
      rw [← hur]
      have := abs_sub_abs_le_abs_sub (u q) (u p)
      linarith
    obtain ⟨W, hWP, hWo, hpW⟩ := mem_nhds_iff.1 hP
    obtain ⟨M, hM0, hM⟩ := combRS_greenSum_bound_off hπ hharm (c := 0) (ε := R / 2)
      (closedBall_subset_ball (by linarith)) hWo hpW
    have hsW : ∀ᶠ z in 𝓝 (0 : ℂ), s z ∈ W :=
      (hs 0 (mem_ball_self hδ)).2.continuousAt.preimage_mem_nhds
        (hWo.mem_nhds (by rw [hs0]; exact hpW))
    refine ⟨|r| + 1 + |Real.log R| + d * M, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hsW,
      nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hδ),
      nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (half_pos hR))] with z hz0 hzW hzδ hzR
    have hz0' : z ≠ 0 := hz0
    have hq₀ : π (s z) = z := (hs z hzδ).1
    have hq₀p : s z ≠ p := by
      intro h
      apply hz0'
      rw [← hq₀, h, hπ.over0]
    obtain ⟨-, hub, hgq⟩ := hWP hzW
    have hgq₀ : g (s z) = -Real.log ‖z‖ + u (s z) := by rw [hgq hq₀p, hq₀]
    have hmem : s z ∈ π ⁻¹' {z} := hq₀
    have hfin : (π ⁻¹' {z}).Finite := Set.finite_of_encard_le_coe (hd z)
    have hsplit : combRS_fiberSum π g z =
        g (s z) + ∑ᶠ q ∈ π ⁻¹' {z} \ {s z}, g q := by
      unfold combRS_fiberSum
      conv_lhs => rw [← Set.insert_sdiff_self_of_mem hmem]
      exact finsum_mem_insert g (by simp) (hfin.subset Set.sdiff_subset)
    have hrest : |∑ᶠ q ∈ π ⁻¹' {z} \ {s z}, g q| ≤ d * M := by
      refine combRS_greenSum_abs_finsum_le
        ((Set.encard_le_encard Set.sdiff_subset).trans (hd z)) hM0 ?_
      rintro q ⟨hq, hqne⟩
      have hqz : π q = z := hq
      refine hM q ?_ ?_
      · rw [hqz]
        exact ball_subset_closedBall hzR
      · intro hqW
        obtain ⟨⟨w, hw, hwq⟩, -, -⟩ := hWP hqW
        have hwz : w = z := by rw [← (hs w hw).1, hwq, hqz]
        apply hqne
        rw [← hwq, hwz]
        rfl
    rw [hsplit, hgq₀]
    obtain ⟨hr1, hr2⟩ := abs_le.1 hrest
    obtain ⟨hu1, hu2⟩ := abs_le.1 hub
    have hl1 := neg_abs_le (Real.log R)
    have hl2 := le_abs_self (Real.log R)
    refine abs_le.2 ⟨by linarith, by linarith⟩
  · have hz₁pos : 0 < ‖z₁‖ := norm_pos_iff.2 h0
    set ε : ℝ := min ‖z₁‖ (R - ‖z₁‖) / 2 with hεdef
    have hm : 0 < min ‖z₁‖ (R - ‖z₁‖) := lt_min hz₁pos (by linarith)
    have hε : 0 < ε := half_pos hm
    have hεa : ε < ‖z₁‖ := by
      have := min_le_left ‖z₁‖ (R - ‖z₁‖)
      linarith
    have hεb : ε < R - ‖z₁‖ := by
      have := min_le_right ‖z₁‖ (R - ‖z₁‖)
      linarith
    have hWo : IsOpen (π ⁻¹' closedBall z₁ ε)ᶜ :=
      (isClosed_closedBall.preimage hπ.proper.continuous).isOpen_compl
    have hpW : p ∈ (π ⁻¹' closedBall z₁ ε)ᶜ := by
      intro h
      have h' : dist (π p) z₁ ≤ ε := h
      rw [hπ.over0, dist_zero_left] at h'
      linarith
    have hsub : closedBall z₁ ε ⊆ ball (0 : ℂ) R := by
      intro z hz
      rw [mem_ball_zero_iff]
      have h1 : dist z z₁ ≤ ε := hz
      have h2 := norm_le_norm_add_norm_sub' z z₁
      rw [dist_eq_norm] at h1
      linarith
    obtain ⟨M, hM0, hM⟩ := combRS_greenSum_bound_off hπ hharm hsub hWo hpW
    have hlog : ∀ᶠ z in 𝓝 z₁, |Real.log ‖z‖ - Real.log ‖z₁‖| < 1 := by
      have hc : ContinuousAt (fun z : ℂ ↦ Real.log ‖z‖) z₁ :=
        (Real.continuousAt_log (norm_ne_zero_iff.2 h0)).comp continuous_norm.continuousAt
      filter_upwards [Metric.tendsto_nhds.1 hc 1 one_pos] with z hz
      simpa [Real.dist_eq] using hz
    refine ⟨d * M + |Real.log R| + |Real.log ‖z₁‖| + 1, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hlog, nhdsWithin_le_nhds (ball_mem_nhds z₁ hε)]
      with z hzl hzb
    have hN : |combRS_fiberSum π g z| ≤ d * M := by
      refine combRS_greenSum_abs_finsum_le (hd z) hM0 fun q hq ↦ ?_
      have hqz : π q = z := hq
      have hqK : π q ∈ closedBall z₁ ε := by
        rw [hqz]
        exact ball_subset_closedBall hzb
      exact hM q hqK fun h ↦ h hqK
    obtain ⟨hn1, hn2⟩ := abs_le.1 hN
    obtain ⟨hz1, hz2⟩ := abs_lt.1 hzl
    have hl1 := neg_abs_le (Real.log R)
    have hl2 := le_abs_self (Real.log R)
    have hl3 := neg_abs_le (Real.log ‖z₁‖)
    have hl4 := le_abs_self (Real.log ‖z₁‖)
    refine abs_le.2 ⟨by linarith, by linarith⟩

omit [T2Space S] [ConnectedSpace S] in
/-- **Boundary values.** For a Green function `g` of `S_R`, `N_g(z) → 0` as `z` tends to a point
of the circle `|z| = R` from inside. -/
theorem combRS_fiberSum_tendsto_boundary (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R)
    {g : S → ℝ} {r : ℝ} (hg : combRS_IsGreenFn π p R g r) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) R) :
    Tendsto (combRS_fiberSum π g) (𝓝[ball (0 : ℂ) R] ζ) (𝓝 0) := by
  obtain ⟨d, hd⟩ := hπ.finDeg
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := ε / (d + 1) with hηdef
  have hη : 0 < η := by positivity
  set T : Set S := {q | q ∈ combRS_sublevel π R → |g q| < η} with hTdef
  have hfib : π ⁻¹' {ζ} ⊆ interior T := by
    intro q₀ hq₀
    have hq₀ζ : π q₀ = ζ := hq₀
    have hfr : q₀ ∈ frontier (combRS_sublevel π R) := by
      rw [combRS_frontier_sublevel hπ hR]
      show π q₀ ∈ sphere (0 : ℂ) R
      rw [hq₀ζ]
      exact hζ
    have h2 : ∀ᶠ q in 𝓝[combRS_sublevel π R] q₀, |g q| < η := by
      filter_upwards [Metric.tendsto_nhds.1 (hg.2.2.1 q₀ hfr) η hη] with q hq
      simpa [Real.dist_eq] using hq
    rw [mem_interior_iff_mem_nhds]
    exact eventually_nhdsWithin_iff.1 h2
  have hcl : IsClosed (π '' (interior T)ᶜ) :=
    hπ.proper.isClosedMap _ isOpen_interior.isClosed_compl
  have hζn : ζ ∉ π '' (interior T)ᶜ := by
    rintro ⟨q, hq, hqζ⟩
    exact hq (hfib hqζ)
  have hev : ∀ᶠ z in 𝓝 ζ, z ∉ π '' (interior T)ᶜ := hcl.isOpen_compl.mem_nhds hζn
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with z hz hzb
  rw [Real.dist_eq, sub_zero]
  have hb : |combRS_fiberSum π g z| ≤ d * η := by
    refine combRS_greenSum_abs_finsum_le (hd z) hη.le fun q hq ↦ ?_
    have hqz : π q = z := hq
    have hqT : q ∈ T := interior_subset (by_contra fun h ↦ hz ⟨q, h, hqz⟩)
    refine (hqT ?_).le
    show π q ∈ ball (0 : ℂ) R
    rw [hqz]
    exact hzb
  have hlt : (d : ℝ) * η < ε := by
    rw [hηdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  exact hb.trans_lt hlt

omit [ConnectedSpace S] in
/-- **The fibre-sum identity** (replaces eq:greenfiber, l.2457-2459). For a Green function `g` of
`S_R` with pole `p`, `Σ_{q ∈ π⁻¹(z)} g(q) = log R - log |z|` at every regular value
`0 < |z| < R`. -/
theorem combRS_fiberSum_eq (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R) {g : S → ℝ}
    {r : ℝ} (hg : combRS_IsGreenFn π p R g r) :
    ∀ z ∈ ball (0 : ℂ) R, z ≠ 0 → combRS_RegularValue π z →
      combRS_fiberSum π g z = Real.log R - Real.log ‖z‖ := by
  set E : Set ℂ := {0} ∪ {z : ℂ | z ∈ closedBall (0 : ℂ) R ∧ ¬ combRS_RegularValue π z}
    with hEdef
  have hE : E.Finite := (Set.finite_singleton 0).union (combRS_nonRegular_finite hπ R)
  set v : ℂ → ℝ := fun z ↦ combRS_fiberSum π g z - (Real.log R - Real.log ‖z‖) with hvdef
  have hharm : ∀ z ∈ ball (0 : ℂ) R \ E, InnerProductSpace.HarmonicAt v z := by
    rintro z ⟨hz, hzE⟩
    have hz0 : z ≠ 0 := fun h ↦ hzE (Or.inl h)
    have hreg : combRS_RegularValue π z := by
      by_contra h
      exact hzE (Or.inr ⟨ball_subset_closedBall hz, h⟩)
    have h1 := combRS_fiberSum_harmonicAt hπ hg.1 hz hz0 hreg
    have h2 : InnerProductSpace.HarmonicAt (fun w : ℂ ↦ Real.log R - Real.log ‖w‖) z :=
      (InnerProductSpace.harmonicAt_const _).sub (analyticAt_id.harmonicAt_log_norm hz0)
    exact h1.sub h2
  have hbdd : ∀ e ∈ E ∩ ball (0 : ℂ) R, ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] e, |v z| ≤ C :=
    fun e he ↦ combRS_fiberSum_sub_log_bdd hπ hR hg he.2
  have hlim : ∀ ζ ∈ frontier (ball (0 : ℂ) R), Tendsto v (𝓝[ball (0 : ℂ) R \ E] ζ) (𝓝 0) := by
    intro ζ hζ
    rw [frontier_ball 0 hR.ne'] at hζ
    have h1 := combRS_fiberSum_tendsto_boundary hπ hR hg hζ
    have hζ0 : ζ ≠ 0 := ne_of_mem_sphere hζ hR.ne'
    have h2 : Tendsto (fun z : ℂ ↦ Real.log R - Real.log ‖z‖) (𝓝 ζ) (𝓝 0) := by
      have h0 : Real.log R - Real.log ‖ζ‖ = 0 := by
        rw [mem_sphere_zero_iff_norm.1 hζ, sub_self]
      rw [← h0]
      exact continuousAt_const.sub ((Real.continuousAt_log (norm_ne_zero_iff.2 hζ0)).comp
        continuous_norm.continuousAt)
    have h3 := h1.sub (h2.mono_left nhdsWithin_le_nhds)
    rw [sub_zero] at h3
    exact h3.mono_left (nhdsWithin_mono _ Set.sdiff_subset)
  have hle : ∀ z ∈ ball (0 : ℂ) R \ E, v z ≤ 0 :=
    combRS_harmonic_le_zero_of_finite isOpen_ball isBounded_ball hE hharm
      (fun e he ↦ (hbdd e he).imp fun _ hC ↦ hC.mono fun _ hz ↦ (le_abs_self _).trans hz)
      (fun ζ hζ _ hε ↦ (hlim ζ hζ).eventually (gt_mem_nhds hε))
  have hge : ∀ z ∈ ball (0 : ℂ) R \ E, (-v) z ≤ 0 :=
    combRS_harmonic_le_zero_of_finite isOpen_ball isBounded_ball hE
      (fun z hz ↦ (hharm z hz).neg)
      (fun e he ↦ (hbdd e he).imp fun _ hC ↦ hC.mono fun _ hz ↦ (neg_le_abs _).trans hz)
      (fun ζ hζ _ hε ↦ (neg_zero (G := ℝ) ▸ (hlim ζ hζ).neg).eventually (gt_mem_nhds hε))
  intro z hz hz0 hreg
  have hzE : z ∈ ball (0 : ℂ) R \ E := by
    refine ⟨hz, ?_⟩
    rintro (h | ⟨-, h⟩)
    · exact hz0 h
    · exact h hreg
  have h1 := hle z hzE
  have h2 := hge z hzE
  simp only [Pi.neg_apply, hvdef] at h1 h2
  linarith

end

end Ising3D
