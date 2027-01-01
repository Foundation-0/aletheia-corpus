import Ising.PaperI.ComplexAnalysis.GreenFunctions.Definitions

/-!
# `B_R ≡ 0` and eq. `eq:greenfiber` (audit GNp2)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:green`, l.2447-2459. With
`π⁻¹(0) = {p₀ = p, p₁, …, p_l}`, `e_i = ord_{p_i} π`, `e₀ = 1`, and `g_R(·, p_i)` the Green
function of `S_R` with pole `p_i`:

`B_R(q) = log (R/|π(q)|) - Σ_{i=0}^{l} e_i g_R(q, p_i)` is harmonic on `S_R` with boundary
values `0`, hence `B_R ≡ 0`; extracting the regular part at `p`,
`log R = r_R + Σ_{i=1}^{l} e_i g_R(p, p_i)` (eq. `eq:greenfiber`).

Formal setting: `G q₀ = g_R(·, q₀)` for the points `q₀` of the fibre `π⁻¹(0)`
(`combQX_IsGreenAt π R q₀ (G q₀)` for `q₀ ≠ p`, and `combRS_IsGreenFn π p R (G p) r` at `p`,
which records the regular part `r = r_R` in the coordinate `z = π`); the sums over the fibre
are `finsum`s over the finite set `π⁻¹(0)`; `e_i = combQX_ramIdx π p_i`.

All statements are proved here:
* `combQX_ramIdx_base`: `e₀ = ord_p π = 1`;
* `combQX_green_BR_eq_zero`: `B_R ≡ 0` on `S_R` off the fibre;
* `combQX_greenfiber`: eq. `eq:greenfiber`.

Helpers (`combQX_gf_*`): finite sums over the fibre (`_mharmonicAt_finsum`, `_finsum_split`,
`_finsum_nonneg`, `_tendsto_finsum`); the local form `log ‖π - π q₀‖ = e log ‖t‖ + H`
(`_log_norm_local`); the cancellation of the logarithmic poles and `G q₀ → +∞` at the fibre
points (`_tendsto_atTop`, `_fibre`); the maximum principle with finitely many exceptional points
(`_le_zero`).

No symmetry of the Green function is used: `G q₀ p` is the value AT `p` of the Green function
with pole `q₀`, as in the manuscript's `g_R(p, p_i)`. The existence of the functions `G q₀`
is `combQX_green_exists_at` (`CombQXGreenExist.lean`); the version of eq. `eq:greenfiber` with
the values `g_R(p_i, p)` of the Green function with pole `p` is `combQX_greenfiber_sym`
(`CombQXGreenSym.lean`).

## Proof route (one prover job, 350-500 lines)

0. (done) `combQX_ramIdx_base`: `dπ_p ≠ 0` gives `deriv (π ∘ chart⁻¹) ≠ 0` at
   `chartAt ℂ p p` (`combRS_surfMax_mfderiv_eq_zero_iff`), and
   `AnalyticAt.analyticOrderAt_sub_eq_one_of_deriv_ne_zero`
   (`Mathlib/Analysis/Analytic/Order.lean`; analyticity: `combRS_surfMax_analyticAt_chart`).
1. *Local form at a fibre point `q₀`*, chart coordinate `z`, `z₀ = chartAt ℂ q₀ q₀`,
   `e = combQX_ramIdx π q₀`: `π ∘ chart⁻¹ = (z - z₀)^e φ(z)` near `z₀` with `φ` analytic,
   `φ(z₀) ≠ 0` (the order is finite because `π` is not locally constant,
   `combRS_surfMax_not_eventually_const`). Hence near `q₀`, `q ≠ q₀`:
   `log ‖π q‖ = e · log ‖chart q - z₀‖ + log ‖φ (chart q)‖`, the last term harmonic at `q₀`
   (`combRS_mharmonicAt_log_norm` / `combRS_surfChart_harmonicAt_comp_analyticAt`).
2. *`B_R` near the fibre.* With `G q₀ = -log ‖chart - z₀‖ + u` near `q₀`
   (`combQX_IsGreenAt`; at `p` use `combRS_IsGreenFn`, coordinate `π`, `e₀ = 1`),
   `log R - log ‖π‖ - e (G q₀)` is harmonic near `q₀`, hence bounded near `q₀`; the other
   terms `e₁ (G q₁)`, `q₁ ≠ q₀`, are harmonic at `q₀`. So `B_R` is bounded near every fibre
   point, harmonic on `W = S_R \ π⁻¹(0)` (`combRS_mharmonicAt_sub`, `_const_mul`, finite sums),
   and tends to `0` at the frontier of `S_R` (`combRS_frontier_sublevel`, continuity of `π`,
   boundary values of the `G q₀`).
3. *Maximum principle with finitely many exceptional points.* For `ε > 0` apply
   `combRS_mharmonic_le_of_tendsto` (with `combRS_noncompactSpace`) to
   `B_R - ε Σ_{q₀} G q₀` on `W` (open, compact closure, frontier `⊆ ∂S_R ∪ π⁻¹(0)`): at
   `∂S_R` the limit is `0`, at a fibre point `B_R` is bounded and `-ε G q₀ → -∞`. Hence
   `B_R ≤ ε Σ G q₀` on `W`; `ε → 0` gives `B_R ≤ 0`. The same for `-B_R`.
4. *Regular part at `p`.* Near `p`, `q ≠ p`: `G p q = -log ‖π q‖ + u q`, `u p = r`
   (`combRS_IsGreenFn`), and `π q ≠ 0` (`combRS_greenSchwarz_proj_ne`), so
   `0 = B_R q = log R - u q - Σ_{q₀ ≠ p} e_{q₀} G q₀ q`. Let `q → p` along `𝓝[≠] p`
   (`combRS_greenSchwarz_neBot`); `u` and the `G q₀` are continuous at `p`
   (`combRS_continuousAt_of_mharmonicAt`; `p ∈ S_R`, `p ≠ q₀`).
Pitfalls: the fibre `π ⁻¹' {0}` is finite (`hπ.finDeg`, `Set.encard`), convert the `finsum`s
with `finsum_mem_eq_finite_toFinset_sum`; if `S_R` is not connected the hypotheses on `G` are
contradictory, no case distinction is needed since the argument works on any `S_R`.
-/

set_option autoImplicit false

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {π : S → ℂ} {p : S}

omit [T2Space S] [ConnectedSpace S] in
/-- **`e₀ = 1`** (l.2443): the ramification index of `π` at the unramified point `p`. -/
theorem combQX_ramIdx_base (hπ : combRS_CoverData π p) : combQX_ramIdx π p = 1 := by
  have hz₀ : chartAt ℂ p p ∈ (chartAt ℂ p).target :=
    (chartAt ℂ p).map_source (mem_chart_source ℂ p)
  have han : AnalyticAt ℂ (π ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) :=
    combRS_surfMax_analyticAt_chart hπ.holo p hz₀
  have hval : (π ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) = π p := by
    rw [Function.comp_apply, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
  have hd : deriv (π ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0 := fun h0 ↦
    hπ.unram ((combRS_surfMax_mfderiv_eq_zero_iff hπ.holo p p (mem_chart_source ℂ p)).mpr h0)
  have h1 := han.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd
  rw [hval] at h1
  have h2 : (fun z ↦ π ((chartAt ℂ p).symm z) - π p) =
      fun z ↦ (π ∘ (chartAt ℂ p).symm) z - π p := rfl
  rw [combQX_ramIdx, analyticOrderNatAt, h2, h1]
  rfl

/-! ## Finite sums over the fibre -/

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- A finite sum over a set of functions harmonic at `q` is harmonic at `q`. -/
theorem combQX_gf_mharmonicAt_finsum {ι : Type} {T : Set ι} (hT : T.Finite)
    {f : ι → S → ℝ} {q : S} (hf : ∀ i ∈ T, combRS_MHarmonicAt (f i) q) :
    combRS_MHarmonicAt (fun x ↦ ∑ᶠ i ∈ T, f i x) q := by
  classical
  have heq : (fun x ↦ ∑ᶠ i ∈ T, f i x) = fun x ↦ ∑ i ∈ hT.toFinset, f i x := by
    funext x
    exact finsum_mem_eq_finite_toFinset_sum _ hT
  rw [heq]
  have key : ∀ s : Finset ι, (∀ i ∈ s, combRS_MHarmonicAt (f i) q) →
      combRS_MHarmonicAt (fun x ↦ ∑ i ∈ s, f i x) q := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simpa using combRS_mharmonicAt_const (0 : ℝ) q
    | insert a s ha ih =>
      intro h
      have h1 := combRS_mharmonicAt_add (h a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
      simpa [Finset.sum_insert ha] using h1
  exact key _ fun i hi ↦ hf i (hT.mem_toFinset.1 hi)

/-- Splitting one term off a finite sum over a set: `Σ_{i ∈ T} f i = f a + Σ_{i ∈ T \ {a}} f i`
for `a ∈ T`. -/
theorem combQX_gf_finsum_split {ι : Type} {T : Set ι} (hT : T.Finite) {a : ι} (ha : a ∈ T)
    (f : ι → ℝ) : ∑ᶠ i ∈ T, f i = f a + ∑ᶠ i ∈ T \ {a}, f i := by
  conv_lhs => rw [← Set.insert_sdiff_self_of_mem ha]
  exact finsum_mem_insert f (by simp) (hT.subset Set.sdiff_subset)

/-- A finite sum over a set of nonnegative terms is nonnegative. -/
theorem combQX_gf_finsum_nonneg {ι : Type} {T : Set ι} {f : ι → ℝ}
    (hf : ∀ i ∈ T, 0 ≤ f i) : 0 ≤ ∑ᶠ i ∈ T, f i :=
  finsum_nonneg fun i ↦ finsum_nonneg fun hi ↦ hf i hi

/-- Limits pass through finite sums over a set. -/
theorem combQX_gf_tendsto_finsum {α ι : Type} {l : Filter α} {T : Set ι} (hT : T.Finite)
    {f : ι → α → ℝ} {c : ι → ℝ} (hf : ∀ i ∈ T, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun y ↦ ∑ᶠ i ∈ T, f i y) l (𝓝 (∑ᶠ i ∈ T, c i)) := by
  simp_rw [finsum_mem_eq_finite_toFinset_sum _ hT]
  exact tendsto_finsetSum _ fun i hi ↦ hf i (hT.mem_toFinset.1 hi)

/-! ## Local analysis at the fibre points -/

/-- If `h → 0` with `h ≠ 0` along `𝓝[≠] x` and `u` is continuous at `x`, then
`g = -log ‖h‖ + u → +∞` along `𝓝[≠] x`. -/
theorem combQX_gf_tendsto_atTop {X : Type} [TopologicalSpace X] {x : X} {h : X → ℂ}
    {u g : X → ℝ} (hh : Tendsto h (𝓝[≠] x) (𝓝 0)) (hh0 : ∀ᶠ y in 𝓝[≠] x, h y ≠ 0)
    (hu : ContinuousAt u x) (hg : ∀ᶠ y in 𝓝[≠] x, g y = -Real.log ‖h y‖ + u y) :
    Tendsto g (𝓝[≠] x) atTop := by
  have h1 : Tendsto (fun y ↦ ‖h y‖) (𝓝[≠] x) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hh0.mono fun y hy ↦ norm_pos_iff.2 hy⟩
    simpa using hh.norm
  have h2 := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  have h3 := h2.atTop_add (hu.tendsto.mono_left nhdsWithin_le_nhds)
  refine h3.congr' ?_
  filter_upwards [hg] with y hy
  rw [hy]
  rfl

omit [T2Space S] [ConnectedSpace S] in
/-- **Local form at a point `q₀`** (step 1): with `e = ord_{q₀} π` and `z₀ = chartAt ℂ q₀ q₀`,
near `q₀`, off `q₀`, `log ‖π - π q₀‖ = e log ‖chart - z₀‖ + H` with `H` continuous at `q₀`
(`π ∘ chart⁻¹ - π q₀ = (z - z₀)ᵉ φ` with `φ(z₀) ≠ 0`; the order is finite because `π` is not
locally constant). -/
theorem combQX_gf_log_norm_local (hπ : combRS_CoverData π p) (q₀ : S) :
    ∃ H : S → ℝ, ContinuousAt H q₀ ∧ ∀ᶠ q in 𝓝[≠] q₀,
      Real.log ‖π q - π q₀‖ =
        (combQX_ramIdx π q₀ : ℝ) * Real.log ‖chartAt ℂ q₀ q - chartAt ℂ q₀ q₀‖ + H q := by
  have hq₀ : q₀ ∈ (chartAt ℂ q₀).source := mem_chart_source ℂ q₀
  have han : AnalyticAt ℂ (fun z ↦ π ((chartAt ℂ q₀).symm z) - π q₀) (chartAt ℂ q₀ q₀) :=
    (combRS_surfMax_analyticAt_chart hπ.holo q₀ (mem_chart_target ℂ q₀)).sub analyticAt_const
  have hne : analyticOrderAt (fun z ↦ π ((chartAt ℂ q₀).symm z) - π q₀)
      (chartAt ℂ q₀ q₀) ≠ ⊤ := by
    intro htop
    apply combRS_surfMax_not_eventually_const hπ q₀
    refine combRS_surfMax_eventually_of_chart (f := π) (P := fun w ↦ w = π q₀) ?_
    exact (analyticOrderAt_eq_top.1 htop).mono fun z hz ↦ sub_eq_zero.1 hz
  obtain ⟨g, hg, hg0, hfg⟩ := han.analyticOrderAt_ne_top.1 hne
  have hec : Tendsto (chartAt ℂ q₀) (𝓝 q₀) (𝓝 (chartAt ℂ q₀ q₀)) :=
    (chartAt ℂ q₀).continuousAt hq₀
  refine ⟨fun q ↦ Real.log ‖g (chartAt ℂ q₀ q)‖, ?_, ?_⟩
  · exact ((hg.continuousAt.comp hec).norm).log (norm_ne_zero_iff.2 hg0)
  · have hgne : ∀ᶠ q in 𝓝 q₀, g (chartAt ℂ q₀ q) ≠ 0 :=
      hec.eventually (hg.continuousAt.eventually_ne hg0)
    filter_upwards [nhdsWithin_le_nhds (hec.eventually hfg), nhdsWithin_le_nhds hgne,
      nhdsWithin_le_nhds ((chartAt ℂ q₀).open_source.mem_nhds hq₀), self_mem_nhdsWithin]
      with q h1 h2 h3 h4
    have hz : chartAt ℂ q₀ q - chartAt ℂ q₀ q₀ ≠ 0 :=
      sub_ne_zero.2 fun h ↦ h4 ((chartAt ℂ q₀).injOn h3 hq₀ h)
    have hπq : π q - π q₀ = (chartAt ℂ q₀ q - chartAt ℂ q₀ q₀) ^ combQX_ramIdx π q₀ *
        g (chartAt ℂ q₀ q) := by
      have h5 := h1
      simp only [(chartAt ℂ q₀).left_inv h3, smul_eq_mul] at h5
      exact h5
    rw [hπq, norm_mul, norm_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.2 hz))
      (norm_ne_zero_iff.2 h2), Real.log_pow]

omit [T2Space S] [ConnectedSpace S] in
/-- **The Green functions at the fibre points** (step 2): for `q₀ ∈ π⁻¹(0)`, `G q₀` is harmonic
and positive on `S_R \ {q₀}` and tends to `0` at `∂S_R`; near `q₀`, off `q₀`,
`log |π| + e_{q₀} G q₀` agrees with a function continuous at `q₀` (the logarithmic poles
cancel); and `G q₀ → +∞` at `q₀`. -/
theorem combQX_gf_fibre (hπ : combRS_CoverData π p) {R : ℝ} (G : S → S → ℝ) (r : ℝ)
    (hGp : combRS_IsGreenFn π p R (G p) r)
    (hG : ∀ q₀, π q₀ = 0 → q₀ ≠ p → combQX_IsGreenAt π R q₀ (G q₀)) {q₀ : S}
    (hq₀ : π q₀ = 0) :
    (∀ q ∈ combRS_sublevel π R, q ≠ q₀ → combRS_MHarmonicAt (G q₀) q ∧ 0 < G q₀ q) ∧
    (∀ x ∈ frontier (combRS_sublevel π R),
      Tendsto (G q₀) (𝓝[combRS_sublevel π R] x) (𝓝 0)) ∧
    (∃ H : S → ℝ, ContinuousAt H q₀ ∧
      ∀ᶠ q in 𝓝[≠] q₀, Real.log ‖π q‖ + (combQX_ramIdx π q₀ : ℝ) * G q₀ q = H q) ∧
    Tendsto (G q₀) (𝓝[≠] q₀) atTop := by
  by_cases hp : q₀ = p
  · subst hp
    obtain ⟨hh, hpos, hbd, u, hu, -, hgu⟩ := hGp
    have huc := combRS_continuousAt_of_mharmonicAt hu
    refine ⟨fun q hq hne ↦ ⟨hh q hq hne, hpos q hq hne⟩, hbd, ⟨u, huc, ?_⟩, ?_⟩
    · filter_upwards [hgu] with q hq
      rw [combQX_ramIdx_base hπ, hq]
      push_cast
      ring
    · refine combQX_gf_tendsto_atTop (h := π) ?_ ?_ huc hgu
      · have h1 : Tendsto π (𝓝 q₀) (𝓝 (π q₀)) := hπ.holo.continuous.continuousAt
        rw [hπ.over0] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (combRS_greenSchwarz_proj_ne hπ),
          self_mem_nhdsWithin] with q h1 h2
        exact h1 h2
  · obtain ⟨hh, hpos, hbd, u, hu, hgu⟩ := hG q₀ hq₀ hp
    have huc := combRS_continuousAt_of_mharmonicAt hu
    obtain ⟨H, hH, hHeq⟩ := combQX_gf_log_norm_local hπ q₀
    refine ⟨fun q hq hne ↦ ⟨hh q hq hne, hpos q hq hne⟩, hbd,
      ⟨fun q ↦ H q + combQX_ramIdx π q₀ * u q, hH.add (continuousAt_const.mul huc), ?_⟩, ?_⟩
    · filter_upwards [hgu, hHeq] with q h1 h2
      rw [hq₀, sub_zero] at h2
      rw [h2, h1]
      ring
    · have hec : ContinuousAt (chartAt ℂ q₀) q₀ :=
        (chartAt ℂ q₀).continuousAt (mem_chart_source ℂ q₀)
      refine combQX_gf_tendsto_atTop (h := fun q ↦ chartAt ℂ q₀ q - chartAt ℂ q₀ q₀) ?_ ?_
        huc hgu
      · have h1 : Tendsto (fun q ↦ chartAt ℂ q₀ q - chartAt ℂ q₀ q₀) (𝓝 q₀) (𝓝 0) := by
          simpa using hec.tendsto.sub_const (chartAt ℂ q₀ q₀)
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [nhdsWithin_le_nhds
          ((chartAt ℂ q₀).open_source.mem_nhds (mem_chart_source ℂ q₀)), self_mem_nhdsWithin]
          with q h1 h2
        exact sub_ne_zero.2 fun h ↦ h2 ((chartAt ℂ q₀).injOn h1 (mem_chart_source ℂ q₀) h)

/-! ## Maximum principle with finitely many exceptional points -/

omit [IsManifold 𝓘(ℂ) ω S] in
/-- **Maximum principle with finitely many exceptional points** (step 3). Let `U` be open with
compact closure, `F` finite, `W = U \ F`, and `B`, `Φ` harmonic on `W` with `Φ ≥ 0` on `W` and
`Φ → +∞` at the points of `F`. If `B → 0` at `∂U` and `B` agrees near each point of `F` (off
the point) with a function continuous there, then `B ≤ 0` on `W`: the maximum principle gives
`B ≤ ε Φ` on `W` for every `ε > 0`. -/
theorem combQX_gf_le_zero [NoncompactSpace S] {U F : Set S} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (hF : F.Finite) {B Φ : S → ℝ}
    (hB : ∀ q ∈ U \ F, combRS_MHarmonicAt B q) (hΦ : ∀ q ∈ U \ F, combRS_MHarmonicAt Φ q)
    (hΦ0 : ∀ q ∈ U \ F, 0 ≤ Φ q) (hΦF : ∀ x ∈ F, Tendsto Φ (𝓝[U \ F] x) atTop)
    (hBd : ∀ x ∈ frontier U, Tendsto B (𝓝[U] x) (𝓝 0))
    (hBF : ∀ x ∈ F, ∃ K : S → ℝ, ContinuousAt K x ∧ ∀ᶠ q in 𝓝[≠] x, B q = K q) :
    ∀ q ∈ U \ F, B q ≤ 0 := by
  have hWo : IsOpen (U \ F) := hU.sdiff hF.isClosed
  have hWc : IsCompact (closure (U \ F)) :=
    hUc.of_isClosed_subset isClosed_closure (closure_mono Set.sdiff_subset)
  have key : ∀ ε > 0, ∀ q ∈ U \ F, B q - ε * Φ q ≤ 0 := by
    intro ε hε
    refine combRS_mharmonic_le_of_tendsto (u := fun y ↦ B y - ε * Φ y) hWo hWc
      (fun y hy ↦ combRS_mharmonicAt_sub (hB y hy) (combRS_mharmonicAt_const_mul ε (hΦ y hy)))
      ?_
    intro x hx ε' hε'
    rw [hWo.frontier_eq] at hx
    obtain ⟨hxcl, hxW⟩ := hx
    by_cases hxF : x ∈ F
    · obtain ⟨K, hK, hBK⟩ := hBF x hxF
      have hle : 𝓝[U \ F] x ≤ 𝓝[≠] x := by
        refine nhdsWithin_mono x fun y hy hyx ↦ hy.2 ?_
        rw [Set.mem_singleton_iff.1 hyx]
        exact hxF
      have h1 : ∀ᶠ y in 𝓝[U \ F] x, K y < K x + 1 :=
        nhdsWithin_le_nhds (hK.eventually (gt_mem_nhds (lt_add_one (K x))))
      have h2 : ∀ᶠ y in 𝓝[U \ F] x, (K x + 1) / ε ≤ Φ y :=
        (hΦF x hxF).eventually (eventually_ge_atTop _)
      filter_upwards [hle hBK, h1, h2] with y hy1 hy2 hy3
      rw [div_le_iff₀ hε] at hy3
      show B y - ε * Φ y < 0 + ε'
      rw [hy1]
      linarith
    · have hxU : x ∈ frontier U := by
        rw [hU.frontier_eq]
        exact ⟨closure_mono Set.sdiff_subset hxcl, fun hxU ↦ hxW ⟨hxU, hxF⟩⟩
      have h1 : ∀ᶠ y in 𝓝[U \ F] x, B y < ε' :=
        nhdsWithin_mono x Set.sdiff_subset ((hBd x hxU).eventually (gt_mem_nhds hε'))
      filter_upwards [h1, self_mem_nhdsWithin] with y hy1 hy2
      have := mul_nonneg hε.le (hΦ0 y hy2)
      show B y - ε * Φ y < 0 + ε'
      linarith
  intro q hq
  by_contra hlt
  push Not at hlt
  have hΦq := hΦ0 q hq
  have hε : 0 < B q / (2 * (Φ q + 1)) := by positivity
  have h1 := key _ hε q hq
  have h2 : B q / (2 * (Φ q + 1)) * Φ q ≤ B q / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- **`B_R ≡ 0`** (GNp2, l.2447-2455). Let `G q₀ = g_R(·, q₀)` be Green functions of `S_R`
with poles at the points `q₀` of the fibre `π⁻¹(0)` (at `p`: regular part `r` in the
coordinate `π`). Then for every `q ∈ S_R` off the fibre,
`B_R(q) = log (R/|π(q)|) - Σ_{q₀ ∈ π⁻¹(0)} e_{q₀} g_R(q, q₀) = 0`. -/
theorem combQX_green_BR_eq_zero (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R)
    (G : S → S → ℝ) (r : ℝ) (hGp : combRS_IsGreenFn π p R (G p) r)
    (hG : ∀ q₀, π q₀ = 0 → q₀ ≠ p → combQX_IsGreenAt π R q₀ (G q₀)) :
    ∀ q ∈ combRS_sublevel π R, π q ≠ 0 →
      Real.log R - Real.log ‖π q‖ -
        ∑ᶠ q₀ ∈ π ⁻¹' {0}, (combQX_ramIdx π q₀ : ℝ) * G q₀ q = 0 := by
  intro q hq hπq
  obtain ⟨d, hd⟩ := hπ.finDeg
  have hF : (π ⁻¹' {0}).Finite := Set.finite_of_encard_le_coe (hd 0)
  have := combRS_noncompactSpace hπ
  have hUo : IsOpen (combRS_sublevel π R) := (combRS_greenSchwarz_sublevel hπ hR).1
  have hUc := combRS_isCompact_closure_sublevel hπ R
  have hFU : π ⁻¹' {0} ⊆ combRS_sublevel π R := fun x hx ↦ by
    show π x ∈ ball (0 : ℂ) R
    rw [show π x = 0 from hx]
    exact mem_ball_self hR
  have hdat := fun q₀ (hq₀ : q₀ ∈ π ⁻¹' {0}) ↦ combQX_gf_fibre hπ G r hGp hG hq₀
  have hne : ∀ y ∈ combRS_sublevel π R \ π ⁻¹' {0}, ∀ q₀ ∈ π ⁻¹' {0}, y ≠ q₀ := by
    rintro y hy q₀ hq₀ rfl
    exact hy.2 hq₀
  -- `B_R` and the barrier `Φ = Σ G q₀`
  set B : S → ℝ := fun y ↦ Real.log R - Real.log ‖π y‖ -
    ∑ᶠ q₀ ∈ π ⁻¹' {0}, (combQX_ramIdx π q₀ : ℝ) * G q₀ y with hBdef
  set Φ : S → ℝ := fun y ↦ ∑ᶠ q₀ ∈ π ⁻¹' {0}, G q₀ y with hΦdef
  have hBh : ∀ y ∈ combRS_sublevel π R \ π ⁻¹' {0}, combRS_MHarmonicAt B y := by
    intro y hy
    refine combRS_mharmonicAt_sub (combRS_mharmonicAt_sub (combRS_mharmonicAt_const _ _)
      (combRS_mharmonicAt_log_norm π y (Eventually.of_forall fun x ↦ hπ.holo x) hy.2)) ?_
    exact combQX_gf_mharmonicAt_finsum hF fun q₀ hq₀ ↦
      combRS_mharmonicAt_const_mul _ ((hdat q₀ hq₀).1 y hy.1 (hne y hy q₀ hq₀)).1
  have hΦh : ∀ y ∈ combRS_sublevel π R \ π ⁻¹' {0}, combRS_MHarmonicAt Φ y := fun y hy ↦
    combQX_gf_mharmonicAt_finsum hF fun q₀ hq₀ ↦ ((hdat q₀ hq₀).1 y hy.1 (hne y hy q₀ hq₀)).1
  have hrest0 : ∀ T ⊆ π ⁻¹' {0}, ∀ y ∈ combRS_sublevel π R \ π ⁻¹' {0},
      0 ≤ ∑ᶠ q₀ ∈ T, G q₀ y := fun T hT y hy ↦ combQX_gf_finsum_nonneg fun q₀ hq₀ ↦
    ((hdat q₀ (hT hq₀)).1 y hy.1 (hne y hy q₀ (hT hq₀))).2.le
  have hΦ0 : ∀ y ∈ combRS_sublevel π R \ π ⁻¹' {0}, 0 ≤ Φ y :=
    hrest0 _ subset_rfl
  have hΦF : ∀ x ∈ π ⁻¹' {0},
      Tendsto Φ (𝓝[combRS_sublevel π R \ π ⁻¹' {0}] x) atTop := by
    intro x hx
    have hle : 𝓝[combRS_sublevel π R \ π ⁻¹' {0}] x ≤ 𝓝[≠] x := by
      refine nhdsWithin_mono x fun y hy hyx ↦ hy.2 ?_
      rw [Set.mem_singleton_iff.1 hyx]
      exact hx
    refine tendsto_atTop_mono' _ ?_ ((hdat x hx).2.2.2.mono_left hle)
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h1 := combQX_gf_finsum_split hF hx (fun q₀ ↦ G q₀ y)
    have h2 := hrest0 (π ⁻¹' {0} \ {x}) Set.sdiff_subset y hy
    simp only [Φ]
    linarith
  have hBd : ∀ x ∈ frontier (combRS_sublevel π R),
      Tendsto B (𝓝[combRS_sublevel π R] x) (𝓝 0) := by
    intro x hx
    have hxR : ‖π x‖ = R := by
      rw [combRS_frontier_sublevel hπ hR] at hx
      simpa using hx
    have h1 : Tendsto (fun y ↦ Real.log ‖π y‖) (𝓝[combRS_sublevel π R] x)
        (𝓝 (Real.log R)) := by
      have h0 : ContinuousAt (fun y ↦ Real.log ‖π y‖) x :=
        (hπ.holo.continuous.continuousAt (x := x)).norm.log (by rw [hxR]; exact hR.ne')
      rw [ContinuousAt, hxR] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun y ↦ ∑ᶠ q₀ ∈ π ⁻¹' {0}, (combQX_ramIdx π q₀ : ℝ) * G q₀ y)
        (𝓝[combRS_sublevel π R] x) (𝓝 0) := by
      have h3 := combQX_gf_tendsto_finsum hF fun q₀ hq₀ ↦
        ((hdat q₀ hq₀).2.1 x hx).const_mul (combQX_ramIdx π q₀ : ℝ)
      simpa using h3
    have h4 := (tendsto_const_nhds (x := Real.log R)).sub h1 |>.sub h2
    rw [show Real.log R - Real.log R - 0 = (0 : ℝ) by ring] at h4
    exact h4
  have hBF : ∀ x ∈ π ⁻¹' {0}, ∃ K : S → ℝ, ContinuousAt K x ∧
      ∀ᶠ y in 𝓝[≠] x, B y = K y := by
    intro x hx
    obtain ⟨H, hH, hHeq⟩ := (hdat x hx).2.2.1
    have hrest : ContinuousAt (fun y ↦ ∑ᶠ q₀ ∈ π ⁻¹' {0} \ {x},
        (combQX_ramIdx π q₀ : ℝ) * G q₀ y) x := by
      refine combRS_continuousAt_of_mharmonicAt
        (combQX_gf_mharmonicAt_finsum (hF.subset Set.sdiff_subset) fun q₀ hq₀ ↦ ?_)
      exact combRS_mharmonicAt_const_mul _
        ((hdat q₀ hq₀.1).1 x (hFU hx) fun h ↦ hq₀.2 h.symm).1
    refine ⟨fun y ↦ Real.log R - H y - ∑ᶠ q₀ ∈ π ⁻¹' {0} \ {x},
      (combQX_ramIdx π q₀ : ℝ) * G q₀ y, (continuousAt_const.sub hH).sub hrest, ?_⟩
    filter_upwards [hHeq] with y hy
    have h1 := combQX_gf_finsum_split hF hx (fun q₀ ↦ (combQX_ramIdx π q₀ : ℝ) * G q₀ y)
    simp only [B]
    linarith
  have hqW : q ∈ combRS_sublevel π R \ π ⁻¹' {0} := ⟨hq, hπq⟩
  have hle := combQX_gf_le_zero hUo hUc hF hBh hΦh hΦ0 hΦF hBd hBF q hqW
  have hge := combQX_gf_le_zero (B := fun y ↦ -B y) hUo hUc hF
    (fun y hy ↦ (hBh y hy).neg) hΦh hΦ0 hΦF (fun x hx ↦ by simpa using (hBd x hx).neg)
    (fun x hx ↦ by
      obtain ⟨K, hK, hBK⟩ := hBF x hx
      exact ⟨fun y ↦ -K y, hK.neg, hBK.mono fun y hy ↦ by rw [hy]⟩) q hqW
  have hB0 : B q = 0 := le_antisymm hle (by linarith)
  exact hB0

/-- **Equation `eq:greenfiber`** (GNp2, l.2456-2459): with the notation of
`combQX_green_BR_eq_zero`, `log R = r_R + Σ_{i=1}^{l} e_i g_R(p, p_i)`, the sum over the
points `p_i ≠ p` of the fibre `π⁻¹(0)`, `g_R(p, p_i) = G p_i p`. -/
theorem combQX_greenfiber (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R)
    (G : S → S → ℝ) (r : ℝ) (hGp : combRS_IsGreenFn π p R (G p) r)
    (hG : ∀ q₀, π q₀ = 0 → q₀ ≠ p → combQX_IsGreenAt π R q₀ (G q₀)) :
    Real.log R = r + ∑ᶠ q₀ ∈ π ⁻¹' {0} \ {p}, (combQX_ramIdx π q₀ : ℝ) * G q₀ p := by
  obtain ⟨d, hd⟩ := hπ.finDeg
  have hF : (π ⁻¹' {0}).Finite := Set.finite_of_encard_le_coe (hd 0)
  have hpF : p ∈ π ⁻¹' {0} := hπ.over0
  obtain ⟨hUo, hpU⟩ := combRS_greenSchwarz_sublevel hπ hR
  obtain ⟨u, hu, hur, hgu⟩ := hGp.2.2.2
  have hrest : ContinuousAt (fun y ↦ ∑ᶠ q₀ ∈ π ⁻¹' {0} \ {p},
      (combQX_ramIdx π q₀ : ℝ) * G q₀ y) p := by
    refine combRS_continuousAt_of_mharmonicAt
      (combQX_gf_mharmonicAt_finsum (hF.subset Set.sdiff_subset) fun q₀ hq₀ ↦ ?_)
    exact combRS_mharmonicAt_const_mul _
      ((hG q₀ hq₀.1 hq₀.2).1 p hpU fun h ↦ hq₀.2 h.symm)
  have hK : ContinuousAt (fun y ↦ Real.log R - u y - ∑ᶠ q₀ ∈ π ⁻¹' {0} \ {p},
      (combQX_ramIdx π q₀ : ℝ) * G q₀ y) p :=
    (continuousAt_const.sub (combRS_continuousAt_of_mharmonicAt hu)).sub hrest
  have hev : ∀ᶠ y in 𝓝[≠] p, Real.log R - u y - ∑ᶠ q₀ ∈ π ⁻¹' {0} \ {p},
      (combQX_ramIdx π q₀ : ℝ) * G q₀ y = 0 := by
    filter_upwards [hgu, eventually_nhdsWithin_of_eventually_nhds (combRS_greenSchwarz_proj_ne hπ),
      nhdsWithin_le_nhds (hUo.mem_nhds hpU), self_mem_nhdsWithin] with y h1 h2 h3 h4
    have h0 := combQX_green_BR_eq_zero hπ hR G r hGp hG y h3 (h2 h4)
    have h5 := combQX_gf_finsum_split hF hpF (fun q₀ ↦ (combQX_ramIdx π q₀ : ℝ) * G q₀ y)
    rw [combQX_ramIdx_base hπ, Nat.cast_one, one_mul, h1] at h5
    linarith
  have := combRS_greenSchwarz_neBot hπ
  have hK0 := tendsto_nhds_unique (hK.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hev.mono fun y hy ↦ hy.symm))
  rw [hur] at hK0
  linarith

end

end Ising3D
