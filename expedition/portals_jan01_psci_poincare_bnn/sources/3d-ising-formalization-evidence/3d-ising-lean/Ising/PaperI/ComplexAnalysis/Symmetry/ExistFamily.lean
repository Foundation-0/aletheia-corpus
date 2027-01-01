import Ising.PaperI.ComplexAnalysis.GreenFunctions.Exist

/-!
# Green functions with arbitrary poles: Perron's method with a barrier (proved)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:green`, l.2445-2449 ("We
invoke the Dirichlet Green function ... on Riemann surfaces") and l.2466-2467 (its symmetry;
overview in `CombQSMain.lean`). The proof of the symmetry moves the pole, so it needs the Green
function `g_R(·, q₀)` for EVERY pole `q₀ ∈ S_R`; the library has it for the points of the fibre
over `0` (`combQX_green_exists_at`, barrier `(1/n) log (R/|π|)`). This file isolates what the
construction uses of the barrier.

Proved statement `combQS_exist_of_barrier`: let `S_R` be preconnected, `q₀ ∈ S_R`, `Z ⊆ S_R`
finite with `q₀ ∈ Z`, and `β` a **barrier**: harmonic and `≥ 0` on `S_R \ Z`, boundary values
`0` at `∂S_R`, `β → +∞` at the points of `Z`, and `|β + n log |t|| ≤ K` near `q₀` for some
`n ≥ 1` (`t = chartAt ℂ q₀ - chartAt ℂ q₀ q₀`). Then `S_R` has a Green function with pole `q₀`
in the sense of `combQX_IsGreenAt`.

## Proof (as implemented; adaptation of `CombQXGreenExistFamily.lean` / `CombQXGreenExist.lean`)

Perron family `𝓕 = combQS_exist_family π R q₀`: continuous subharmonic `v` on `S_R \ {q₀}`
(`combRS_SubharmonicOn`), `≤ 0` off a compact subset of `S_R`, with `v + log |t| ≤ C` near
`q₀`.
1. `0 ∈ 𝓕` (`combQS_ef_zero_mem`, by `log |t| → -∞`, `combQS_ef_tendsto_log`); `𝓕` is closed
   under `max` and Poisson modification on admissible discs of `S_R \ {q₀}`
   (`combQS_ef_max_mem`, `combQS_ef_poissonMod_mem`).
2. *Barrier bound* (`combQS_ef_le_barrier_aux`, `combQS_ef_le_barrier`): `v ≤ β/n` on
   `S_R \ Z` for `v ∈ 𝓕`. For `δ, η > 0` put
   `h = (1 + δ) β/n + η` and `W = {x ∈ S_R \ Z | v x > h x}`. `W` is open; `W ⊆ K` (off `K`,
   `v ≤ 0 ≤ h`), so `closure W ⊆ K ⊆ S_R` is compact; no point of `Z` is in `closure W`
   (at `q₀`: `v - h ≤ C + (1 + δ) K/n + δ log |t| → -∞`; at the other points `v` is bounded and
   `β → +∞`); on `frontier W ⊆ (S_R \ Z) \ W`, `v ≤ h`. The comparison property of
   `combRS_SubharmonicOn` gives `v ≤ h` on `W`, so `W = ∅`. Let `η, δ → 0`.
3. *Pointwise boundedness* on `S_R \ {q₀}` (`combQS_ef_bddAbove`): at `q ∈ S_R \ {q₀}`
   compare `v` with the constant `max_{frontier O} β/n` on a small neighbourhood `O` of `q`
   whose closure misses `Z \ {q}` (the frontier of `O` lies in `S_R \ Z`, where 2 applies).
   Perron's lemma `combRS_perron_mharmonic` (`combQS_ef_perron_mharmonic`): `g = sup 𝓕` is
   harmonic on `S_R \ {q₀}`.
4. *Cut-off member* (`combQS_ef_cut`) `max (log ρ - log |t|, 0)` on a chart disc about `q₀`,
   `0` elsewhere (`combRS_subharmonicOn_of_local_support`): `g ≥ log ρ - log |t|` near
   `q₀`; by 2, `g ≤ β/n ≤ -log |t| + K/n` near `q₀`.
5. Conclusion (in the proof of `combQS_exist_of_barrier`, as in `combQX_green_exists_at`):
   `g ∘ chart⁻¹ + log |z - c|` is bounded and harmonic on a punctured disc, hence extends
   (`combRS_harmonic_removable`); `0 ≤ g ≤ β/n`
   gives the boundary values (`Z` is closed and disjoint from `∂S_R`); `g > 0` by the strong
   minimum principle on the preconnected set `S_R \ {q₀}`
   (`combRS_surfMax_isPreconnected_diff_singleton`).

The hypothesis `0 < R` is not needed (`q₀ ∈ S_R` is assumed), and the boundary hypothesis on
`β` enters only in the boundary values of `g`.
-/

set_option autoImplicit false

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

section Defs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The Perron family of the Green function of `S_R` with an arbitrary pole `q₀`: continuous
subharmonic functions `v` on `S_R \ {q₀}` that are `≤ 0` outside a compact subset of `S_R` and
satisfy `v + log |t| ≤ C` near `q₀`, `t = chartAt ℂ q₀ - chartAt ℂ q₀ q₀`. -/
def combQS_exist_family (π : S → ℂ) (R : ℝ) (q₀ : S) : Set (S → ℝ) :=
  {v | combRS_SubharmonicOn v (combRS_sublevel π R \ {q₀}) ∧
    (∃ K : Set S, IsCompact K ∧ K ⊆ combRS_sublevel π R ∧
      ∀ q ∈ combRS_sublevel π R \ K, v q ≤ 0) ∧
    ∃ C : ℝ, ∀ᶠ q in 𝓝[≠] q₀,
      v q + Real.log ‖chartAt ℂ q₀ q - chartAt ℂ q₀ q₀‖ ≤ C}

end Defs

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {π : S → ℂ} {p : S}

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- In the chart coordinate `t = chartAt ℂ q₀ - chartAt ℂ q₀ q₀` centred at `q₀`,
`log |t| → -∞` as `q → q₀`, `q ≠ q₀`. -/
theorem combQS_ef_tendsto_log (q₀ : S) :
    Tendsto (fun q ↦ Real.log ‖chartAt ℂ q₀ q - chartAt ℂ q₀ q₀‖) (𝓝[≠] q₀) atBot := by
  set e := chartAt ℂ q₀ with he
  have hq : q₀ ∈ e.source := mem_chart_source ℂ q₀
  have h1 : Tendsto (fun q ↦ ‖e q - e q₀‖) (𝓝[≠] q₀) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont : ContinuousAt (fun q ↦ ‖e q - e q₀‖) q₀ :=
        ((e.continuousAt hq).sub continuousAt_const).norm
      have h2 : Tendsto (fun q ↦ ‖e q - e q₀‖) (𝓝 q₀) (𝓝 ‖e q₀ - e q₀‖) := hcont.tendsto
      rw [sub_self, norm_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (e.open_source.mem_nhds hq)] with q hqq hqs
      exact norm_pos_iff.2 fun h ↦ hqq (e.injOn hqs hq (sub_eq_zero.1 h))
  exact Real.tendsto_log_nhdsGT_zero.comp h1

omit [T2Space S] in
/-- The zero function belongs to the Perron family `combQS_exist_family π R q₀`. -/
theorem combQS_ef_zero_mem (hπ : combRS_CoverData π p) (R : ℝ) (q₀ : S) :
    (fun _ ↦ (0 : ℝ)) ∈ combQS_exist_family π R q₀ := by
  have := combRS_noncompactSpace hπ
  refine ⟨combRS_subharmonicOn_of_mharmonic continuousOn_const
    (fun q _ ↦ combRS_mharmonicAt_const 0 q), ⟨∅, isCompact_empty, Set.empty_subset _,
    fun _ _ ↦ le_rfl⟩, 0, ?_⟩
  filter_upwards [(combQS_ef_tendsto_log q₀).eventually (eventually_le_atBot 0)] with q hq
  rw [zero_add]
  exact hq

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- The Perron family `combQS_exist_family π R q₀` is closed under pointwise maximum. -/
theorem combQS_ef_max_mem {q₀ : S} {R : ℝ} {v w : S → ℝ}
    (hv : v ∈ combQS_exist_family π R q₀) (hw : w ∈ combQS_exist_family π R q₀) :
    (fun q ↦ max (v q) (w q)) ∈ combQS_exist_family π R q₀ := by
  obtain ⟨hvs, ⟨Kv, hKv, hKvR, hKv0⟩, Cv, hCv⟩ := hv
  obtain ⟨hws, ⟨Kw, hKw, hKwR, hKw0⟩, Cw, hCw⟩ := hw
  refine ⟨combRS_subharmonicOn_max hvs hws, ⟨Kv ∪ Kw, hKv.union hKw,
    Set.union_subset hKvR hKwR, fun q hq ↦ ?_⟩, max Cv Cw, ?_⟩
  · have hqv : q ∈ combRS_sublevel π R \ Kv := ⟨hq.1, fun h ↦ hq.2 (Or.inl h)⟩
    have hqw : q ∈ combRS_sublevel π R \ Kw := ⟨hq.1, fun h ↦ hq.2 (Or.inr h)⟩
    exact max_le (hKv0 q hqv) (hKw0 q hqw)
  · filter_upwards [hCv, hCw] with q hqv hqw
    rw [max_add]
    exact max_le_max hqv hqw

/-- The Perron family `combQS_exist_family π R q₀` is closed under Poisson modification on
admissible discs of `S_R \ {q₀}`. -/
theorem combQS_ef_poissonMod_mem (hπ : combRS_CoverData π p) {q₀ : S} {R : ℝ} {v : S → ℝ}
    (hv : v ∈ combQS_exist_family π R q₀) {q : S} {r : ℝ}
    (hd : combRS_AdmDisc (combRS_sublevel π R \ {q₀}) q r) :
    combRS_poissonMod v q r ∈ combQS_exist_family π R q₀ := by
  have := combRS_noncompactSpace hπ
  obtain ⟨hvs, ⟨K, hK, hKR, hK0⟩, C, hC⟩ := hv
  have hUo : IsOpen (combRS_sublevel π R \ {q₀}) :=
    (isOpen_ball.preimage hπ.holo.continuous).sdiff isClosed_singleton
  set D : Set S := (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) r with hD
  have hDc : IsCompact D := (isCompact_closedBall _ _).image_of_continuousOn
    ((chartAt ℂ q).continuousOn_symm.mono hd.2.2.1)
  have hDU : D ⊆ combRS_sublevel π R \ {q₀} := hd.2.2.2
  have hout : ∀ x ∉ D, combRS_poissonMod v q r x = v x := by
    intro x hx
    refine combRS_poissonMod_eq_of_not_mem fun hxD ↦ hx ?_
    exact ⟨chartAt ℂ q x, ball_subset_closedBall hxD.2, (chartAt ℂ q).left_inv hxD.1⟩
  refine ⟨(combRS_poissonMod_spec hUo hvs hd).1, ⟨K ∪ D, hK.union hDc,
    Set.union_subset hKR (hDU.trans Set.sdiff_subset), fun x hx ↦ ?_⟩, C, ?_⟩
  · have hxD : x ∉ D := fun h ↦ hx.2 (Or.inr h)
    rw [hout x hxD]
    exact hK0 x ⟨hx.1, fun h ↦ hx.2 (Or.inl h)⟩
  · have hpD : q₀ ∉ D := fun h ↦ (hDU h).2 (Set.mem_singleton q₀)
    filter_upwards [hC, nhdsWithin_le_nhds (hDc.isClosed.isOpen_compl.mem_nhds hpD)]
      with x hx hxD
    rw [hout x hxD]
    exact hx

omit [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- **The barrier bound with room to spare.** For a member `v` of the Perron family and
`δ, η > 0`, `v ≤ ((1 + δ)/n) β + η` on `S_R \ Z`: the open set
`W = {x ∈ S_R \ Z | v x > ((1 + δ)/n) β x + η}` lies in the compact set off which `v ≤ 0`, no
point of `Z` is in its closure (at `q₀` by the two logarithmic bounds, at the other points
because `v` is bounded and `β → +∞`), and on its frontier `v ≤ ((1 + δ)/n) β + η`; the
comparison property of `combRS_SubharmonicOn` shows that `W` is empty. -/
theorem combQS_ef_le_barrier_aux (hπ : combRS_CoverData π p) {R : ℝ} {q₀ : S} {β : S → ℝ}
    {Z : Set S} (hZ : Z.Finite) (hZU : Z ⊆ combRS_sublevel π R) (hq₀Z : q₀ ∈ Z)
    (hβh : ∀ x ∈ combRS_sublevel π R \ Z, combRS_MHarmonicAt β x)
    (hβ0 : ∀ x ∈ combRS_sublevel π R \ Z, 0 ≤ β x)
    (hβZ : ∀ z ∈ Z, Tendsto β (𝓝[≠] z) atTop) {n : ℕ} (hn : 1 ≤ n) {K : ℝ}
    (hβq : ∀ᶠ q in 𝓝[≠] q₀,
      |β q + n * Real.log ‖chartAt ℂ q₀ q - chartAt ℂ q₀ q₀‖| ≤ K)
    {v : S → ℝ} (hv : v ∈ combQS_exist_family π R q₀) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ x ∈ combRS_sublevel π R \ Z, v x ≤ (1 + δ) / n * β x + η := by
  obtain ⟨hvs, ⟨Kc, hKc, hKcR, hKc0⟩, C, hC⟩ := hv
  have hπc : Continuous π := hπ.holo.continuous
  have hSo : IsOpen (combRS_sublevel π R) := isOpen_ball.preimage hπc
  have hSZo : IsOpen (combRS_sublevel π R \ Z) := hSo.sdiff hZ.isClosed
  have hUo : IsOpen (combRS_sublevel π R \ {q₀}) := hSo.sdiff isClosed_singleton
  have hSZU : combRS_sublevel π R \ Z ⊆ combRS_sublevel π R \ {q₀} := fun x hx ↦
    ⟨hx.1, fun h ↦ hx.2 (by rw [Set.mem_singleton_iff.1 h]; exact hq₀Z)⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set a : ℝ := (1 + δ) / n with ha_def
  have ha : 0 < a := by positivity
  have han : a * n = 1 + δ := by
    rw [ha_def]
    field_simp
  set h : S → ℝ := fun x ↦ a * β x + η with hhdef
  have hhpos : ∀ x ∈ combRS_sublevel π R \ Z, 0 < h x := fun x hx ↦ by
    have := mul_nonneg ha.le (hβ0 x hx)
    simp only [hhdef]
    linarith
  have hhca : ∀ x ∈ combRS_sublevel π R \ Z, ContinuousAt h x := fun x hx ↦
    (continuousAt_const.mul (combRS_continuousAt_of_mharmonicAt (hβh x hx))).add
      continuousAt_const
  have hvca : ∀ x ∈ combRS_sublevel π R \ Z, ContinuousAt v x := fun x hx ↦
    hvs.1.continuousAt (hUo.mem_nhds (hSZU hx))
  set W : Set S := {x | x ∈ combRS_sublevel π R \ Z ∧ h x < v x} with hWdef
  have hWo : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hlt⟩
    filter_upwards [hSZo.mem_nhds hx, (hhca x hx).eventually_lt (hvca x hx) hlt]
      with y hy1 hy2
    exact ⟨hy1, hy2⟩
  have hWK : W ⊆ Kc := by
    rintro x ⟨hx, hlt⟩
    by_contra hxK
    have := hKc0 x ⟨hx.1, hxK⟩
    linarith [hhpos x hx]
  have hclK : closure W ⊆ Kc := closure_minimal hWK hKc.isClosed
  have hWc : IsCompact (closure W) := hKc.of_isClosed_subset isClosed_closure hclK
  have hZW : ∀ z ∈ Z, z ∉ closure W := by
    intro z hz
    have hev : ∀ᶠ q in 𝓝[≠] z, q ∉ W := by
      by_cases hzq : z = q₀
      · subst hzq
        have hlog := (combQS_ef_tendsto_log z).eventually
          (eventually_le_atBot ((η - C - a * K) / δ))
        filter_upwards [hC, hβq, hlog] with q h1 h2 h3 hqW
        have h4 : δ * Real.log ‖chartAt ℂ z q - chartAt ℂ z z‖ ≤ η - C - a * K := by
          have h5 := mul_le_mul_of_nonneg_left h3 hδ.le
          have h6 : δ * ((η - C - a * K) / δ) = η - C - a * K := by field_simp
          rwa [h6] at h5
        have h5 : -K ≤ β q + n * Real.log ‖chartAt ℂ z q - chartAt ℂ z z‖ := (abs_le.1 h2).1
        have h6 := mul_le_mul_of_nonneg_left h5 ha.le
        have h7 : a * (β q + n * Real.log ‖chartAt ℂ z q - chartAt ℂ z z‖) =
            a * β q + (1 + δ) * Real.log ‖chartAt ℂ z q - chartAt ℂ z z‖ := by
          rw [mul_add, ← mul_assoc, han]
        have h8 : h q < v q := hqW.2
        simp only [hhdef] at h8
        linarith
      · have hzU : z ∈ combRS_sublevel π R \ {q₀} := ⟨hZU hz, hzq⟩
        have hcont : ContinuousAt v z := hvs.1.continuousAt (hUo.mem_nhds hzU)
        have h1 : ∀ᶠ q in 𝓝[≠] z, v q < v z + 1 :=
          nhdsWithin_le_nhds (hcont.eventually (gt_mem_nhds (lt_add_one (v z))))
        have h2 : ∀ᶠ q in 𝓝[≠] z, (v z + 1) / a ≤ β q :=
          (hβZ z hz).eventually (eventually_ge_atTop _)
        filter_upwards [h1, h2] with q h3 h4 hqW
        have h5 := mul_le_mul_of_nonneg_left h4 ha.le
        have h6 : a * ((v z + 1) / a) = v z + 1 := by field_simp
        have h8 : h q < v q := hqW.2
        simp only [hhdef] at h8
        linarith
    have hzW : z ∉ W := fun h ↦ h.1.2 hz
    intro hzcl
    rw [mem_closure_iff_frequently] at hzcl
    refine hzcl ?_
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with q hq
    by_cases hqz : q = z
    · rw [hqz]
      exact hzW
    · exact hq hqz
  have hWSZ : closure W ⊆ combRS_sublevel π R \ Z := fun x hx ↦
    ⟨hKcR (hclK hx), fun hxZ ↦ hZW x hxZ hx⟩
  have hhc : ContinuousOn h (closure W) := fun x hx ↦
    (hhca x (hWSZ hx)).continuousWithinAt
  have hhh : ∀ x ∈ W, combRS_MHarmonicAt h x := fun x hx ↦
    combRS_mharmonicAt_add (combRS_mharmonicAt_const_mul a (hβh x hx.1))
      (combRS_mharmonicAt_const η x)
  have hfr : ∀ x ∈ frontier W, v x ≤ h x := by
    intro x hx
    rw [hWo.frontier_eq] at hx
    exact not_lt.1 fun hlt ↦ hx.2 ⟨hWSZ hx.1, hlt⟩
  intro x hx
  by_contra hlt
  exact hlt (hvs.2 W hWo hWc (hWSZ.trans hSZU) h hhc hhh hfr x ⟨hx, not_le.1 hlt⟩)

omit [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- **The barrier bound** `v ≤ β/n` on `S_R \ Z` for every member `v` of the Perron family
`combQS_exist_family π R q₀`: let `η, δ → 0` in `combQS_ef_le_barrier_aux`. -/
theorem combQS_ef_le_barrier (hπ : combRS_CoverData π p) {R : ℝ} {q₀ : S} {β : S → ℝ}
    {Z : Set S} (hZ : Z.Finite) (hZU : Z ⊆ combRS_sublevel π R) (hq₀Z : q₀ ∈ Z)
    (hβh : ∀ x ∈ combRS_sublevel π R \ Z, combRS_MHarmonicAt β x)
    (hβ0 : ∀ x ∈ combRS_sublevel π R \ Z, 0 ≤ β x)
    (hβZ : ∀ z ∈ Z, Tendsto β (𝓝[≠] z) atTop) {n : ℕ} (hn : 1 ≤ n) {K : ℝ}
    (hβq : ∀ᶠ q in 𝓝[≠] q₀,
      |β q + n * Real.log ‖chartAt ℂ q₀ q - chartAt ℂ q₀ q₀‖| ≤ K)
    {v : S → ℝ} (hv : v ∈ combQS_exist_family π R q₀) :
    ∀ x ∈ combRS_sublevel π R \ Z, v x ≤ β x / n := by
  intro x hx
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 ≤ β x / n := div_nonneg (hβ0 x hx) hn0.le
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := ε / (2 * (β x / n + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have h1 := combQS_ef_le_barrier_aux hπ hZ hZU hq₀Z hβh hβ0 hβZ hn hβq hv hδ (half_pos hε)
    x hx
  have h2 : (1 + δ) / n * β x = β x / n + δ * (β x / n) := by ring
  have h3 : δ * (β x / n) ≤ ε / 2 := by
    rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h4 : ε / 2 * (2 * (β x / n + 1)) = ε * (β x / n) + ε := by ring
    rw [h4]
    linarith
  linarith

omit [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- **Pointwise boundedness of the Perron family** on `S_R \ {q₀}`, from a bound `v ≤ B` on
`S_R \ Z` (`Z` finite, `B` continuous on `S_R \ Z`): at a point `q` compare `v` with the
constant `max_{frontier O} B` on a small neighbourhood `O` of `q` whose closure misses
`Z \ {q}`. -/
theorem combQS_ef_bddAbove (hπ : combRS_CoverData π p) {R : ℝ} {q₀ : S} {B : S → ℝ}
    {Z : Set S} (hZ : Z.Finite)
    (hBc : ∀ x ∈ combRS_sublevel π R \ Z, ContinuousAt B x)
    (hle : ∀ v ∈ combQS_exist_family π R q₀, ∀ x ∈ combRS_sublevel π R \ Z, v x ≤ B x) :
    ∀ q ∈ combRS_sublevel π R \ {q₀},
      BddAbove ((fun v ↦ v q) '' combQS_exist_family π R q₀) := by
  intro q hq
  have := ChartedSpace.locallyCompactSpace ℂ S
  have hπc : Continuous π := hπ.holo.continuous
  have hUo : IsOpen (combRS_sublevel π R \ {q₀}) :=
    (isOpen_ball.preimage hπc).sdiff isClosed_singleton
  have hZq : (Z \ {q}).Finite := hZ.sdiff
  have hU'o : IsOpen ((combRS_sublevel π R \ {q₀}) \ (Z \ {q})) := hUo.sdiff hZq.isClosed
  obtain ⟨O, hO, hqO, hOU, hOc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := q)) hU'o
    (Set.singleton_subset_iff.2 ⟨hq, fun h ↦ h.2 (Set.mem_singleton q)⟩)
  have hqO' : q ∈ O := hqO (Set.mem_singleton q)
  have hfr : ∀ y ∈ frontier O, y ∈ combRS_sublevel π R \ Z := by
    intro y hy
    rw [hO.frontier_eq] at hy
    have h1 := hOU hy.1
    refine ⟨h1.1.1, fun hyZ ↦ h1.2 ⟨hyZ, fun hyq ↦ hy.2 ?_⟩⟩
    rw [Set.mem_singleton_iff.1 hyq]
    exact hqO'
  have hBf : ContinuousOn B (frontier O) :=
    fun y hy ↦ (hBc y (hfr y hy)).continuousWithinAt
  obtain ⟨M, hM⟩ :=
    (hOc.of_isClosed_subset isClosed_frontier frontier_subset_closure).bddAbove_image hBf
  refine ⟨M, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hv.1.2 O hO hOc (hOU.trans Set.sdiff_subset) (fun _ ↦ M) continuousOn_const
    (fun y _ ↦ combRS_mharmonicAt_const M y)
    (fun y hy ↦ (hle v hv y (hfr y hy)).trans (hM ⟨y, hy, rfl⟩)) q hqO'

/-- **The Perron solution of the family is harmonic** on `S_R \ {q₀}` as soon as the family
is pointwise bounded above there (Perron's lemma `combRS_perron_mharmonic`). -/
theorem combQS_ef_perron_mharmonic (hπ : combRS_CoverData π p) {R : ℝ} {q₀ : S}
    (hbdd : ∀ q ∈ combRS_sublevel π R \ {q₀},
      BddAbove ((fun v ↦ v q) '' combQS_exist_family π R q₀)) :
    ∀ q ∈ combRS_sublevel π R \ {q₀},
      combRS_MHarmonicAt (combRS_perronSup (combQS_exist_family π R q₀)) q := by
  have := combRS_noncompactSpace hπ
  have hopen : IsOpen (combRS_sublevel π R \ {q₀}) :=
    (isOpen_ball.preimage hπ.holo.continuous).sdiff isClosed_singleton
  exact combRS_perron_mharmonic hopen ⟨_, combQS_ef_zero_mem hπ R q₀⟩
    (fun v hv ↦ hv.1) (fun v hv w hw ↦ combQS_ef_max_mem hv hw)
    (fun v hv q r hd ↦ combQS_ef_poissonMod_mem hπ hv hd) hbdd

/-- **A cut-off member with the logarithmic pole at `q₀`**: for `q₀ ∈ S_R` there are `ρ > 0`
and a member of the Perron family equal to `log ρ - log |t|` near `q₀`
(`t = chartAt ℂ q₀ - chartAt ℂ q₀ q₀`): the function `max (log ρ - log |t|, 0)` on a
coordinate disc about `q₀`, `0` elsewhere. -/
theorem combQS_ef_cut (hπ : combRS_CoverData π p) {R : ℝ} {q₀ : S}
    (hq₀S : q₀ ∈ combRS_sublevel π R) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ v ∈ combQS_exist_family π R q₀,
      ∀ᶠ q in 𝓝[≠] q₀, v q = Real.log ρ - Real.log ‖chartAt ℂ q₀ q - chartAt ℂ q₀ q₀‖ := by
  have := combRS_noncompactSpace hπ
  have hπc : Continuous π := hπ.holo.continuous
  set e := chartAt ℂ q₀ with he
  have hq : q₀ ∈ e.source := mem_chart_source ℂ q₀
  set c := e q₀ with hc
  have hSo : IsOpen (combRS_sublevel π R) := isOpen_ball.preimage hπc
  have hnear : ∀ᶠ z in 𝓝 c, z ∈ e.target ∧ e.symm z ∈ combRS_sublevel π R := by
    filter_upwards [e.open_target.mem_nhds (mem_chart_target ℂ q₀),
      (combRS_surfMax_tendsto_chart_symm q₀).eventually (hSo.mem_nhds hq₀S)] with z h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set V : Set S := e.source ∩ e ⁻¹' ball c δ with hVdef
  have hVo : IsOpen V := e.isOpen_inter_preimage isOpen_ball
  have hqV : q₀ ∈ V := by
    refine ⟨hq, Set.mem_preimage.2 ?_⟩
    rw [← hc]
    exact mem_ball_self hδ
  set ρ : ℝ := δ / 2 with hρdef
  have hρ0 : 0 < ρ := half_pos hδ
  have hρδ : ρ < δ := half_lt_self hδ
  set D : Set S := e.symm '' closedBall c ρ with hDdef
  have hDc : IsCompact D := (isCompact_closedBall c ρ).image_of_continuousOn
    (e.continuousOn_symm.mono fun z hz ↦ (hδb z (closedBall_subset_ball hρδ hz)).1)
  have hDV : D ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    have hzt := (hδb z (closedBall_subset_ball hρδ hz)).1
    refine ⟨e.map_target hzt, ?_⟩
    show e (e.symm z) ∈ ball c δ
    rw [e.right_inv hzt]
    exact closedBall_subset_ball hρδ hz
  have hDS : D ⊆ combRS_sublevel π R := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hδb z (closedBall_subset_ball hρδ hz)).2
  have hτ0 : ∀ q ∈ e.source, q ≠ q₀ → e q - c ≠ 0 := fun q hqs hqq h ↦
    hqq (e.injOn hqs hq (sub_eq_zero.1 h))
  set f : S → ℝ := fun q ↦ max (Real.log ρ - Real.log ‖e q - c‖) 0 with hfdef
  set v : S → ℝ := V.indicator f with hvdef
  have hv0 : ∀ q, 0 ≤ v q := fun q ↦ Set.indicator_nonneg (fun _ _ ↦ le_max_right _ _) q
  have hvD : ∀ q ∉ D, v q = 0 := by
    intro q hqD
    by_cases hqV : q ∈ V
    · rw [hvdef, Set.indicator_of_mem hqV]
      have hρq : ρ < ‖e q - c‖ := by
        by_contra h
        refine hqD ⟨e q, ?_, e.left_inv hqV.1⟩
        rw [mem_closedBall, dist_eq_norm]
        exact not_lt.1 h
      have h1 : Real.log ρ < Real.log ‖e q - c‖ := Real.log_lt_log hρ0 hρq
      exact max_eq_right (by linarith)
    · exact Set.indicator_of_notMem hqV f
  have hvp : ∀ᶠ q in 𝓝[≠] q₀, v q = Real.log ρ - Real.log ‖e q - c‖ := by
    have h1 : ∀ᶠ q in 𝓝 q₀, q ∈ V ∧ ‖e q - c‖ < ρ := by
      have hcont : ContinuousAt (fun q ↦ ‖e q - c‖) q₀ :=
        ((e.continuousAt hq).sub continuousAt_const).norm
      have hc0 : ‖e q₀ - c‖ < ρ := by
        rw [← hc, sub_self, norm_zero]
        exact hρ0
      have h2 : ∀ᶠ q in 𝓝 q₀, ‖e q - c‖ < ρ := hcont.eventually (gt_mem_nhds hc0)
      filter_upwards [hVo.mem_nhds hqV, h2] with q h3 h4
      exact ⟨h3, h4⟩
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h1] with q hq' hqq
    have hq0 : e q - c ≠ 0 := hτ0 q hq'.1.1 hqq
    rw [hvdef, Set.indicator_of_mem hq'.1]
    have h2 : Real.log ‖e q - c‖ < Real.log ρ := Real.log_lt_log (norm_pos_iff.2 hq0) hq'.2
    exact max_eq_left (by linarith)
  have hharm : ∀ q ∈ e.source, q ≠ q₀ →
      combRS_MHarmonicAt (fun x ↦ Real.log ρ - Real.log ‖e x - c‖) q := by
    intro q hqs hqq
    refine combRS_mharmonicAt_sub (combRS_mharmonicAt_const _ q) ?_
    have h1 : InnerProductSpace.HarmonicAt (fun z : ℂ ↦ Real.log ‖z - c‖) (e q) :=
      (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (hτ0 q hqs hqq)
    exact combRS_greenSubh_mharmonicAt_comp_chart hqs h1
  refine ⟨ρ, hρ0, v, ⟨?_, ⟨D, hDc, hDS, fun q hq' ↦ (hvD q hq'.2).le⟩,
    Real.log ρ, ?_⟩, hvp⟩
  · apply combRS_subharmonicOn_of_local_support
    · intro q hq'
      have hqp : q ≠ q₀ := hq'.2
      apply ContinuousAt.continuousWithinAt
      by_cases hqD : q ∈ D
      · have hqV := hDV hqD
        have hf : ContinuousAt f q := (continuousAt_const.sub
          (((e.continuousAt hqV.1).sub continuousAt_const).norm.log
            (norm_ne_zero_iff.2 (hτ0 q hqV.1 hqp)))).max continuousAt_const
        refine hf.congr ?_
        filter_upwards [hVo.mem_nhds hqV] with y hy
        exact (Set.indicator_of_mem hy f).symm
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hDc.isClosed.isOpen_compl.mem_nhds hqD] with y hy
        exact (hvD y hy).symm
    · intro q hq'
      rcases (hv0 q).lt_or_eq with hpos | hzero
      · have hqV : q ∈ V := by
          by_contra h
          rw [hvdef, Set.indicator_of_notMem h] at hpos
          exact lt_irrefl _ hpos
        have hfq : v q = f q := Set.indicator_of_mem hqV f
        have hpos' : 0 < Real.log ρ - Real.log ‖e q - c‖ := by
          by_contra h
          have hf0 : f q = 0 := max_eq_right (not_lt.1 h)
          rw [hfq, hf0] at hpos
          exact lt_irrefl _ hpos
        refine ⟨fun x ↦ Real.log ρ - Real.log ‖e x - c‖, hharm q hqV.1 hq'.2, ?_, ?_⟩
        · rw [hfq]
          exact (max_eq_left hpos'.le).symm
        · filter_upwards [hVo.mem_nhds hqV] with x hx
          rw [hvdef, Set.indicator_of_mem hx]
          exact le_max_left _ _
      · exact ⟨fun _ ↦ 0, combRS_mharmonicAt_const 0 q, hzero, Eventually.of_forall hv0⟩
  · filter_upwards [hvp] with q hq'
    rw [hq', sub_add_cancel]

/-- **Existence of the Green function from a barrier.** Let `S_R` be preconnected, `q₀ ∈ S_R`,
`Z ⊆ S_R` a finite set containing `q₀`, and `β` harmonic and nonnegative on `S_R \ Z`, with
boundary values `0` at `∂S_R`, tending to `+∞` at every point of `Z`, and with
`|β + n log |t|| ≤ K` near `q₀` for some `n ≥ 1` (`t` the chart coordinate centred at `q₀`).
Then there is a positive Dirichlet Green function of `S_R` with pole `q₀`. -/
theorem combQS_exist_of_barrier (hπ : combRS_CoverData π p) {R : ℝ}
    (hconn : IsPreconnected (combRS_sublevel π R)) {q₀ : S}
    (hq₀ : q₀ ∈ combRS_sublevel π R) {β : S → ℝ} {Z : Set S} (hZ : Z.Finite)
    (hZU : Z ⊆ combRS_sublevel π R) (hq₀Z : q₀ ∈ Z)
    (hβh : ∀ x ∈ combRS_sublevel π R \ Z, combRS_MHarmonicAt β x)
    (hβ0 : ∀ x ∈ combRS_sublevel π R \ Z, 0 ≤ β x)
    (hβb : ∀ x ∈ frontier (combRS_sublevel π R),
      Tendsto β (𝓝[combRS_sublevel π R] x) (𝓝 0))
    (hβZ : ∀ z ∈ Z, Tendsto β (𝓝[≠] z) atTop) {n : ℕ} (hn : 1 ≤ n) {K : ℝ}
    (hβq : ∀ᶠ q in 𝓝[≠] q₀,
      |β q + n * Real.log ‖chartAt ℂ q₀ q - chartAt ℂ q₀ q₀‖| ≤ K) :
    ∃ g : S → ℝ, combQX_IsGreenAt π R q₀ g := by
  have := combRS_noncompactSpace hπ
  have hπc : Continuous π := hπ.holo.continuous
  obtain ⟨ρ, hρ, vc, hvc, hvcp⟩ := combQS_ef_cut hπ hq₀
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set e := chartAt ℂ q₀ with he
  have hq : q₀ ∈ e.source := mem_chart_source ℂ q₀
  set c := e q₀ with hc
  set U : Set S := combRS_sublevel π R \ {q₀} with hUdef
  have hSo : IsOpen (combRS_sublevel π R) := isOpen_ball.preimage hπc
  have hUo : IsOpen U := hSo.sdiff isClosed_singleton
  set g : S → ℝ := combRS_perronSup (combQS_exist_family π R q₀) with hgdef
  have h0F := combQS_ef_zero_mem hπ R q₀
  have hle : ∀ v ∈ combQS_exist_family π R q₀, ∀ x ∈ combRS_sublevel π R \ Z,
      v x ≤ β x / n :=
    fun v hv ↦ combQS_ef_le_barrier hπ hZ hZU hq₀Z hβh hβ0 hβZ hn hβq hv
  have hbdd := combQS_ef_bddAbove hπ hZ (B := fun x ↦ β x / n)
    (fun x hx ↦ (combRS_continuousAt_of_mharmonicAt (hβh x hx)).div_const _) hle
  have hgv : ∀ v ∈ combQS_exist_family π R q₀, ∀ q ∈ U, v q ≤ g q := fun v hv q hq' ↦
    le_csSup (hbdd q hq') ⟨v, hv, rfl⟩
  have hg0 : ∀ q ∈ U, 0 ≤ g q := fun q hq' ↦ hgv _ h0F q hq'
  have hgB : ∀ q ∈ combRS_sublevel π R \ Z, g q ≤ β q / n :=
    fun q hq' ↦ csSup_le ⟨_, ⟨_, h0F, rfl⟩⟩ (by
      rintro _ ⟨v, hv, rfl⟩
      exact hle v hv q hq')
  have hharm : ∀ q ∈ U, combRS_MHarmonicAt g q := combQS_ef_perron_mharmonic hπ hbdd
  -- the two-sided bound `g = -log |t| + O(1)` near `q₀`
  have hlowS : ∀ᶠ q in 𝓝[≠] q₀, Real.log ρ - Real.log ‖e q - c‖ ≤ g q := by
    filter_upwards [hvcp, self_mem_nhdsWithin, nhdsWithin_le_nhds (hSo.mem_nhds hq₀)]
      with q hq' hqq hqS
    rw [← hq']
    exact hgv vc hvc q ⟨hqS, hqq⟩
  have hnearZ : ∀ᶠ q in 𝓝[≠] q₀, q ∈ combRS_sublevel π R \ Z := by
    have hcl : IsClosed (Z \ {q₀}) := (hZ.sdiff (t := {q₀})).isClosed
    have h1 : ∀ᶠ q in 𝓝 q₀, q ∉ Z \ {q₀} :=
      hcl.isOpen_compl.mem_nhds fun h ↦ h.2 (Set.mem_singleton q₀)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1,
      nhdsWithin_le_nhds (hSo.mem_nhds hq₀)] with q hqq hqZ hqS
    exact ⟨hqS, fun h ↦ hqZ ⟨h, hqq⟩⟩
  have hupS : ∀ᶠ q in 𝓝[≠] q₀, g q + Real.log ‖e q - c‖ ≤ K / n := by
    filter_upwards [hβq, hnearZ] with q hqK hqS
    have h1 := hgB q hqS
    have h2 : β q ≤ K - n * Real.log ‖e q - c‖ := by
      linarith [le_abs_self (β q + n * Real.log ‖e q - c‖)]
    have h3 : β q / n ≤ (K - n * Real.log ‖e q - c‖) / n :=
      div_le_div_of_nonneg_right h2 hn0.le
    have h4 : (K - n * Real.log ‖e q - c‖) / n = K / n - Real.log ‖e q - c‖ := by
      field_simp
    linarith
  -- transport to the chart at `q₀`
  have hsymm : Tendsto e.symm (𝓝[≠] c) (𝓝[≠] q₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(combRS_surfMax_tendsto_chart_symm q₀).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (e.open_target.mem_nhds (mem_chart_target ℂ q₀))] with z hz0 hzt h
    apply hz0
    show z = c
    rw [← e.right_inv hzt, h]
  set u0 : ℂ → ℝ := fun z ↦ g (e.symm z) + Real.log ‖z - c‖ with hu0def
  have hP : ∀ᶠ z in 𝓝[≠] c, z ∈ e.target ∧ e.symm z ∈ U ∧ Real.log ρ ≤ u0 z ∧
      u0 z ≤ K / n := by
    filter_upwards [nhdsWithin_le_nhds (e.open_target.mem_nhds (mem_chart_target ℂ q₀)),
      hsymm.eventually hlowS, hsymm.eventually hupS, hsymm.eventually self_mem_nhdsWithin,
      hsymm.eventually (nhdsWithin_le_nhds (hSo.mem_nhds hq₀))] with z hzt hlo hup hne hS
    have hez : e (e.symm z) = z := e.right_inv hzt
    rw [hez] at hlo hup
    refine ⟨hzt, ⟨hS, hne⟩, ?_, ?_⟩
    · simp only [hu0def]
      linarith
    · exact hup
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhdsWithin_iff.1 hP
  have hharm₁ : ∀ z ∈ ball c δ₁, z ≠ c → InnerProductSpace.HarmonicAt u0 z := by
    intro z hz hzc
    obtain ⟨hzt, hzU, -, -⟩ := hball ⟨hz, hzc⟩
    have hs : ∀ᶠ w in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm w := by
      filter_upwards [e.open_target.mem_nhds hzt] with w hw
      exact mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ q₀) hw
    have h1 : InnerProductSpace.HarmonicAt (g ∘ e.symm) z :=
      combRS_harmonicAt_comp_mharmonic g e.symm z hs (hharm _ hzU)
    have h2 : InnerProductSpace.HarmonicAt (fun y : ℂ ↦ Real.log ‖y - c‖) z :=
      (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (sub_ne_zero.2 hzc)
    exact h1.add h2
  obtain ⟨w, hw, hwu⟩ := combRS_harmonic_removable hharm₁
    ⟨|Real.log ρ| + |K / n|, fun z hz hzc ↦ by
      obtain ⟨-, -, h1, h2⟩ := hball ⟨hz, hzc⟩
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.log ρ), abs_nonneg (K / n)]
      · linarith [le_abs_self (K / n), abs_nonneg (Real.log ρ)]⟩
  refine ⟨g, fun q hq' hqq ↦ hharm q ⟨hq', hqq⟩, ?_, ?_, w ∘ e, ?_, ?_⟩
  · -- positivity by the strong minimum principle
    have hgc : ContinuousOn g U := fun q hq' ↦
      (combRS_continuousAt_of_mharmonicAt (hharm q hq')).continuousWithinAt
    obtain ⟨z₁, hz₁, hz₁0⟩ : ∃ z₁ : ℂ, z₁ ∈ ball c (min δ₁ ρ) ∧ z₁ ≠ c := by
      have h0' : ∀ᶠ z in 𝓝[≠] c, z ∈ ball c (min δ₁ ρ) :=
        nhdsWithin_le_nhds (ball_mem_nhds c (lt_min hδ₁ hρ))
      exact (h0'.and self_mem_nhdsWithin).exists
    obtain ⟨-, hq₁U, hz₁low, -⟩ := hball ⟨ball_subset_ball (min_le_left _ _) hz₁, hz₁0⟩
    have hgpos₁ : 0 < g (e.symm z₁) := by
      have hz₁ρ : ‖z₁ - c‖ < ρ := by
        have := (mem_ball.1 hz₁).trans_le (min_le_right _ _)
        rwa [dist_eq_norm] at this
      have h2 : Real.log ‖z₁ - c‖ < Real.log ρ :=
        Real.log_lt_log (norm_pos_iff.2 (sub_ne_zero.2 hz₁0)) hz₁ρ
      simp only [hu0def] at hz₁low
      linarith
    have hpre : IsPreconnected U :=
      combRS_surfMax_isPreconnected_diff_singleton hSo hconn hq₀
    have hsub : U ⊆ U ∩ g ⁻¹' Set.Ioi 0 := by
      refine hpre.subset_left_of_subset_union
        (hgc.isOpen_inter_preimage hUo isOpen_Ioi) isOpen_setOfPred_eventually_nhds
        (v := {x | ∀ᶠ y in 𝓝 x, g y = 0}) ?_ ?_ ⟨e.symm z₁, hq₁U, hq₁U, hgpos₁⟩
      · rw [Set.disjoint_left]
        rintro x ⟨-, hx⟩ hx'
        have hx0 : g x = 0 := hx'.self_of_nhds
        simp only [Set.mem_preimage, Set.mem_Ioi, hx0, lt_irrefl] at hx
      · intro x hx
        rcases (hg0 x hx).lt_or_eq with hlt | heq
        · exact Or.inl ⟨hx, hlt⟩
        · right
          have hloc : IsLocalMax (fun y ↦ -1 * g y) x := by
            filter_upwards [hUo.mem_nhds hx] with y hy
            have := hg0 y hy
            rw [← heq]
            linarith
          have h1 := combRS_greenSubh_eventually_eq_of_isLocalMax
            (combRS_mharmonicAt_const_mul (-1) (hharm x hx)) hloc
          show ∀ᶠ y in 𝓝 x, g y = 0
          filter_upwards [h1] with y hy
          rw [← heq] at hy
          linarith
    exact fun q hq' hqq ↦ (hsub ⟨hq', hqq⟩).2
  · -- boundary values
    intro q₁ hq₁
    have hq₁S : q₁ ∉ combRS_sublevel π R := by
      have h1 := hq₁
      rw [hSo.frontier_eq] at h1
      exact h1.2
    have hq₁Z : q₁ ∉ Z := fun h ↦ hq₁S (hZU h)
    have hB : Tendsto (fun q ↦ β q / n) (𝓝[combRS_sublevel π R] q₁) (𝓝 0) := by
      have h1 := (hβb q₁ hq₁).div_const (n : ℝ)
      rwa [zero_div] at h1
    have hev : ∀ᶠ q in 𝓝[combRS_sublevel π R] q₁, q ∈ combRS_sublevel π R \ Z := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hZ.isClosed.isOpen_compl.mem_nhds hq₁Z)] with q hq' hqZ
      exact ⟨hq', hqZ⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB ?_ ?_
    · filter_upwards [hev] with q hq'
      exact hg0 q ⟨hq'.1, fun h ↦ hq'.2 (by rw [Set.mem_singleton_iff.1 h]; exact hq₀Z)⟩
    · filter_upwards [hev] with q hq' using hgB q hq'
  · exact combRS_greenSubh_mharmonicAt_comp_chart hq (hw c (mem_ball_self hδ₁))
  · have h1 : ∀ᶠ q in 𝓝 q₀, q ∈ e.source ∧ e q ∈ ball c δ₁ := by
      filter_upwards [e.open_source.mem_nhds hq,
        (e.continuousAt hq).preimage_mem_nhds (ball_mem_nhds c hδ₁)] with q h1 h2
      exact ⟨h1, h2⟩
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h1] with q hq' hqq
    have hzc : e q ≠ c := fun h ↦ hqq (e.injOn hq'.1 hq h)
    have h2 := hwu (e q) hq'.2 hzc
    show g q = -Real.log ‖e q - c‖ + w (e q)
    rw [h2]
    simp only [hu0def, e.left_inv hq'.1]
    ring

end

end Ising3D
