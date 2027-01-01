import Ising.PaperI.ComplexAnalysis.GreenFunctions.Definitions

/-!
# Green functions with poles on the fibre over `0`: the weighted Perron family

Helpers for `combQX_green_exists_at` (`CombQXGreenExist.lean`; audit GNp2, the Green functions
`g_R(·, p_i)` of `manuscript/ising_obstructions_combined.tex` l.2445-2449). The pole `q₀` is an
arbitrary point of `π⁻¹(0)`, possibly ramified, so `π` is no coordinate at `q₀`; the chart
coordinate `t = chartAt ℂ q₀ - chartAt ℂ q₀ q₀` is used instead.

* `combQX_ge_local_form`: `π = tⁿ · unit` near `q₀` for some `n ≥ 1`, read as
  `|log |π| - n log |t|| ≤ K` on a punctured neighbourhood of `q₀`.
* `combQX_ge_family π q₀ R a`: the Perron family with weight `a` (used with `a = 1/n`):
  continuous subharmonic `v` on `S_R \ {q₀}`, `≤ 0` off a compact subset of `S_R`, with
  `v + a log |π| ≤ C` near `q₀` (equivalently `v + log |t| ≤ C'`, by the local form).
* The Perron axioms: `combQX_ge_zero_mem`, `combQX_ge_max_mem`, `combQX_ge_poissonMod_mem`,
  pointwise boundedness `combQX_ge_bddAbove` through the barrier bound
  `combQX_ge_le_log`: `v ≤ a log (R/|π|)` (as `combRS_greenFamily_le_log`, the factor `a`
  inserted); `combQX_ge_perron_mharmonic` (Perron's lemma `combRS_perron_mharmonic`).
* `combQX_ge_cut`: a member equal to `log ρ - log |t|` near `q₀` (cut off in the chart at
  `q₀`, `combRS_subharmonicOn_of_local_support`).
-/

set_option autoImplicit false

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

section Defs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The Perron family of the Green function of `S_R` with pole `q₀` and weight `a`: continuous
subharmonic functions `v` on `S_R \ {q₀}` that are `≤ 0` outside a compact subset of `S_R` and
satisfy `v + a log |π| ≤ C` near `q₀`. -/
def combQX_ge_family (π : S → ℂ) (q₀ : S) (R a : ℝ) : Set (S → ℝ) :=
  {v | combRS_SubharmonicOn v (combRS_sublevel π R \ {q₀}) ∧
    (∃ K : Set S, IsCompact K ∧ K ⊆ combRS_sublevel π R ∧
      ∀ q ∈ combRS_sublevel π R \ K, v q ≤ 0) ∧
    ∃ C : ℝ, ∀ᶠ q in 𝓝[≠] q₀, v q + a * Real.log ‖π q‖ ≤ C}

end Defs

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {π : S → ℂ} {p : S}

omit [T2Space S] [ConnectedSpace S] in
/-- **Local normal form of `π` at a point of the fibre over `0`**: `π = tⁿ · unit` in the chart
coordinate `t = chartAt ℂ q₀ - chartAt ℂ q₀ q₀`, so for some `n ≥ 1` and `K`, on a punctured
neighbourhood of `q₀`, `π ≠ 0` and `|log |π| - n log |t|| ≤ K`. -/
theorem combQX_ge_local_form (hπ : combRS_CoverData π p) {q₀ : S} (h0 : π q₀ = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ K : ℝ, ∀ᶠ q in 𝓝[≠] q₀, π q ≠ 0 ∧
      |Real.log ‖π q‖ - n * Real.log ‖chartAt ℂ q₀ q - chartAt ℂ q₀ q₀‖| ≤ K := by
  set e := chartAt ℂ q₀ with he
  have hq : q₀ ∈ e.source := mem_chart_source ℂ q₀
  set c := e q₀ with hc
  set F : ℂ → ℂ := π ∘ e.symm with hF
  have hFa : AnalyticAt ℂ F c :=
    combRS_surfMax_analyticAt_chart hπ.holo q₀ (mem_chart_target ℂ q₀)
  have hFc : F c = 0 := by simp [hF, hc, e.left_inv hq, h0]
  have hnz : ¬ ∀ᶠ z in 𝓝 c, F z = 0 := by
    intro h
    apply combRS_surfMax_not_eventually_const hπ q₀
    refine combRS_surfMax_eventually_of_chart (f := π) (P := fun y ↦ y = π q₀) ?_
    filter_upwards [h] with z hz
    rw [h0]
    exact hz
  obtain ⟨n, g, hga, hgc, hFg⟩ := hFa.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hnz
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have h1 := hFg.self_of_nhds
      simp only [pow_zero, one_smul] at h1
      exact absurd (h1 ▸ hFc) hgc
    · exact h
  set m : ℝ := ‖g c‖ with hm
  have hm0 : 0 < m := norm_pos_iff.2 hgc
  have hg1 : ∀ᶠ z in 𝓝 c, m / 2 < ‖g z‖ ∧ ‖g z‖ < 2 * m := by
    have hgc' : ContinuousAt (fun z ↦ ‖g z‖) c := hga.continuousAt.norm
    exact (hgc'.eventually (lt_mem_nhds (by linarith))).and
      (hgc'.eventually (gt_mem_nhds (by linarith)))
  refine ⟨n, hn, |Real.log (m / 2)| + |Real.log (2 * m)|, ?_⟩
  have hev : ∀ᶠ q in 𝓝 q₀, q ∈ e.source ∧ (F (e q) = (e q - c) ^ n • g (e q) ∧
      (m / 2 < ‖g (e q)‖ ∧ ‖g (e q)‖ < 2 * m)) := by
    filter_upwards [e.open_source.mem_nhds hq,
      (e.continuousAt hq).eventually (hFg.and hg1)] with q h1 h2
    exact ⟨h1, h2⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hev] with q ⟨hqs, hqF, hg1, hg2⟩ hqq
  have hzc : e q - c ≠ 0 := by
    intro h
    exact hqq (e.injOn hqs hq (sub_eq_zero.1 h))
  have hπq : π q = (e q - c) ^ n * g (e q) := by
    rw [← smul_eq_mul, ← hqF]
    simp [hF, e.left_inv hqs]
  have hgq0 : g (e q) ≠ 0 := norm_pos_iff.1 (by linarith)
  have hπ0 : π q ≠ 0 := by
    rw [hπq]
    exact mul_ne_zero (pow_ne_zero _ hzc) hgq0
  refine ⟨hπ0, ?_⟩
  rw [hπq, norm_mul, norm_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.2 hzc))
    (norm_ne_zero_iff.2 hgq0), Real.log_pow]
  have hl1 : Real.log (m / 2) < Real.log ‖g (e q)‖ := Real.log_lt_log (by positivity) hg1
  have hl2 : Real.log ‖g (e q)‖ < Real.log (2 * m) := Real.log_lt_log (by linarith) hg2
  rw [show (n : ℝ) * Real.log ‖e q - c‖ + Real.log ‖g (e q)‖ - n * Real.log ‖e q - c‖ =
    Real.log ‖g (e q)‖ by ring, abs_le]
  constructor
  · linarith [neg_abs_le (Real.log (m / 2)), abs_nonneg (Real.log (2 * m))]
  · linarith [le_abs_self (Real.log (2 * m)), abs_nonneg (Real.log (m / 2))]

omit [T2Space S] in
/-- The zero function belongs to the weighted Perron family (`a ≥ 0`). -/
theorem combQX_ge_zero_mem (hπ : combRS_CoverData π p) {q₀ : S} (h0 : π q₀ = 0) (R : ℝ)
    {a : ℝ} (ha : 0 ≤ a) : (fun _ ↦ (0 : ℝ)) ∈ combQX_ge_family π q₀ R a := by
  have := combRS_noncompactSpace hπ
  refine ⟨combRS_subharmonicOn_of_mharmonic continuousOn_const
    (fun q _ ↦ combRS_mharmonicAt_const 0 q), ⟨∅, isCompact_empty, Set.empty_subset _,
    fun _ _ ↦ le_rfl⟩, 0, ?_⟩
  have h1 : ∀ᶠ q in 𝓝 q₀, ‖π q‖ < 1 := by
    refine (hπ.holo.continuous.continuousAt (x := q₀)).norm.eventually (gt_mem_nhds ?_)
    show ‖π q₀‖ < 1
    rw [h0, norm_zero]
    exact one_pos
  filter_upwards [nhdsWithin_le_nhds h1] with q hq
  rw [zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos ha (Real.log_nonpos (norm_nonneg _) hq.le)

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- The weighted Perron family is closed under pointwise maximum. -/
theorem combQX_ge_max_mem {q₀ : S} {R a : ℝ} {v w : S → ℝ}
    (hv : v ∈ combQX_ge_family π q₀ R a) (hw : w ∈ combQX_ge_family π q₀ R a) :
    (fun q ↦ max (v q) (w q)) ∈ combQX_ge_family π q₀ R a := by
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

/-- The weighted Perron family is closed under Poisson modification on admissible discs of
`S_R \ {q₀}`. -/
theorem combQX_ge_poissonMod_mem (hπ : combRS_CoverData π p) {q₀ : S} {R a : ℝ} {v : S → ℝ}
    (hv : v ∈ combQX_ge_family π q₀ R a) {q : S} {r : ℝ}
    (hd : combRS_AdmDisc (combRS_sublevel π R \ {q₀}) q r) :
    combRS_poissonMod v q r ∈ combQX_ge_family π q₀ R a := by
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
/-- **A bound near the fibre over `0`.** Every member `v` of the weighted Perron family
(`a ≥ 0`) satisfies `v + a log |π| ≤ C` on `0 < |π| < ε₀` for some `C` and `ε₀ > 0`: near `q₀`
by the defining bound, near the other (finitely many) points of `π⁻¹(0)` by continuity of `v`,
and `π` is a closed map. -/
theorem combQX_ge_near_zero (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R) {q₀ : S}
    (h0 : π q₀ = 0) {a : ℝ} (ha : 0 ≤ a) {v : S → ℝ} (hv : v ∈ combQX_ge_family π q₀ R a) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧
      ∀ q : S, ‖π q‖ < ε₀ → π q ≠ 0 → v q + a * Real.log ‖π q‖ ≤ C := by
  obtain ⟨hvs, -, C₀, hC₀⟩ := hv
  have hπc : Continuous π := hπ.holo.continuous
  have hUo : IsOpen (combRS_sublevel π R \ {q₀}) :=
    (isOpen_ball.preimage hπc).sdiff isClosed_singleton
  obtain ⟨d, hd⟩ := hπ.finDeg
  have hZ : (π ⁻¹' {0}).Finite := Set.finite_of_encard_le_coe (hd 0)
  have hloc : ∀ z ∈ π ⁻¹' {0}, ∀ᶠ C in atTop, ∀ᶠ q in 𝓝 z,
      π q ≠ 0 → v q + a * Real.log ‖π q‖ ≤ C := by
    intro z hz
    have hz0 : π z = 0 := hz
    by_cases hzp : z = q₀
    · subst hzp
      filter_upwards [eventually_ge_atTop C₀] with C hC
      rw [eventually_nhdsWithin_iff] at hC₀
      filter_upwards [hC₀] with q hq hq0
      exact (hq fun h ↦ hq0 (by rw [Set.mem_singleton_iff.1 h]; exact hz0)).trans hC
    · have hzU : z ∈ combRS_sublevel π R \ {q₀} :=
        ⟨by simp [combRS_sublevel, hz0, hR], hzp⟩
      have hcont : ContinuousAt v z := hvs.1.continuousAt (hUo.mem_nhds hzU)
      have hsmall : ∀ᶠ q in 𝓝 z, ‖π q‖ < 1 := by
        refine (hπc.continuousAt (x := z)).norm.eventually (gt_mem_nhds ?_)
        show ‖π z‖ < 1
        rw [hz0, norm_zero]
        exact one_pos
      filter_upwards [eventually_ge_atTop (v z + 1)] with C hC
      filter_upwards [hcont.eventually (gt_mem_nhds (lt_add_one (v z))), hsmall]
        with q hq hq1 _
      have : a * Real.log ‖π q‖ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha (Real.log_nonpos (norm_nonneg _) hq1.le)
      linarith
  obtain ⟨C, hC⟩ := ((hZ.eventually_all).2 hloc).exists
  have hN : ∀ᶠ q in 𝓝ˢ (π ⁻¹' {0}), π q ≠ 0 → v q + a * Real.log ‖π q‖ ≤ C :=
    eventually_nhdsSet_iff_forall.2 hC
  have hcm : ∀ᶠ q in comap π (𝓝 0), π q ≠ 0 → v q + a * Real.log ‖π q‖ ≤ C :=
    hπ.proper.isClosedMap.comap_nhds_le (y := 0) hN
  rw [Filter.eventually_comap] at hcm
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.1 hcm
  exact ⟨C, ε₀, hε₀, fun q hq hq0 ↦ hball (by simpa using hq) q rfl hq0⟩

omit [ConnectedSpace S] in
/-- **The barrier bound** `v ≤ a log (R/|π|)` for every member of the weighted Perron family
(`a > 0`): comparison with `(1 + δ) a log (R/|π|)` on `{ε < |π| < R'}`, then `δ → 0`. -/
theorem combQX_ge_le_log (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R) {q₀ : S}
    (h0 : π q₀ = 0) {a : ℝ} (ha : 0 < a) {v : S → ℝ} (hv : v ∈ combQX_ge_family π q₀ R a) :
    ∀ x ∈ combRS_sublevel π R, π x ≠ 0 → v x ≤ a * (Real.log R - Real.log ‖π x‖) := by
  intro x hx hx0
  obtain ⟨C, ε₀, hε₀, hC⟩ := combQX_ge_near_zero hπ hR h0 ha.le hv
  obtain ⟨hvs, ⟨K, hK, hKR, hK0⟩, -⟩ := hv
  have hπc : Continuous π := hπ.holo.continuous
  have hxR : ‖π x‖ < R := mem_ball_zero_iff.1 hx
  have hxpos : 0 < ‖π x‖ := norm_pos_iff.2 hx0
  obtain ⟨R', hR'R, hxR', hKR'⟩ :
      ∃ R' : ℝ, R' < R ∧ ‖π x‖ < R' ∧ ∀ q ∈ K, ‖π q‖ < R' := by
    obtain ⟨m, hm, hmax⟩ := (hK.insert x).exists_isMaxOn (Set.insert_nonempty x K)
      hπc.norm.continuousOn
    have hmR : ‖π m‖ < R := by
      rcases hm with rfl | hm
      · exact hxR
      · exact mem_ball_zero_iff.1 (hKR hm)
    have hle : ∀ q ∈ insert x K, ‖π q‖ ≤ ‖π m‖ := fun q hq ↦ hmax hq
    refine ⟨(‖π m‖ + R) / 2, by linarith, ?_, fun q hq ↦ ?_⟩
    · linarith [hle x (Set.mem_insert x K)]
    · linarith [hle q (Set.mem_insert_of_mem x hq)]
  have hR'pos : 0 < R' := hxpos.trans hxR'
  set B₀ : ℝ := Real.log R - Real.log ‖π x‖ with hB₀def
  have hB₀ : 0 < B₀ := sub_pos.2 (Real.log_lt_log hxpos hxR)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set δ : ℝ := η / (a * B₀) with hδdef
  have hδ : 0 < δ := div_pos hη (mul_pos ha hB₀)
  set ε : ℝ := min (min (ε₀ / 2) (‖π x‖ / 2))
    (Real.exp (((1 + δ) * a * Real.log R - C) / (δ * a))) with hεdef
  have hε : 0 < ε := lt_min (lt_min (half_pos hε₀) (half_pos hxpos)) (Real.exp_pos _)
  have hεε₀ : ε < ε₀ :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₀))
  have hεq : ε < ‖π x‖ :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hxpos))
  have hεlog : δ * a * Real.log ε ≤ (1 + δ) * a * Real.log R - C := by
    have h1 : Real.log ε ≤ ((1 + δ) * a * Real.log R - C) / (δ * a) := by
      have := Real.log_le_log hε (min_le_right _ _)
      rwa [Real.log_exp] at this
    have hδa : 0 < δ * a := mul_pos hδ ha
    calc δ * a * Real.log ε ≤ δ * a * (((1 + δ) * a * Real.log R - C) / (δ * a)) :=
          mul_le_mul_of_nonneg_left h1 hδa.le
      _ = (1 + δ) * a * Real.log R - C := by field_simp
  set W : Set S := π ⁻¹' {z : ℂ | ε < ‖z‖ ∧ ‖z‖ < R'} with hWdef
  have hWo : IsOpen W :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).preimage hπc
  have hWcl : closure W ⊆ π ⁻¹' {z : ℂ | ε ≤ ‖z‖ ∧ ‖z‖ ≤ R'} :=
    closure_minimal (fun q hq ↦ ⟨hq.1.le, hq.2.le⟩)
      (((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)).preimage hπc)
  have hWc : IsCompact (closure W) :=
    (hπ.proper.isCompact_preimage (isCompact_closedBall (0 : ℂ) R')).of_isClosed_subset
      isClosed_closure fun q hq ↦ mem_closedBall_zero_iff.2 (hWcl hq).2
  have hne : ∀ q ∈ closure W, π q ≠ 0 := fun q hq h0' ↦ by
    have h1 := (hWcl hq).1
    rw [h0', norm_zero] at h1
    linarith
  have hWU : closure W ⊆ combRS_sublevel π R \ {q₀} := fun q hq ↦
    ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt (hWcl hq).2 hR'R),
      fun hqp ↦ hne q hq (by rw [Set.mem_singleton_iff.1 hqp]; exact h0)⟩
  set h : S → ℝ := fun q ↦ ((1 + δ) * a) * (Real.log R - Real.log ‖π q‖) with hhdef
  have hhc : ContinuousOn h (closure W) := fun q hq ↦
    (continuousAt_const.mul (continuousAt_const.sub
      (hπc.continuousAt.norm.log (norm_ne_zero_iff.2 (hne q hq))))).continuousWithinAt
  have hhh : ∀ q ∈ W, combRS_MHarmonicAt h q := fun q hq ↦
    combRS_mharmonicAt_const_mul ((1 + δ) * a)
      (combRS_mharmonicAt_sub (combRS_mharmonicAt_const _ q)
        (combRS_mharmonicAt_log_norm π q (Eventually.of_forall fun x ↦ hπ.holo x)
          (hne q (subset_closure hq))))
  have hfr : ∀ q ∈ frontier W, v q ≤ h q := by
    intro q hq
    rw [hWo.frontier_eq] at hq
    obtain ⟨h1, h2⟩ := hWcl hq.1
    have h3 : ¬ (ε < ‖π q‖ ∧ ‖π q‖ < R') := hq.2
    by_cases hqR' : ‖π q‖ < R'
    · have hqε : ‖π q‖ = ε := le_antisymm (not_lt.1 fun h ↦ h3 ⟨h, hqR'⟩) h1
      have h4 := hC q (hqε ▸ hεε₀) (hne q hq.1)
      rw [hqε] at h4
      have h5 : h q = (1 + δ) * a * Real.log R - a * Real.log ε - δ * a * Real.log ε := by
        simp only [hhdef, hqε]
        ring
      rw [h5]
      linarith
    · have hqR'eq : ‖π q‖ = R' := le_antisymm h2 (not_lt.1 hqR')
      have hqK : q ∉ K := fun hqK ↦ hqR' (hKR' q hqK)
      have h4 := hK0 q ⟨(hWU hq.1).1, hqK⟩
      have h5 : 0 ≤ h q := by
        simp only [hhdef, hqR'eq]
        exact mul_nonneg (mul_nonneg (by linarith) ha.le)
          (sub_nonneg.2 (Real.log_le_log hR'pos hR'R.le))
      linarith
  have key := hvs.2 W hWo hWc hWU h hhc hhh hfr x ⟨hεq, hxR'⟩
  have hkey : h x = a * B₀ + η := by
    simp only [hhdef, hδdef]
    field_simp
    ring
  linarith

omit [ConnectedSpace S] in
/-- The weighted Perron family (`a > 0`) is pointwise bounded above on `S_R \ {q₀}`. -/
theorem combQX_ge_bddAbove (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R) {q₀ : S}
    (h0 : π q₀ = 0) {a : ℝ} (ha : 0 < a) :
    ∀ q ∈ combRS_sublevel π R \ {q₀},
      BddAbove ((fun v ↦ v q) '' combQX_ge_family π q₀ R a) := by
  intro q hq
  have := ChartedSpace.locallyCompactSpace ℂ S
  have hπc : Continuous π := hπ.holo.continuous
  have hUo : IsOpen (combRS_sublevel π R \ {q₀}) :=
    (isOpen_ball.preimage hπc).sdiff isClosed_singleton
  obtain ⟨d, hd⟩ := hπ.finDeg
  have hZ : (π ⁻¹' {0} \ {q}).Finite := (Set.finite_of_encard_le_coe (hd 0)).sdiff
  have hU'o : IsOpen ((combRS_sublevel π R \ {q₀}) \ (π ⁻¹' {0} \ {q})) :=
    hUo.sdiff hZ.isClosed
  obtain ⟨O, hO, hqO, hOU, hOc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := q)) hU'o
    (Set.singleton_subset_iff.2 ⟨hq, fun h ↦ h.2 (Set.mem_singleton q)⟩)
  have hqO' : q ∈ O := hqO (Set.mem_singleton q)
  have hfr : ∀ y ∈ frontier O, y ∈ combRS_sublevel π R ∧ π y ≠ 0 := by
    intro y hy
    rw [hO.frontier_eq] at hy
    have h1 := hOU hy.1
    refine ⟨h1.1.1, fun h0' ↦ h1.2 ⟨h0', fun hyq ↦ hy.2 ?_⟩⟩
    rw [Set.mem_singleton_iff.1 hyq]
    exact hqO'
  have hBc : ContinuousOn (fun y ↦ a * (Real.log R - Real.log ‖π y‖)) (frontier O) :=
    fun y hy ↦ (continuousAt_const.mul (continuousAt_const.sub (hπc.continuousAt.norm.log
      (norm_ne_zero_iff.2 (hfr y hy).2)))).continuousWithinAt
  obtain ⟨M, hM⟩ :=
    (hOc.of_isClosed_subset isClosed_frontier frontier_subset_closure).bddAbove_image hBc
  refine ⟨M, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hv.1.2 O hO hOc (hOU.trans Set.sdiff_subset) (fun _ ↦ M) continuousOn_const
    (fun y _ ↦ combRS_mharmonicAt_const M y)
    (fun y hy ↦ (combQX_ge_le_log hπ hR h0 ha hv y (hfr y hy).1 (hfr y hy).2).trans
      (hM ⟨y, hy, rfl⟩)) q hqO'

/-- **A cut-off member with the logarithmic pole at `q₀`**: if `|log |π| - n log |t|| ≤ K` near
`q₀` (`t = chartAt ℂ q₀ - chartAt ℂ q₀ q₀`, `n ≥ 1`), then for every `R > 0` there are `ρ > 0`
and a member of the family with weight `1/n` equal to `log ρ - log |t|` near `q₀`: the function
`max (log ρ - log |t|, 0)` on a coordinate disc about `q₀`, `0` elsewhere. -/
theorem combQX_ge_cut (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R) {q₀ : S}
    (h0 : π q₀ = 0) {n : ℕ} (hn : 1 ≤ n) {K : ℝ}
    (hK : ∀ᶠ q in 𝓝[≠] q₀, π q ≠ 0 ∧
      |Real.log ‖π q‖ - n * Real.log ‖chartAt ℂ q₀ q - chartAt ℂ q₀ q₀‖| ≤ K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ v ∈ combQX_ge_family π q₀ R (1 / n),
      ∀ᶠ q in 𝓝[≠] q₀, v q = Real.log ρ - Real.log ‖chartAt ℂ q₀ q - chartAt ℂ q₀ q₀‖ := by
  have := combRS_noncompactSpace hπ
  have hπc : Continuous π := hπ.holo.continuous
  set e := chartAt ℂ q₀ with he
  have hq : q₀ ∈ e.source := mem_chart_source ℂ q₀
  set c := e q₀ with hc
  have hSo : IsOpen (combRS_sublevel π R) := isOpen_ball.preimage hπc
  have hq₀S : q₀ ∈ combRS_sublevel π R := by
    show π q₀ ∈ ball (0 : ℂ) R
    rw [h0]
    exact mem_ball_self hR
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
    Real.log ρ + K / n, ?_⟩, hvp⟩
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
  · filter_upwards [hvp, hK] with q hq' hqK
    rw [hq']
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : Real.log ‖π q‖ ≤ n * Real.log ‖e q - c‖ + K := by
      linarith [le_abs_self (Real.log ‖π q‖ - n * Real.log ‖e q - c‖)]
    have h2 : 1 / (n : ℝ) * Real.log ‖π q‖ ≤ Real.log ‖e q - c‖ + K / n :=
      calc 1 / (n : ℝ) * Real.log ‖π q‖ ≤ 1 / (n : ℝ) * (n * Real.log ‖e q - c‖ + K) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Real.log ‖e q - c‖ + K / n := by field_simp
    linarith

/-- **The Perron solution of the weighted family is harmonic** on `S_R \ {q₀}` (Perron's lemma
`combRS_perron_mharmonic`). -/
theorem combQX_ge_perron_mharmonic (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R) {q₀ : S}
    (h0 : π q₀ = 0) {a : ℝ} (ha : 0 < a) :
    ∀ q ∈ combRS_sublevel π R \ {q₀},
      combRS_MHarmonicAt (combRS_perronSup (combQX_ge_family π q₀ R a)) q := by
  have := combRS_noncompactSpace hπ
  have hopen : IsOpen (combRS_sublevel π R \ {q₀}) :=
    (isOpen_ball.preimage hπ.holo.continuous).sdiff isClosed_singleton
  exact combRS_perron_mharmonic hopen ⟨_, combQX_ge_zero_mem hπ h0 R ha.le⟩
    (fun v hv ↦ hv.1) (fun v hv w hw ↦ combQX_ge_max_mem hv hw)
    (fun v hv q r hd ↦ combQX_ge_poissonMod_mem hπ hv hd)
    (combQX_ge_bddAbove hπ hR h0 ha)

end

end Ising3D
