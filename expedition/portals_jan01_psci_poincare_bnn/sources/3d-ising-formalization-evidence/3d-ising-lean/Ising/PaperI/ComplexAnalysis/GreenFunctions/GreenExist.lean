import Ising.PaperI.ComplexAnalysis.GreenFunctions.GreenPerron

/-!
# Stage G4c: existence of the Green function by Perron's method (locked statements)

"Let `g_R(q, p)` denote the positive Dirichlet Green function on `S_R`"
(`manuscript/ising_obstructions_combined.tex` l.2433; the manuscript cites Farkas-Kra Ch. IV and
restricts to regular radii with smooth boundary, l.2445). Here the existence is proved for every
large `R` with no regularity of the radius: the function `log (R/|π|)` is a barrier at every
frontier point of `S_R` simultaneously, since it is superharmonic and positive on `S_R` and tends
to `0` at `π⁻¹(|z| = R)`.

The Perron family `combRS_greenFamily π p R` (`CombRSDefs.lean`): continuous subharmonic `v` on
`S_R \ {p}`, `≤ 0` off a compact subset of `S_R`, with `v + log |π| ≤ C` near `p`.

Routes (as implemented; all statements are proved).
* `combRS_zero_mem_greenFamily`: `0` is harmonic, hence subharmonic
  (`combRS_subharmonicOn_of_mharmonic`); `K = ∅`; `log |π| ≤ 0` near `p`.
* `combRS_greenFamily_max`: from `combRS_subharmonicOn_max`.
* `combRS_greenFamily_poissonMod`: `combRS_poissonMod_spec`; the closed disc image `D` is compact
  and lies in `S_R \ {p}`, so the compact set grows by `D`, and the modification equals `v` off
  `D`, in particular near `p`.
* `combRS_greenExist_near_zero`: `v + log |π| ≤ C` on `0 < |π| < ε₀`: near `p` by the defining
  bound, near the other points of the finite fibre `π⁻¹(0)` by continuity of `v`; the fibre
  neighbourhood contains a whole `π⁻¹(|z| < ε₀)` because the proper map `π` is closed
  (`IsClosedMap.comap_nhds_le`).
* `combRS_greenFamily_le_log`: compare `v` with `(1 + δ) log (R/|π|)` on `W = {ε < |π| < R'}`
  (`K ∪ {q₀} ⊆ {|π| < R'}`, `R' < R`), using the comparison definition of subharmonicity and
  `combRS_mharmonicAt_log_norm`; on `|π| = R'`, `v ≤ 0`; on `|π| = ε`,
  `v ≤ C - log ε ≤ (1 + δ) log (R/ε)` for small `ε`; then `δ → 0`.
* `combRS_greenFamily_bddAbove`: about `q ∈ S_R \ {p}` take an open `O` with compact closure in
  `S_R \ {p}` avoiding the points of `π⁻¹(0)` other than `q`
  (`exists_open_between_and_isCompact_closure`); on the compact `∂O`, `v ≤ log (R/|π|) ≤ M`, so
  `v ≤ M` on `O` by comparison with the constant `M`.
* `combRS_greenFamily_cut`: in the coordinate `z = π` near `p` (`combRS_local_coord`, disc of
  radius `δ`, `ρ = δ/2`), `v = max (log ρ - log |π|, 0)` on the coordinate disc, `0` elsewhere;
  subharmonic by `combRS_subharmonicOn_of_local_support`; `K` = the closed coordinate disc of
  radius `ρ`; `R₁ = δ`.
* `combRS_greenPerron_mharmonic`: Perron's lemma `combRS_perron_mharmonic`.
* `combRS_green_exists`: `g = combRS_greenPerron π p R` is harmonic on `S_R \ {p}`;
  `0 ≤ g ≤ log (R/|π|)` gives `g → 0` at the frontier (where `|π| = R`, read off from the
  openness of `S_R` and the closedness of `π⁻¹(|z| ≤ R)`); near `p`,
  `log ρ ≤ g + log |π| ≤ log R` (cut-off member and the upper bound), so `g ∘ s + log |z|` is
  bounded and harmonic on a punctured coordinate disc, and `combRS_harmonic_removable` gives `w`
  harmonic at `0`, `u = w ∘ π` and `r = w 0`; positivity: `g ≥ 0` is harmonic on the connected
  `S_R \ {p}` (`combRS_sublevel_diff_connected`), positive near `p`, and its zero set is open by
  the strong maximum principle applied to `-g`, so `g > 0`.

Inputs taken from `CombRSSurfMax.lean`: `combRS_noncompactSpace` and
`combRS_sublevel_diff_connected` (and, through `CombRSGreenSubh.lean`,
`combRS_mharmonic_le_of_tendsto`). `R₀ = max (max R₁ R₂) 1` in `combRS_green_exists`.
-/

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {π : S → ℂ} {p : S}

omit [T2Space S] in
/-- The zero function belongs to the Perron family of the Green function. -/
theorem combRS_zero_mem_greenFamily (hπ : combRS_CoverData π p) (R : ℝ) :
    (fun _ ↦ (0 : ℝ)) ∈ combRS_greenFamily π p R := by
  have := combRS_noncompactSpace hπ
  refine ⟨combRS_subharmonicOn_of_mharmonic continuousOn_const
    (fun q _ ↦ combRS_mharmonicAt_const 0 q), ⟨∅, isCompact_empty, Set.empty_subset _,
    fun _ _ ↦ le_rfl⟩, 0, ?_⟩
  have h1 : ∀ᶠ q in 𝓝 p, ‖π q‖ < 1 := by
    refine (hπ.holo.continuous.continuousAt (x := p)).norm.eventually (gt_mem_nhds ?_)
    show ‖π p‖ < 1
    rw [hπ.over0, norm_zero]
    exact one_pos
  filter_upwards [nhdsWithin_le_nhds h1] with q hq
  rw [zero_add]
  exact Real.log_nonpos (norm_nonneg _) hq.le

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- The Perron family of the Green function is closed under pointwise maximum. -/
theorem combRS_greenFamily_max {R : ℝ} {v w : S → ℝ} (hv : v ∈ combRS_greenFamily π p R)
    (hw : w ∈ combRS_greenFamily π p R) :
    (fun q ↦ max (v q) (w q)) ∈ combRS_greenFamily π p R := by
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

/-- The Perron family is closed under Poisson modification on admissible discs of
`S_R \ {p}`. -/
theorem combRS_greenFamily_poissonMod (hπ : combRS_CoverData π p) {R : ℝ} {v : S → ℝ}
    (hv : v ∈ combRS_greenFamily π p R) {q : S} {r : ℝ}
    (hd : combRS_AdmDisc (combRS_sublevel π R \ {p}) q r) :
    combRS_poissonMod v q r ∈ combRS_greenFamily π p R := by
  have := combRS_noncompactSpace hπ
  obtain ⟨hvs, ⟨K, hK, hKR, hK0⟩, C, hC⟩ := hv
  have hUo : IsOpen (combRS_sublevel π R \ {p}) :=
    (isOpen_ball.preimage hπ.holo.continuous).sdiff isClosed_singleton
  set D : Set S := (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) r with hD
  have hDc : IsCompact D := (isCompact_closedBall _ _).image_of_continuousOn
    ((chartAt ℂ q).continuousOn_symm.mono hd.2.2.1)
  have hDU : D ⊆ combRS_sublevel π R \ {p} := hd.2.2.2
  have hout : ∀ x ∉ D, combRS_poissonMod v q r x = v x := by
    intro x hx
    refine combRS_poissonMod_eq_of_not_mem fun hxD ↦ hx ?_
    exact ⟨chartAt ℂ q x, ball_subset_closedBall hxD.2, (chartAt ℂ q).left_inv hxD.1⟩
  refine ⟨(combRS_poissonMod_spec hUo hvs hd).1, ⟨K ∪ D, hK.union hDc,
    Set.union_subset hKR (hDU.trans Set.sdiff_subset), fun x hx ↦ ?_⟩, C, ?_⟩
  · have hxD : x ∉ D := fun h ↦ hx.2 (Or.inr h)
    rw [hout x hxD]
    exact hK0 x ⟨hx.1, fun h ↦ hx.2 (Or.inl h)⟩
  · have hpD : p ∉ D := fun h ↦ (hDU h).2 (Set.mem_singleton p)
    filter_upwards [hC, nhdsWithin_le_nhds (hDc.isClosed.isOpen_compl.mem_nhds hpD)]
      with x hx hxD
    rw [hout x hxD]
    exact hx

omit [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- **A bound near the fibre over `0`.** Every member `v` of the Perron family satisfies
`v + log |π| ≤ C` on `0 < |π| < ε₀` for some `C` and `ε₀ > 0`: near `p` by the defining bound,
near the other (finitely many) points of `π⁻¹(0)` by continuity of `v`, and `π` is a closed
map. -/
theorem combRS_greenExist_near_zero (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R)
    {v : S → ℝ} (hv : v ∈ combRS_greenFamily π p R) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ q : S, ‖π q‖ < ε₀ → π q ≠ 0 → v q + Real.log ‖π q‖ ≤ C := by
  obtain ⟨hvs, -, C₀, hC₀⟩ := hv
  have hπc : Continuous π := hπ.holo.continuous
  have hUo : IsOpen (combRS_sublevel π R \ {p}) :=
    (isOpen_ball.preimage hπc).sdiff isClosed_singleton
  obtain ⟨d, hd⟩ := hπ.finDeg
  have hZ : (π ⁻¹' {0}).Finite := Set.finite_of_encard_le_coe (hd 0)
  have hloc : ∀ z ∈ π ⁻¹' {0}, ∀ᶠ C in atTop, ∀ᶠ q in 𝓝 z,
      π q ≠ 0 → v q + Real.log ‖π q‖ ≤ C := by
    intro z hz
    have hz0 : π z = 0 := hz
    by_cases hzp : z = p
    · subst hzp
      filter_upwards [eventually_ge_atTop C₀] with C hC
      rw [eventually_nhdsWithin_iff] at hC₀
      filter_upwards [hC₀] with q hq hq0
      exact (hq fun h ↦ hq0 (by rw [Set.mem_singleton_iff.1 h]; exact hz0)).trans hC
    · have hzU : z ∈ combRS_sublevel π R \ {p} :=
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
      have : Real.log ‖π q‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) hq1.le
      linarith
  obtain ⟨C, hC⟩ := ((hZ.eventually_all).2 hloc).exists
  have hN : ∀ᶠ q in 𝓝ˢ (π ⁻¹' {0}), π q ≠ 0 → v q + Real.log ‖π q‖ ≤ C :=
    eventually_nhdsSet_iff_forall.2 hC
  have hcm : ∀ᶠ q in comap π (𝓝 0), π q ≠ 0 → v q + Real.log ‖π q‖ ≤ C :=
    hπ.proper.isClosedMap.comap_nhds_le (y := 0) hN
  rw [Filter.eventually_comap] at hcm
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.1 hcm
  exact ⟨C, ε₀, hε₀, fun q hq hq0 ↦ hball (by simpa using hq) q rfl hq0⟩

omit [ConnectedSpace S] in
/-- **The barrier bound** `v ≤ log (R/|π|)` for every member of the Perron family. -/
theorem combRS_greenFamily_le_log (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R)
    {v : S → ℝ} (hv : v ∈ combRS_greenFamily π p R) :
    ∀ q ∈ combRS_sublevel π R, π q ≠ 0 → v q ≤ Real.log R - Real.log ‖π q‖ := by
  intro q₀ hq₀ hq₀0
  obtain ⟨C, ε₀, hε₀, hC⟩ := combRS_greenExist_near_zero hπ hR hv
  obtain ⟨hvs, ⟨K, hK, hKR, hK0⟩, -⟩ := hv
  have hπc : Continuous π := hπ.holo.continuous
  have hq₀R : ‖π q₀‖ < R := mem_ball_zero_iff.1 hq₀
  have hq₀pos : 0 < ‖π q₀‖ := norm_pos_iff.2 hq₀0
  obtain ⟨R', hR'R, hq₀R', hKR'⟩ :
      ∃ R' : ℝ, R' < R ∧ ‖π q₀‖ < R' ∧ ∀ q ∈ K, ‖π q‖ < R' := by
    obtain ⟨m, hm, hmax⟩ := (hK.insert q₀).exists_isMaxOn (Set.insert_nonempty q₀ K)
      hπc.norm.continuousOn
    have hmR : ‖π m‖ < R := by
      rcases hm with rfl | hm
      · exact hq₀R
      · exact mem_ball_zero_iff.1 (hKR hm)
    have hle : ∀ q ∈ insert q₀ K, ‖π q‖ ≤ ‖π m‖ := fun q hq ↦ hmax hq
    refine ⟨(‖π m‖ + R) / 2, by linarith, ?_, fun q hq ↦ ?_⟩
    · linarith [hle q₀ (Set.mem_insert q₀ K)]
    · linarith [hle q (Set.mem_insert_of_mem q₀ hq)]
  have hR'pos : 0 < R' := hq₀pos.trans hq₀R'
  set B₀ : ℝ := Real.log R - Real.log ‖π q₀‖ with hB₀def
  have hB₀ : 0 < B₀ := sub_pos.2 (Real.log_lt_log hq₀pos hq₀R)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set δ : ℝ := η / B₀ with hδdef
  have hδ : 0 < δ := div_pos hη hB₀
  set ε : ℝ := min (min (ε₀ / 2) (‖π q₀‖ / 2)) (Real.exp (((1 + δ) * Real.log R - C) / δ))
    with hεdef
  have hε : 0 < ε := lt_min (lt_min (half_pos hε₀) (half_pos hq₀pos)) (Real.exp_pos _)
  have hεε₀ : ε < ε₀ :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₀))
  have hεq : ε < ‖π q₀‖ :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hq₀pos))
  have hεlog : δ * Real.log ε ≤ (1 + δ) * Real.log R - C := by
    have h1 : Real.log ε ≤ ((1 + δ) * Real.log R - C) / δ := by
      have := Real.log_le_log hε (min_le_right _ _)
      rwa [Real.log_exp] at this
    calc δ * Real.log ε ≤ δ * (((1 + δ) * Real.log R - C) / δ) :=
          mul_le_mul_of_nonneg_left h1 hδ.le
      _ = (1 + δ) * Real.log R - C := by field_simp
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
  have hne : ∀ q ∈ closure W, π q ≠ 0 := fun q hq h0 ↦ by
    have h1 := (hWcl hq).1
    rw [h0, norm_zero] at h1
    linarith
  have hWU : closure W ⊆ combRS_sublevel π R \ {p} := fun q hq ↦
    ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt (hWcl hq).2 hR'R),
      fun hqp ↦ hne q hq (by rw [Set.mem_singleton_iff.1 hqp]; exact hπ.over0)⟩
  set h : S → ℝ := fun q ↦ (1 + δ) * (Real.log R - Real.log ‖π q‖) with hhdef
  have hhc : ContinuousOn h (closure W) := fun q hq ↦
    (continuousAt_const.mul (continuousAt_const.sub
      (hπc.continuousAt.norm.log (norm_ne_zero_iff.2 (hne q hq))))).continuousWithinAt
  have hhh : ∀ q ∈ W, combRS_MHarmonicAt h q := fun q hq ↦
    combRS_mharmonicAt_const_mul (1 + δ) (combRS_mharmonicAt_sub (combRS_mharmonicAt_const _ q)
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
      have h5 : h q = (1 + δ) * Real.log R - Real.log ε - δ * Real.log ε := by
        simp only [hhdef, hqε]
        ring
      rw [h5]
      linarith
    · have hqR'eq : ‖π q‖ = R' := le_antisymm h2 (not_lt.1 hqR')
      have hqK : q ∉ K := fun hqK ↦ hqR' (hKR' q hqK)
      have h4 := hK0 q ⟨(hWU hq.1).1, hqK⟩
      have h5 : 0 ≤ h q := by
        simp only [hhdef, hqR'eq]
        exact mul_nonneg (by linarith) (sub_nonneg.2 (Real.log_le_log hR'pos hR'R.le))
      linarith
  have key := hvs.2 W hWo hWc hWU h hhc hhh hfr q₀ ⟨hεq, hq₀R'⟩
  have hkey : h q₀ = B₀ + η := by
    simp only [hhdef, hδdef]
    field_simp
    ring
  linarith

omit [ConnectedSpace S] in
/-- The Perron family is pointwise bounded above on `S_R \ {p}`. -/
theorem combRS_greenFamily_bddAbove (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R) :
    ∀ q ∈ combRS_sublevel π R \ {p},
      BddAbove ((fun v ↦ v q) '' combRS_greenFamily π p R) := by
  intro q hq
  have := ChartedSpace.locallyCompactSpace ℂ S
  have hπc : Continuous π := hπ.holo.continuous
  have hUo : IsOpen (combRS_sublevel π R \ {p}) :=
    (isOpen_ball.preimage hπc).sdiff isClosed_singleton
  obtain ⟨d, hd⟩ := hπ.finDeg
  have hZ : (π ⁻¹' {0} \ {q}).Finite := (Set.finite_of_encard_le_coe (hd 0)).sdiff
  have hU'o : IsOpen ((combRS_sublevel π R \ {p}) \ (π ⁻¹' {0} \ {q})) :=
    hUo.sdiff hZ.isClosed
  obtain ⟨O, hO, hqO, hOU, hOc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := q)) hU'o
    (Set.singleton_subset_iff.2 ⟨hq, fun h ↦ h.2 (Set.mem_singleton q)⟩)
  have hqO' : q ∈ O := hqO (Set.mem_singleton q)
  have hfr : ∀ y ∈ frontier O, y ∈ combRS_sublevel π R ∧ π y ≠ 0 := by
    intro y hy
    rw [hO.frontier_eq] at hy
    have h1 := hOU hy.1
    refine ⟨h1.1.1, fun h0 ↦ h1.2 ⟨h0, fun hyq ↦ hy.2 ?_⟩⟩
    rw [Set.mem_singleton_iff.1 hyq]
    exact hqO'
  have hBc : ContinuousOn (fun y ↦ Real.log R - Real.log ‖π y‖) (frontier O) := fun y hy ↦
    (continuousAt_const.sub (hπc.continuousAt.norm.log
      (norm_ne_zero_iff.2 (hfr y hy).2))).continuousWithinAt
  obtain ⟨M, hM⟩ :=
    (hOc.of_isClosed_subset isClosed_frontier frontier_subset_closure).bddAbove_image hBc
  refine ⟨M, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hv.1.2 O hO hOc (hOU.trans Set.sdiff_subset) (fun _ ↦ M) continuousOn_const
    (fun y _ ↦ combRS_mharmonicAt_const M y)
    (fun y hy ↦ (combRS_greenFamily_le_log hπ hR hv y (hfr y hy).1 (hfr y hy).2).trans
      (hM ⟨y, hy, rfl⟩)) q hqO'

/-- **A cut-off member with the logarithmic pole**: for some `ρ > 0` and all large `R` the
family contains a function equal to `log ρ - log |π|` near `p`. -/
theorem combRS_greenFamily_cut (hπ : combRS_CoverData π p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ R₁ : ℝ, ∀ R : ℝ, R₁ ≤ R → ∃ v ∈ combRS_greenFamily π p R,
      ∀ᶠ q in 𝓝[≠] p, v q = Real.log ρ - Real.log ‖π q‖ := by
  have := combRS_noncompactSpace hπ
  have hπc : Continuous π := hπ.holo.continuous
  obtain ⟨δ, hδ, s, hs0, hs, hsV⟩ := combRS_local_coord π p
    (Eventually.of_forall fun q ↦ hπ.holo q) hπ.unram
  rw [hπ.over0] at hs0 hs hsV
  set V : Set S := s '' ball 0 δ with hVdef
  set ρ : ℝ := δ / 2 with hρdef
  have hρ0 : 0 < ρ := half_pos hδ
  have hρδ : ρ < δ := half_lt_self hδ
  have hVp : ∀ q ∈ V, π q = 0 → q = p := by
    rintro _ ⟨z, hz, rfl⟩ h0
    rw [(hs z hz).1] at h0
    rw [h0, hs0]
  have hpV : p ∈ V := ⟨0, mem_ball_self hδ, hs0⟩
  set D : Set S := s '' closedBall 0 ρ with hDdef
  have hscont : ContinuousOn s (closedBall 0 ρ) := fun z hz ↦
    (hs z (closedBall_subset_ball hρδ hz)).2.continuousAt.continuousWithinAt
  have hDc : IsCompact D := (isCompact_closedBall 0 ρ).image_of_continuousOn hscont
  have hDV : D ⊆ V := Set.image_mono (closedBall_subset_ball hρδ)
  set f : S → ℝ := fun q ↦ max (Real.log ρ - Real.log ‖π q‖) 0 with hfdef
  set v : S → ℝ := V.indicator f with hvdef
  have hv0 : ∀ q, 0 ≤ v q := fun q ↦ Set.indicator_nonneg (fun _ _ ↦ le_max_right _ _) q
  have hvD : ∀ q ∉ D, v q = 0 := by
    intro q hq
    by_cases hqV : q ∈ V
    · rw [hvdef, Set.indicator_of_mem hqV]
      obtain ⟨z, hz, rfl⟩ := hqV
      have hzρ : ρ < ‖z‖ := by
        by_contra h
        exact hq ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 h), rfl⟩
      have h1 : Real.log ρ < Real.log ‖π (s z)‖ := by
        rw [(hs z hz).1]
        exact Real.log_lt_log hρ0 hzρ
      exact max_eq_right (by linarith)
    · exact Set.indicator_of_notMem hqV f
  have hvp : ∀ᶠ q in 𝓝[≠] p, v q = Real.log ρ - Real.log ‖π q‖ := by
    have h1 : ∀ᶠ q in 𝓝 p, q ∈ V ∧ ‖π q‖ < ρ := by
      have hV1 : ∀ᶠ q in 𝓝 p, q ∈ V := hsV.mem_nhds hpV
      refine hV1.and ((hπc.continuousAt (x := p)).norm.eventually (gt_mem_nhds ?_))
      show ‖π p‖ < ρ
      rw [hπ.over0, norm_zero]
      exact hρ0
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h1] with q hq hqp
    have hq0 : π q ≠ 0 := fun h ↦ hqp (hVp q hq.1 h)
    rw [hvdef, Set.indicator_of_mem hq.1]
    have h2 : Real.log ‖π q‖ < Real.log ρ := Real.log_lt_log (norm_pos_iff.2 hq0) hq.2
    exact max_eq_left (by linarith)
  refine ⟨ρ, hρ0, δ, fun R hR ↦ ⟨v, ⟨?_, ⟨D, hDc, ?_, fun q hq ↦ (hvD q hq.2).le⟩,
    Real.log ρ, ?_⟩, hvp⟩⟩
  · apply combRS_subharmonicOn_of_local_support
    · intro q hq
      have hqp : q ≠ p := hq.2
      apply ContinuousAt.continuousWithinAt
      by_cases hqD : q ∈ D
      · have hqV := hDV hqD
        have hq0 : π q ≠ 0 := fun h ↦ hqp (hVp q hqV h)
        have hf : ContinuousAt f q := (continuousAt_const.sub
          (hπc.continuousAt.norm.log (norm_ne_zero_iff.2 hq0))).max continuousAt_const
        refine hf.congr ?_
        filter_upwards [hsV.mem_nhds hqV] with y hy
        exact (Set.indicator_of_mem hy f).symm
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hDc.isClosed.isOpen_compl.mem_nhds hqD] with y hy
        exact (hvD y hy).symm
    · intro q hq
      rcases (hv0 q).lt_or_eq with hpos | hzero
      · have hqV : q ∈ V := by
          by_contra h
          rw [hvdef, Set.indicator_of_notMem h] at hpos
          exact lt_irrefl _ hpos
        have hq0 : π q ≠ 0 := fun h ↦ hq.2 (hVp q hqV h)
        have hfq : v q = f q := Set.indicator_of_mem hqV f
        have hpos' : 0 < Real.log ρ - Real.log ‖π q‖ := by
          by_contra h
          have hf0 : f q = 0 := max_eq_right (not_lt.1 h)
          rw [hfq, hf0] at hpos
          exact lt_irrefl _ hpos
        refine ⟨fun x ↦ Real.log ρ - Real.log ‖π x‖, combRS_mharmonicAt_sub
          (combRS_mharmonicAt_const _ q) (combRS_mharmonicAt_log_norm π q
            (Eventually.of_forall fun x ↦ hπ.holo x) hq0), ?_, ?_⟩
        · rw [hfq]
          exact (max_eq_left hpos'.le).symm
        · filter_upwards [hsV.mem_nhds hqV] with x hx
          rw [hvdef, Set.indicator_of_mem hx]
          exact le_max_left _ _
      · exact ⟨fun _ ↦ 0, combRS_mharmonicAt_const 0 q, hzero, Eventually.of_forall hv0⟩
  · rintro _ ⟨z, hz, rfl⟩
    show π (s z) ∈ ball (0 : ℂ) R
    rw [(hs z (closedBall_subset_ball hρδ hz)).1, mem_ball_zero_iff]
    linarith [mem_closedBall_zero_iff.1 hz]
  · filter_upwards [hvp] with q hq
    rw [hq]
    linarith

/-- **The Perron solution is harmonic** on `S_R \ {p}` (Perron's lemma for the Green family). -/
theorem combRS_greenPerron_mharmonic (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R) :
    ∀ q ∈ combRS_sublevel π R \ {p}, combRS_MHarmonicAt (combRS_greenPerron π p R) q := by
  have := combRS_noncompactSpace hπ
  have hopen : IsOpen (combRS_sublevel π R \ {p}) :=
    (isOpen_ball.preimage hπ.holo.continuous).sdiff isClosed_singleton
  exact combRS_perron_mharmonic hopen ⟨_, combRS_zero_mem_greenFamily hπ R⟩
    (fun v hv ↦ hv.1) (fun v hv w hw ↦ combRS_greenFamily_max hv hw)
    (fun v hv q r hd ↦ combRS_greenFamily_poissonMod hπ hv hd)
    (combRS_greenFamily_bddAbove hπ hR)

/-- **Existence of the Green function** (l.2433): for every large `R` the Perron solution is a
Green function of `S_R` with pole `p` (no regularity of `R` is needed). -/
theorem combRS_green_exists (hπ : combRS_CoverData π p) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∃ r : ℝ,
      combRS_IsGreenFn π p R (combRS_greenPerron π p R) r := by
  have := combRS_noncompactSpace hπ
  have hπc : Continuous π := hπ.holo.continuous
  have hmd : ∀ q : S, ∀ᶠ x in 𝓝 q, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) π x := fun _ ↦
    Eventually.of_forall fun x ↦ hπ.holo x
  obtain ⟨ρ, hρ, R₁, hcut⟩ := combRS_greenFamily_cut hπ
  obtain ⟨R₂, hconn⟩ := combRS_sublevel_diff_connected hπ
  obtain ⟨δ, hδ, s, hs0, hs, hsV⟩ := combRS_local_coord π p (hmd p) hπ.unram
  rw [hπ.over0] at hs0 hs hsV
  refine ⟨max (max R₁ R₂) 1, fun R hR ↦ ?_⟩
  have hR1 : R₁ ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hR2 : R₂ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hR0 : 0 < R := one_pos.trans_le ((le_max_right _ _).trans hR)
  set U : Set S := combRS_sublevel π R \ {p} with hUdef
  have hSo : IsOpen (combRS_sublevel π R) := isOpen_ball.preimage hπc
  have hUo : IsOpen U := hSo.sdiff isClosed_singleton
  set g : S → ℝ := combRS_greenPerron π p R with hgdef
  have h0F := combRS_zero_mem_greenFamily hπ R
  have hbdd := combRS_greenFamily_bddAbove hπ hR0
  have hgv : ∀ v ∈ combRS_greenFamily π p R, ∀ q ∈ U, v q ≤ g q := fun v hv q hq ↦
    le_csSup (hbdd q hq) ⟨v, hv, rfl⟩
  have hg0 : ∀ q ∈ U, 0 ≤ g q := fun q hq ↦ hgv _ h0F q hq
  have hgB : ∀ q ∈ combRS_sublevel π R, π q ≠ 0 → g q ≤ Real.log R - Real.log ‖π q‖ :=
    fun q hq hq0 ↦ csSup_le ⟨_, ⟨_, h0F, rfl⟩⟩ (by
      rintro _ ⟨v, hv, rfl⟩
      exact combRS_greenFamily_le_log hπ hR0 hv q hq hq0)
  have hharm : ∀ q ∈ U, combRS_MHarmonicAt g q := combRS_greenPerron_mharmonic hπ hR0
  obtain ⟨vc, hvc, hvcp⟩ := hcut R hR1
  -- the coordinate `z = π` near `p`
  have hsp : ∀ z ∈ ball (0 : ℂ) δ, z ≠ 0 → s z ≠ p := fun z hz hz0 h ↦
    hz0 (by rw [← (hs z hz).1, h, hπ.over0])
  have hsU : ∀ z ∈ ball (0 : ℂ) δ, z ≠ 0 → ‖z‖ < R → s z ∈ U := fun z hz hz0 hzR ↦
    ⟨by
      show π (s z) ∈ ball (0 : ℂ) R
      rw [(hs z hz).1, mem_ball_zero_iff]
      exact hzR, hsp z hz hz0⟩
  have hstend : Tendsto s (𝓝[≠] 0) (𝓝[≠] p) := by
    rw [tendsto_nhdsWithin_iff]
    have hc : Tendsto s (𝓝 0) (𝓝 p) := by
      have := (hs 0 (mem_ball_self hδ)).2.continuousAt.tendsto
      rwa [hs0] at this
    refine ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hδ)]
      with z hz0 hz
    exact hsp z hz hz0
  set u0 : ℂ → ℝ := fun z ↦ g (s z) + Real.log ‖z‖ with hu0def
  have hlow : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Real.log ρ ≤ u0 z := by
    have hpS : p ∈ combRS_sublevel π R := by
      show π p ∈ ball (0 : ℂ) R
      rw [hπ.over0]
      exact mem_ball_self hR0
    have h1 : ∀ᶠ q in 𝓝[≠] p, Real.log ρ - Real.log ‖π q‖ ≤ g q := by
      filter_upwards [hvcp, self_mem_nhdsWithin, nhdsWithin_le_nhds (hSo.mem_nhds hpS)]
        with q hq hqp hqS
      rw [← hq]
      exact hgv vc hvc q ⟨hqS, hqp⟩
    filter_upwards [hstend.eventually h1, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hδ)]
      with z hz hzδ
    rw [(hs z hzδ).1] at hz
    simp only [hu0def]
    linarith
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhdsWithin_iff.1 hlow
  set δ₁ : ℝ := min δ₀ (min δ R) with hδ₁def
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ (lt_min hδ hR0)
  have hδ₁δ : ∀ z ∈ ball (0 : ℂ) δ₁, z ∈ ball (0 : ℂ) δ := fun z hz ↦
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz
  have hδ₁R : ∀ z ∈ ball (0 : ℂ) δ₁, ‖z‖ < R := fun z hz ↦
    (mem_ball_zero_iff.1 hz).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hlow₁ : ∀ z ∈ ball (0 : ℂ) δ₁, z ≠ 0 → Real.log ρ ≤ u0 z := fun z hz hz0 ↦
    hball ⟨ball_subset_ball (min_le_left _ _) hz, hz0⟩
  have hup₁ : ∀ z ∈ ball (0 : ℂ) δ₁, z ≠ 0 → u0 z ≤ Real.log R := by
    intro z hz hz0
    have h1 := hgB (s z) (hsU z (hδ₁δ z hz) hz0 (hδ₁R z hz)).1
      (by rw [(hs z (hδ₁δ z hz)).1]; exact hz0)
    rw [(hs z (hδ₁δ z hz)).1] at h1
    simp only [hu0def]
    linarith
  have hharm₁ : ∀ z ∈ ball (0 : ℂ) δ₁, z ≠ 0 → InnerProductSpace.HarmonicAt u0 z := by
    intro z hz hz0
    have h1 : InnerProductSpace.HarmonicAt (g ∘ s) z := by
      refine combRS_harmonicAt_comp_mharmonic g s z ?_
        (hharm (s z) (hsU z (hδ₁δ z hz) hz0 (hδ₁R z hz)))
      filter_upwards [isOpen_ball.mem_nhds (hδ₁δ z hz)] with y hy
      exact (hs y hy).2
    exact h1.add (analyticAt_id.harmonicAt_log_norm hz0)
  obtain ⟨w, hw, hwu⟩ := combRS_harmonic_removable hharm₁
    ⟨|Real.log ρ| + |Real.log R|, fun z hz hz0 ↦ by
      have h1 := hlow₁ z hz hz0
      have h2 := hup₁ z hz hz0
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.log ρ), abs_nonneg (Real.log R)]
      · linarith [le_abs_self (Real.log R), abs_nonneg (Real.log ρ)]⟩
  refine ⟨w 0, fun q hq hqp ↦ hharm q ⟨hq, hqp⟩, ?_, ?_, w ∘ π, ?_, ?_, ?_⟩
  · -- positivity by the strong minimum principle
    have hgc : ContinuousOn g U := fun q hq ↦
      (combRS_continuousAt_of_mharmonicAt (hharm q hq)).continuousWithinAt
    obtain ⟨z₁, hz₁, hz₁0, hz₁ρ⟩ : ∃ z₁ : ℂ, z₁ ∈ ball (0 : ℂ) δ₁ ∧ z₁ ≠ 0 ∧ ‖z₁‖ < ρ := by
      have h0 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ball (0 : ℂ) (min δ₁ ρ) :=
        nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (lt_min hδ₁ hρ))
      have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ball (0 : ℂ) (min δ₁ ρ) ∧ z ≠ 0 :=
        h0.and self_mem_nhdsWithin
      obtain ⟨z, hz, hz0⟩ := h1.exists
      exact ⟨z, ball_subset_ball (min_le_left _ _) hz, hz0,
        (mem_ball_zero_iff.1 hz).trans_le (min_le_right _ _)⟩
    have hq₁U : s z₁ ∈ U := hsU z₁ (hδ₁δ z₁ hz₁) hz₁0 (hδ₁R z₁ hz₁)
    have hgpos₁ : 0 < g (s z₁) := by
      have h1 := hlow₁ z₁ hz₁ hz₁0
      have h2 : Real.log ‖z₁‖ < Real.log ρ := Real.log_lt_log (norm_pos_iff.2 hz₁0) hz₁ρ
      simp only [hu0def] at h1
      linarith
    have hsub : U ⊆ U ∩ g ⁻¹' Set.Ioi 0 := by
      refine (hconn R hR2).isPreconnected.subset_left_of_subset_union
        (hgc.isOpen_inter_preimage hUo isOpen_Ioi) isOpen_setOfPred_eventually_nhds
        (v := {x | ∀ᶠ y in 𝓝 x, g y = 0}) ?_ ?_ ⟨s z₁, hq₁U, hq₁U, hgpos₁⟩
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
    exact fun q hq hqp ↦ (hsub ⟨hq, hqp⟩).2
  · -- boundary values
    intro q₀ hq₀
    have hq₀R : ‖π q₀‖ = R := by
      have hcl : q₀ ∈ π ⁻¹' closedBall (0 : ℂ) R :=
        closure_minimal (Set.preimage_mono ball_subset_closedBall)
          (isClosed_closedBall.preimage hπc) (frontier_subset_closure hq₀)
      rw [hSo.frontier_eq] at hq₀
      have hnot : ¬ ‖π q₀‖ < R := fun h ↦ hq₀.2 (mem_ball_zero_iff.2 h)
      exact le_antisymm (mem_closedBall_zero_iff.1 hcl) (not_lt.1 hnot)
    have hq₀0 : π q₀ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hq₀R
      linarith
    have hB : Tendsto (fun q ↦ Real.log R - Real.log ‖π q‖) (𝓝[combRS_sublevel π R] q₀)
        (𝓝 0) := by
      have h1 := (continuousAt_const (y := Real.log R)).sub
        ((hπc.continuousAt (x := q₀)).norm.log (norm_ne_zero_iff.2 hq₀0))
      have h2 : Tendsto (fun q ↦ Real.log R - Real.log ‖π q‖) (𝓝 q₀)
          (𝓝 (Real.log R - Real.log ‖π q₀‖)) := h1.tendsto
      rw [hq₀R, sub_self] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ q in 𝓝[combRS_sublevel π R] q₀,
        q ∈ combRS_sublevel π R ∧ q ≠ p ∧ π q ≠ 0 := by
      have h1 : ∀ᶠ q in 𝓝 q₀, π q ≠ 0 := hπc.continuousAt.eventually_ne hq₀0
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with q hq hq0
      exact ⟨hq, fun h ↦ hq0 (by rw [h]; exact hπ.over0), hq0⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB ?_ ?_
    · filter_upwards [hev] with q hq using hg0 q ⟨hq.1, hq.2.1⟩
    · filter_upwards [hev] with q hq using hgB q hq.1 hq.2.2
  · exact combRS_mharmonicAt_comp w π p (hmd p)
      (by rw [hπ.over0]; exact hw 0 (mem_ball_self hδ₁))
  · show w (π p) = w 0
    rw [hπ.over0]
  · have h1 : ∀ᶠ q in 𝓝 p, q ∈ s '' ball (0 : ℂ) δ := hsV.mem_nhds ⟨0, mem_ball_self hδ, hs0⟩
    have h2 : ∀ᶠ q in 𝓝 p, π q ∈ ball (0 : ℂ) δ₁ :=
      hπc.continuousAt.preimage_mem_nhds (by rw [hπ.over0]; exact ball_mem_nhds 0 hδ₁)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h1, h2] with q hq hq1 hqp
    obtain ⟨z, hz, rfl⟩ := hq
    rw [(hs z hz).1] at hq1
    have hz0 : z ≠ 0 := fun h ↦ hqp (by rw [h, hs0]; exact Set.mem_singleton p)
    show g (s z) = -Real.log ‖π (s z)‖ + w (π (s z))
    rw [(hs z hz).1, hwu z hq1 hz0]
    simp only [hu0def]
    ring

end

end Ising3D
