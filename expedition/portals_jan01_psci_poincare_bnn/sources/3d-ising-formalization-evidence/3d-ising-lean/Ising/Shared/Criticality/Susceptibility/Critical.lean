import Ising.Shared.Criticality.Susceptibility.Analytic

/-!
# The susceptibility at the critical coupling: analyticity below, divergence at `β_c`

Consequences of `susceptibility_analyticAt` and of the right-openness of the set of couplings of
finite susceptibility (`suscAnalytic_summable_twoPoint_add`), for
`β_c = sSup {β | 0 ≤ β ∧ Summable (twoPoint β)}`:

* `susceptibility_analyticOnNhd`: `χ` is real-analytic on `(0, β_c)`;
  `susceptibilityOfTanh_analyticOnNhd`: `χ ∘ artanh` is real-analytic on `(0, tanh β_c)`;
* `not_summable_twoPoint_criticalCoupling`: if `0 < β_c`, the two-point function at `β_c` is not
  summable (otherwise it would be summable slightly above `β_c`, the supremum);
* `susceptibility_not_eventually_le`, `susceptibility_tendsto_atTop`,
  `susceptibility_not_bddAbove`: if `0 < β_c` then `χ(β) → +∞` as `β ↑ β_c`; in particular `χ`
  is unbounded on `(0, β_c)` (a bound would pass to the partial sums of the two-point function
  at `β_c` by left-continuity, `tendsto_gibbsInf_prod_spin_left`);
* `susceptibilityOfTanh_not_eventually_le`, `susceptibilityOfTanh_not_continuousOn_Icc`,
  `susceptibilityOfTanh_not_continuousAt`: in the variable `v = tanh β`, the function
  `χ ∘ artanh` is unbounded to the left of `v_c = tanh β_c`, so no function continuous on
  `[0, v_c]` (or merely continuous at `v_c`) agrees with it on `(0, v_c)` (resp. to the left of
  `v_c`); `susceptibilityOfTanh_no_analytic_extension` is the same fact in the form of the
  hypothesis `hsing` of `not_isDFinite_of_transcendental_singularity`.
-/

open Filter Topology

namespace Ising3D

/-! ### Analyticity below the critical coupling -/

/-- **The susceptibility is real-analytic on `(0, β_c)`.** -/
theorem susceptibility_analyticOnNhd :
    AnalyticOnNhd ℝ susceptibility (Set.Ioo 0 criticalCoupling) := fun _ hβ ↦
  susceptibility_analyticAt hβ.1 (summable_twoPoint_of_lt_criticalCoupling hβ.1.le hβ.2)

/-- `artanh` is real-analytic on `(-1, 1)`. -/
theorem suscCritical_analyticAt_artanh {v : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 1) :
    AnalyticAt ℝ Real.artanh v := by
  have h1 : AnalyticAt ℝ (fun x : ℝ ↦ 1 / 2 * Real.log ((1 + x) / (1 - x))) v := by
    have hnum : AnalyticAt ℝ (fun x : ℝ ↦ 1 + x) v := analyticAt_const.add analyticAt_id
    have hden : AnalyticAt ℝ (fun x : ℝ ↦ 1 - x) v := analyticAt_const.sub analyticAt_id
    have hq : AnalyticAt ℝ (fun x : ℝ ↦ (1 + x) / (1 - x)) v :=
      hnum.div hden (by linarith [hv.2])
    exact analyticAt_const.mul (hq.log (div_pos (by linarith [hv.1]) (by linarith [hv.2])))
  refine h1.congr ?_
  filter_upwards [Ioo_mem_nhds hv.1 hv.2] with x hx
  exact (Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hx)).symm

/-- `tanh` is strictly increasing. -/
theorem suscCritical_tanh_lt_tanh {a b : ℝ} (h : a < b) : Real.tanh a < Real.tanh b :=
  (Real.artanh_lt_artanh_iff ⟨Real.neg_one_lt_tanh a, Real.tanh_lt_one a⟩
    ⟨Real.neg_one_lt_tanh b, Real.tanh_lt_one b⟩).1
    (by rw [Real.artanh_tanh, Real.artanh_tanh]; exact h)

/-- `χ ∘ artanh` at `tanh β` is `χ(β)`. -/
theorem susceptibilityOfTanh_tanh (β : ℝ) :
    susceptibilityOfTanh (Real.tanh β) = susceptibility β := by
  unfold susceptibilityOfTanh
  rw [Real.artanh_tanh]

/-- **The susceptibility in the variable `v = tanh β` is real-analytic on `(0, tanh β_c)`.** -/
theorem susceptibilityOfTanh_analyticOnNhd :
    AnalyticOnNhd ℝ susceptibilityOfTanh (Set.Ioo 0 (Real.tanh criticalCoupling)) := by
  intro v hv
  have hv1 : v ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [hv.1], hv.2.trans (Real.tanh_lt_one _)⟩
  have hpos : 0 < Real.artanh v := Real.artanh_pos ⟨hv.1, hv1.2⟩
  have hlt : Real.artanh v < criticalCoupling := by
    have h := Real.artanh_lt_artanh hv1.1 (Real.tanh_lt_one criticalCoupling) hv.2
    rwa [Real.artanh_tanh] at h
  show AnalyticAt ℝ (susceptibility ∘ Real.artanh) v
  exact (susceptibility_analyticOnNhd _ ⟨hpos, hlt⟩).comp (suscCritical_analyticAt_artanh hv1)

/-! ### Divergence at the critical coupling -/

/-- If `0 < β_c`, the set of couplings of finite susceptibility is bounded above (otherwise its
`sSup` would be the junk value `0`). -/
theorem suscCritical_bddAbove (h : 0 < criticalCoupling) :
    BddAbove {β : ℝ | 0 ≤ β ∧ Summable (twoPoint β)} := by
  by_contra hb
  have h0 : criticalCoupling = 0 := Real.sSup_of_not_bddAbove hb
  exact h.ne' h0

/-- **The susceptibility is infinite at the critical coupling.** If `0 < β_c`, the two-point
function at `β_c` is not summable: otherwise it would be summable on a right neighbourhood of
`β_c`, contradicting the definition of `β_c` as a supremum. -/
theorem not_summable_twoPoint_criticalCoupling (h : 0 < criticalCoupling) :
    ¬ Summable (twoPoint criticalCoupling) := by
  intro hχ
  obtain ⟨δ, hδ, hsum⟩ := suscAnalytic_summable_twoPoint_add h hχ
  have hmem : criticalCoupling + δ / 2 ∈ {β : ℝ | 0 ≤ β ∧ Summable (twoPoint β)} :=
    ⟨by linarith, hsum (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; linarith)⟩
  have hle : criticalCoupling + δ / 2 ≤ criticalCoupling :=
    le_csSup (suscCritical_bddAbove h) hmem
  linarith

/-- The partial sums of a summable two-point function are at most the susceptibility. -/
theorem suscCritical_sum_le {β : ℝ} (hβ : 0 ≤ β) (hχ : Summable (twoPoint β))
    (F : Finset Site) : ∑ u ∈ F, twoPoint β u ≤ susceptibility β :=
  hχ.sum_le_tsum F fun u _ ↦ twoPoint_nonneg β hβ u

/-- The two-point function is left-continuous in the coupling at every `β₀ > 0`. -/
theorem suscCritical_tendsto_twoPoint_left (x : Site) {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    Tendsto (fun β : ℝ ↦ twoPoint β x) (𝓝[<] β₀) (𝓝 (twoPoint β₀ x)) := by
  have h := tendsto_gibbsInf_prod_spin_left (symmDiff ({0} : Finset Site) {x}) hβ₀
  simp only [twoPoint, suscPair_eq_prod 0 x]
  exact h

/-- The susceptibility is nondecreasing on the couplings of finite susceptibility. -/
theorem susceptibility_mono {β β' : ℝ} (hβ : 0 ≤ β) (hββ' : β ≤ β')
    (hχ : Summable (twoPoint β')) : susceptibility β ≤ susceptibility β' := by
  have hsum : Summable (twoPoint β) :=
    Summable.of_nonneg_of_le (fun x ↦ twoPoint_nonneg β hβ x)
      (fun x ↦ twoPoint_mono_beta hβ hββ' x) hχ
  exact hsum.tsum_le_tsum (fun x ↦ twoPoint_mono_beta hβ hββ' x) hχ

/-- **Unboundedness at the critical coupling.** If `0 < β_c`, no constant bounds the
susceptibility on a left neighbourhood of `β_c`: a bound `C` would pass to the partial sums of
the two-point function at `β_c` by left-continuity, making it summable. -/
theorem susceptibility_not_eventually_le (h : 0 < criticalCoupling) (C : ℝ) :
    ¬ ∀ᶠ β in 𝓝[<] criticalCoupling, susceptibility β ≤ C := by
  intro hC
  refine not_summable_twoPoint_criticalCoupling h
    (summable_of_sum_le (c := C) (twoPoint_nonneg _ h.le) fun F ↦ ?_)
  have ht : Tendsto (fun β : ℝ ↦ ∑ u ∈ F, twoPoint β u) (𝓝[<] criticalCoupling)
      (𝓝 (∑ u ∈ F, twoPoint criticalCoupling u)) :=
    tendsto_finsetSum F fun u _ ↦ suscCritical_tendsto_twoPoint_left u h
  refine le_of_tendsto ht ?_
  filter_upwards [hC, Ioo_mem_nhdsLT h] with β hβC hβ
  exact (suscCritical_sum_le hβ.1.le
    (summable_twoPoint_of_lt_criticalCoupling hβ.1.le hβ.2) F).trans hβC

/-- **Divergence of the susceptibility.** If `0 < β_c` then `χ(β) → +∞` as `β ↑ β_c`. -/
theorem susceptibility_tendsto_atTop (h : 0 < criticalCoupling) :
    Tendsto susceptibility (𝓝[<] criticalCoupling) atTop := by
  refine tendsto_atTop.2 fun C ↦ ?_
  have hfreq : ∃ᶠ β in 𝓝[<] criticalCoupling, C < susceptibility β := by
    have h1 := susceptibility_not_eventually_le h C
    rw [not_eventually] at h1
    exact h1.mono fun β hβ ↦ not_le.1 hβ
  obtain ⟨β₁, hC, hβ₁⟩ := (hfreq.and_eventually (Ioo_mem_nhdsLT h)).exists
  filter_upwards [Ioo_mem_nhdsLT hβ₁.2] with β hβ
  exact hC.le.trans (susceptibility_mono hβ₁.1.le hβ.1.le
    (summable_twoPoint_of_lt_criticalCoupling (hβ₁.1.le.trans hβ.1.le) hβ.2))

/-- **The susceptibility is unbounded on `(0, β_c)`** (when `0 < β_c`). -/
theorem susceptibility_not_bddAbove (h : 0 < criticalCoupling) :
    ¬ ∃ C : ℝ, ∀ β ∈ Set.Ioo 0 criticalCoupling, susceptibility β ≤ C := by
  rintro ⟨C, hC⟩
  exact susceptibility_not_eventually_le h C
    (by filter_upwards [Ioo_mem_nhdsLT h] with β hβ using hC β hβ)

/-! ### The variable `v = tanh β` -/

/-- `tanh β → tanh β_c` from the left as `β ↑ β_c`. -/
theorem suscCritical_tendsto_tanh_left (β₀ : ℝ) :
    Tendsto Real.tanh (𝓝[<] β₀) (𝓝[<] (Real.tanh β₀)) := by
  have hcont : Continuous Real.tanh := by
    have e : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [e]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ using suscCritical_tanh_lt_tanh hβ

/-- **Unboundedness in the variable `v = tanh β`.** If `0 < β_c`, no constant bounds
`χ ∘ artanh` on a left neighbourhood of `v_c = tanh β_c`. -/
theorem susceptibilityOfTanh_not_eventually_le (h : 0 < criticalCoupling) (C : ℝ) :
    ¬ ∀ᶠ v in 𝓝[<] (Real.tanh criticalCoupling), susceptibilityOfTanh v ≤ C := by
  intro hC
  refine susceptibility_not_eventually_le h C ?_
  filter_upwards [(suscCritical_tendsto_tanh_left criticalCoupling).eventually hC] with β hβ
  rwa [susceptibilityOfTanh_tanh] at hβ

/-- **No continuous continuation to `v_c`, local form.** If `0 < β_c`, no function continuous
at `v_c = tanh β_c` agrees with `χ ∘ artanh` on a left neighbourhood of `v_c`. In particular no
function analytic at `v_c` does. -/
theorem susceptibilityOfTanh_not_continuousAt (h : 0 < criticalCoupling) :
    ¬ ∃ g : ℝ → ℝ, ContinuousAt g (Real.tanh criticalCoupling) ∧
      ∀ᶠ v in 𝓝[<] (Real.tanh criticalCoupling), g v = susceptibilityOfTanh v := by
  rintro ⟨g, hg, hgv⟩
  refine susceptibilityOfTanh_not_eventually_le h (g (Real.tanh criticalCoupling) + 1) ?_
  have hlt : ∀ᶠ v in 𝓝[<] (Real.tanh criticalCoupling),
      g v < g (Real.tanh criticalCoupling) + 1 :=
    nhdsWithin_le_nhds (hg.eventually (Iio_mem_nhds (lt_add_one _)))
  filter_upwards [hlt, hgv] with v hv hvg
  rw [← hvg]
  exact hv.le

/-- **No continuous continuation to the closed interval.** If `0 < β_c`, no function continuous
on `[0, v_c]`, `v_c = tanh β_c`, agrees with `χ ∘ artanh` on `(0, v_c)`. In particular no
function analytic on a neighbourhood of `[0, v_c]` does. -/
theorem susceptibilityOfTanh_not_continuousOn_Icc (h : 0 < criticalCoupling) :
    ¬ ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 (Real.tanh criticalCoupling)) ∧
      ∀ v ∈ Set.Ioo 0 (Real.tanh criticalCoupling), g v = susceptibilityOfTanh v := by
  rintro ⟨g, hg, hgv⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg
  refine susceptibility_not_bddAbove h ⟨C, fun β hβ ↦ ?_⟩
  have hv : Real.tanh β ∈ Set.Ioo 0 (Real.tanh criticalCoupling) :=
    ⟨by simpa using suscCritical_tanh_lt_tanh hβ.1, suscCritical_tanh_lt_tanh hβ.2⟩
  rw [← susceptibilityOfTanh_tanh, ← hgv _ hv]
  exact hC (Set.mem_image_of_mem g (Set.Ioo_subset_Icc_self hv))

/-- **The singularity at `v_c`, in the form used by the transcendental-singularity criterion.**
If `0 < β_c` and `g` agrees with `χ ∘ artanh` on `(0, v_c)`, `v_c = tanh β_c`, then no function
analytic near the closed interval `[0, v_c]` agrees with `g` on `[0, v_c)` (the hypothesis
`hsing` of `not_isDFinite_of_transcendental_singularity` with `s = tanh β_c`). -/
theorem susceptibilityOfTanh_no_analytic_extension (h : 0 < criticalCoupling) {g : ℝ → ℝ}
    (hg : ∀ v ∈ Set.Ioo 0 (Real.tanh criticalCoupling), g v = susceptibilityOfTanh v) :
    ¬ ∃ g' : ℝ → ℝ, AnalyticOnNhd ℝ g' (Set.Icc 0 (Real.tanh criticalCoupling)) ∧
      Set.EqOn g' g (Set.Ico 0 (Real.tanh criticalCoupling)) := by
  rintro ⟨g', hg', heq⟩
  exact susceptibilityOfTanh_not_continuousOn_Icc h
    ⟨g', hg'.continuousOn, fun v hv ↦ (heq (Set.Ioo_subset_Ico_self hv)).trans (hg v hv)⟩

end Ising3D
