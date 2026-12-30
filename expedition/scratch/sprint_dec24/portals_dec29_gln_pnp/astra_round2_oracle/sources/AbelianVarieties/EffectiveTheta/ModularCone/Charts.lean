import AbelianVarieties.EffectiveTheta.ModularCone.Statement

namespace ModularCone.System

open MvPolynomial Filter Topology

variable {σ ι S κ : Type} [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ} {X : System σ ι S B}
  {y : κ → ι} {f : ι}

def subcone (X : System σ ι S B) (y : κ → ι) (f : ι) : Set (Option κ → ℂ) :=
  (fun p o => p (o.elim f y)) '' X.cone

private def chart (X : System σ ι S B) (y : κ → ι) (f : ι) (s : S) (x : ℂ × (σ → ℂ)) : Option κ → ℂ :=
  fun o => x.1 * X.value s x.2 (o.elim f y)

omit [Fintype κ] in
private theorem chart_mem {s : S} {x : ℂ × (σ → ℂ)} (h0 : x.1 ≠ 0) (hx : x.2 ∈ X.domain) :
    chart X y f s x ∈ X.subcone y f :=
  ⟨x.1 • X.value s x.2, ⟨s, x.2, hx, x.1, h0, rfl⟩, rfl⟩

omit [Fintype κ] in
private theorem exists_reduced {p : Option κ → ℂ} (hp : p ∈ X.subcone y f) :
    ∃ s, ∃ x : ℂ × (σ → ℂ), x.1 ≠ 0 ∧ x.2 ∈ X.reduced ∧ chart X y f s x = p := by
  obtain ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ := hp
  obtain ⟨s', ξ', hξ', c', hc', h⟩ := X.reduce s ξ hξ
  exact ⟨s', (c * c', ξ'), mul_ne_zero hc hc', hξ', funext fun o => by simp [chart, h, mul_assoc]⟩

omit [Fintype κ] in
private theorem exists_conjugate {p : Option κ → ℂ} (hp : p ∈ X.subcone y f) (s' : S) :
    ∃ x : ℂ × (σ → ℂ), x.2 ∈ X.domain ∧ chart X y f s' x = p := by
  obtain ⟨_, ⟨s, ξ, hξ, c, -, rfl⟩, rfl⟩ := hp
  obtain ⟨ξ', hξ', c', -, h⟩ := X.conjugate s s' ξ hξ
  exact ⟨(c * c', ξ'), hξ', funext fun o => by simp [chart, h, mul_assoc]⟩

private theorem analyticAt_chart (an : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (s : S) {x : ℂ × (σ → ℂ)}
    (hx : x.2 ∈ X.domain) : AnalyticAt ℂ (chart X y f s) x :=
  AnalyticAt.pi fun o => analyticAt_fst.mul
    ((analyticAt_pi_iff.1 (an s _ hx) (o.elim f y)).comp analyticAt_snd)

omit [Fintype κ] in
private theorem eventually_chart_mem {s : S} {x : ℂ × (σ → ℂ)} (h0 : x.1 ≠ 0) (hx : x.2 ∈ X.domain) :
    ∀ᶠ z in 𝓝 x, chart X y f s z ∈ X.subcone y f := by
  filter_upwards [continuous_fst.continuousAt.eventually_ne h0,
    continuous_snd.continuousAt.eventually (X.isOpen.mem_nhds hx)] with z h1 h2 using chart_mem h1 h2

private theorem norm_chart_some (s : S) (x : ℂ × (σ → ℂ)) :
    ‖chart X y f s x ∘ some‖ = ‖x.1‖ * ‖X.value s x.2 ∘ y‖ :=
  norm_smul x.1 (X.value s x.2 ∘ y)

omit [Fintype κ] in
private theorem norm_chart_none (s : S) (x : ℂ × (σ → ℂ)) :
    ‖chart X y f s x none‖ = ‖x.1‖ * ‖X.value s x.2 f‖ :=
  norm_mul _ _

private theorem Dominates.ne_zero (hf : X.Dominates y f) (s : S) {ξ : σ → ℂ} (hξ : ξ ∈ X.reduced) :
    X.value s ξ ∘ y ≠ 0 := fun h => by
  obtain ⟨K, -, -, h1, h2⟩ := hf s 1 one_pos
  exact h1 ξ (h2 ξ hξ (by simp [h])) h

private theorem exists_le_norm (an : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (s : S) {K : Set (σ → ℂ)}
    (hK : IsCompact K) (hd : K ⊆ X.domain) (h : ∀ ξ ∈ K, X.value s ξ ∘ y ≠ 0) :
    ∃ m > (0 : ℝ), ∀ ξ ∈ K, m ≤ ‖X.value s ξ ∘ y‖ :=
  hK.exists_forall_le' (continuousOn_pi.2 fun l =>
    continuousOn_pi.1 ((an s).continuousOn.mono hd) (y l)).norm fun ξ hξ => norm_pos_iff.2 (h ξ hξ)

theorem exists_chart_of_dominates (an : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (hy : X.Immersive y) {j : ι}
    (hf : X.Dominates y j) :
    ∀ p ∈ X.subcone y f, ∃ (φ : ℂ × (σ → ℂ) → Option κ → ℂ) (e : ℂ × (σ → ℂ)), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ X.subcone y f) ∧ ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0 := by
  intro p hp
  obtain ⟨s, ⟨c, ξ⟩, hc, hξ, rfl⟩ := exists_reduced hp
  have hd := X.reduced_subset hξ
  refine ⟨chart X y f s, (c, ξ), analyticAt_chart an s hd, rfl, eventually_chart_mem hc hd, ?_⟩
  rintro ⟨a, w⟩ hv
  have hg : ∀ i, HasFDerivAt (fun z => X.value s z i) (fderiv ℂ (fun z => X.value s z i) ξ) ξ := fun i =>
    (analyticAt_pi_iff.1 (an s _ hd) i).differentiableAt.hasFDerivAt
  have hφ := hasFDerivAt_pi.2 fun o : Option κ => (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, ξ))).mul
    ((hg (o.elim f y)).comp (c, ξ) hasFDerivAt_snd)
  have hrel : ∀ l, c * fderiv ℂ (fun z => X.value s z (y l)) ξ w + X.value s ξ (y l) * a = 0 := fun l => by
    have := congrFun hv l
    rw [show fderiv ℂ (chart X y f s) (c, ξ) = _ from hφ.fderiv] at this
    simpa using this
  have hw : w = 0 := hy s ξ hξ (-a / c) w fun l => by
    have hl : HasDerivAt (fun t : ℂ => ξ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add ξ
    have := (hg (y l)).comp_hasDerivAt_of_eq 0 hl (by simp)
    have hc' : c ≠ 0 := hc
    refine this.congr_deriv ?_
    field_simp
    linear_combination hrel l
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (hf.ne_zero s hξ)
  have ha : a = 0 := by simpa [hw, show X.value s ξ (y l) ≠ 0 from hl] using hrel l
  rw [ha, hw, Prod.mk_zero_zero]

theorem exists_chart (an : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (hy : X.Immersive y) (hf : X.Dominates y f) :
    ∀ p ∈ X.subcone y f, ∃ (φ : ℂ × (σ → ℂ) → Option κ → ℂ) (e : ℂ × (σ → ℂ)), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ X.subcone y f) ∧ ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0 :=
  exists_chart_of_dominates an hy hf

theorem mem_subcone_of_ne_zero (an : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (o : Option κ)
    (hf : X.Dominates y (o.elim f y)) : ∀ p ∈ closure (X.subcone y f), p o ≠ 0 → p ∈ X.subcone y f := by
  intro p hp h0
  have hn := norm_pos_iff.2 h0
  obtain ⟨δ, hδ, hδp⟩ : ∃ δ > (0 : ℝ), δ * ‖p ∘ some‖ < ‖p o‖ :=
    ⟨‖p o‖ / (‖p ∘ some‖ + 1), by positivity, by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith⟩
  choose K hK hd h1 h2 using fun s => hf s δ hδ
  choose m hm hmK using fun s => exists_le_norm an s (hK s) (hd s) (h1 s)
  have hcont : Continuous fun q : Option κ → ℂ => ‖q ∘ some‖ :=
    (continuous_pi fun l => continuous_apply (some l)).norm
  have hU : IsOpen {q : Option κ → ℂ | δ * ‖q ∘ some‖ < ‖q o‖ ∧ ‖q ∘ some‖ < ‖p ∘ some‖ + 1} :=
    (isOpen_lt (continuous_const.mul hcont) (continuous_apply o).norm).inter (isOpen_lt hcont continuous_const)
  have hT : IsCompact (⋃ s, chart X y f s '' (Metric.closedBall 0 ((‖p ∘ some‖ + 1) / m s) ×ˢ K s)) :=
    isCompact_iUnion fun s => ((isCompact_closedBall _ _).prod (hK s)).image_of_continuousOn
      fun x hx => (analyticAt_chart an s (hd s hx.2)).continuousAt.continuousWithinAt
  have hpT := closure_minimal ?_ hT.isClosed (hU.inter_closure ⟨⟨hδp, lt_add_one _⟩, hp⟩)
  · obtain ⟨s, x, hx, rfl⟩ := Set.mem_iUnion.1 hpT
    exact chart_mem (left_ne_zero_of_mul h0) (hd s hx.2)
  · rintro q ⟨⟨hq1, hq2⟩, hq⟩
    obtain ⟨s, x, hc, hx, rfl⟩ := exists_reduced hq
    rw [norm_chart_some] at hq1 hq2
    rw [chart, norm_mul, mul_left_comm] at hq1
    have hxK := h2 s _ hx (le_of_mul_le_mul_left hq1.le (norm_pos_iff.2 hc))
    refine Set.mem_iUnion.2 ⟨s, x, ⟨?_, hxK⟩, rfl⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ (hm s)]
    exact (mul_le_mul_of_nonneg_left (hmK s _ hxK) (norm_nonneg _)).trans hq2.le

theorem mem_subcone_of_mem_closure (an : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (hf : X.Dominates y f) :
    ∀ p ∈ closure (X.subcone y f), p none ≠ 0 → p ∈ X.subcone y f :=
  mem_subcone_of_ne_zero an none hf

theorem exists_bound (an : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (hf : X.Dominates y f) :
    ∃ C : ℝ, ∀ p ∈ X.subcone y f, ‖p none‖ ≤ C * ‖p ∘ some‖ := by
  have key : ∀ s, ∃ C : ℝ, ∀ ξ ∈ X.reduced, ‖X.value s ξ f‖ ≤ C * ‖X.value s ξ ∘ y‖ := fun s => by
    obtain ⟨K, hK, hd, h1, h2⟩ := hf s 1 one_pos
    obtain ⟨m, hm, hmK⟩ := exists_le_norm an s hK hd h1
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuousOn_pi.1 ((an s).continuousOn.mono hd) f)
    refine ⟨max 1 (|C| / m), fun ξ hξ => ?_⟩
    by_cases h : 1 * ‖X.value s ξ ∘ y‖ ≤ ‖X.value s ξ f‖
    · have hξK := h2 ξ hξ h
      calc ‖X.value s ξ f‖ ≤ |C| / m * m := by
            rw [div_mul_cancel₀ _ hm.ne']; exact (hC ξ hξK).trans (le_abs_self C)
        _ ≤ _ := mul_le_mul (le_max_right _ _) (hmK ξ hξK) hm.le (by positivity)
    · exact (not_le.1 h).le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  choose C hC using key
  obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
  refine ⟨D, fun p hp => ?_⟩
  obtain ⟨s, x, -, hx, rfl⟩ := exists_reduced hp
  rw [norm_chart_some, norm_chart_none, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((hC s _ hx).trans
    (mul_le_mul_of_nonneg_right (hD ⟨s, rfl⟩) (norm_nonneg _))) (norm_nonneg _)

theorem eval_eq_zero_of_eventually (an : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (G : MvPolynomial (Option κ) ℂ) :
    ∀ p ∈ X.subcone y f, (∀ᶠ q in 𝓝[X.subcone y f] p, eval q G = 0) → ∀ q ∈ X.subcone y f, eval q G = 0 := by
  intro p hp hG q hq
  obtain ⟨s, x, hc, hx, rfl⟩ := exists_reduced hp
  obtain ⟨z, hz, rfl⟩ := exists_conjugate hq s
  have hd := X.reduced_subset hx
  have hA : AnalyticOnNhd ℂ (fun x => eval (chart X y f s x) G) (Set.univ ×ˢ X.domain) := fun x hx =>
    (AnalyticOnNhd.eval_mvPolynomial G _ (Set.mem_univ _)).comp (analyticAt_chart an s hx.2)
  exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_univ.prod X.isPreconnected)
    (z₀ := x) ⟨Set.mem_univ _, hd⟩ ((tendsto_nhdsWithin_iff.2
      ⟨(analyticAt_chart an s hd).continuousAt, eventually_chart_mem hc hd⟩).eventually hG) ⟨Set.mem_univ _, hz⟩

end ModularCone.System
