import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic

open Filter Topology Set

namespace JeffriesDiceTournaments.Ties

/-- Shape of a centered, strictly convex, analytic generating function on the real line. -/
structure Conv (F : ℝ → ℝ) : Prop where
  ana : ∀ u, AnalyticAt ℝ F u
  zero : F 0 = 1
  neg : ∀ u, u < 0 → deriv F u < 0
  pos : ∀ u, 0 < u → 0 < deriv F u
  top : Tendsto F atTop atTop
  bot : Tendsto F atBot atTop

namespace Conv
variable {F : ℝ → ℝ} (hF : Conv F)
include hF

theorem cont : Continuous F := continuous_iff_continuousAt.mpr fun u => (hF.ana u).continuousAt

theorem differentiable : Differentiable ℝ F := fun u => (hF.ana u).differentiableAt

theorem strictMonoOn : StrictMonoOn F (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) hF.cont.continuousOn
  intro u hu
  rw [interior_Ici] at hu
  exact hF.pos u hu

theorem strictAntiOn : StrictAntiOn F (Iic 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic 0) hF.cont.continuousOn
  intro u hu
  rw [interior_Iic] at hu
  exact hF.neg u hu

theorem one_lt {u : ℝ} (hu : 0 < u) : 1 < F u := by
  have := hF.strictMonoOn (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl) (show u ∈ Ici 0 from hu.le) hu
  rwa [hF.zero] at this

theorem exists_neg {u : ℝ} (hu : 0 < u) : ∃ t, t < 0 ∧ F t = F u := by
  obtain ⟨T, hT⟩ := (hF.bot.eventually (eventually_gt_atTop (F u))).exists_forall_of_atBot
  set T' := min T (-1) with hT'
  have hT'0 : T' < 0 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h1 : F T' > F u := hT T' (min_le_left _ _)
  have h2 : F 0 ≤ F u := by rw [hF.zero]; exact (hF.one_lt hu).le
  obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc' hT'0.le hF.cont.continuousOn ⟨h2, h1.le⟩
  refine ⟨t, lt_of_le_of_ne ht.2 ?_, hFt⟩
  rintro rfl
  rw [hF.zero] at hFt
  exact absurd hFt.symm (hF.one_lt hu).ne'

theorem one_lt_neg {u : ℝ} (hu : u < 0) : 1 < F u := by
  have := hF.strictAntiOn (show u ∈ Iic 0 from hu.le) (show (0:ℝ) ∈ Iic 0 from Set.mem_Iic.mpr le_rfl) hu
  rwa [hF.zero] at this

theorem neg_unique {t t' : ℝ} (ht : t < 0) (ht' : t' < 0) (h : F t = F t') : t = t' :=
  hF.strictAntiOn.injOn (show t ∈ Iic 0 from ht.le) (show t' ∈ Iic 0 from ht'.le) h

end Conv

/-- The negative partner of `u`: the negative root of `F t = F u`. -/
noncomputable def sig (F : ℝ → ℝ) (u : ℝ) : ℝ := Classical.epsilon (fun t => t < 0 ∧ F t = F u)

namespace Conv
variable {F : ℝ → ℝ} (hF : Conv F)
include hF

theorem sig_spec {u : ℝ} (hu : 0 < u) : sig F u < 0 ∧ F (sig F u) = F u :=
  Classical.epsilon_spec (p := fun t => t < 0 ∧ F t = F u) (by
    obtain ⟨t, h1, h2⟩ := hF.exists_neg hu; exact ⟨t, h1, h2⟩)

theorem sig_eq {u t : ℝ} (hu : 0 < u) (ht : t < 0) (h : F t = F u) : sig F u = t :=
  hF.neg_unique (hF.sig_spec hu).1 ht (by rw [(hF.sig_spec hu).2, h])

theorem sig_analytic {u : ℝ} (hu : 0 < u) : AnalyticAt ℝ (sig F) u := by
  set t0 := sig F u with ht0
  obtain ⟨ht0neg, ht0F⟩ := hF.sig_spec hu
  have hd : deriv F t0 ≠ 0 := (hF.neg t0 ht0neg).ne
  have hsd := (hF.ana t0).hasStrictDerivAt
  set r := hsd.localInverse _ _ _ hd with hr
  have hra : AnalyticAt ℝ r (F t0) := (hF.ana t0).analyticAt_localInverse hd
  have hrt0 : r (F t0) = t0 := HasStrictFDerivAt.localInverse_apply_image ..
  have hFu : AnalyticAt ℝ (fun x => r (F x)) u := by
    have : AnalyticAt ℝ r (F u) := by rw [← ht0F]; exact hra
    exact this.comp (hF.ana u)
  refine hFu.congr ?_
  -- r (F x) = sig F x near u
  have hcont : ContinuousAt (fun x => r (F x)) u := hFu.continuousAt
  have hval : r (F u) = t0 := by rw [← ht0F]; exact hrt0
  have e1 : ∀ᶠ x in 𝓝 u, r (F x) < 0 := by
    have : Tendsto (fun x => r (F x)) (𝓝 u) (𝓝 t0) := by rw [← hval]; exact hcont.tendsto
    exact this.eventually (gt_mem_nhds ht0neg)
  have e2 : ∀ᶠ y in 𝓝 (F t0), F (r y) = y := HasStrictDerivAt.eventually_right_inverse ..
  have e3 : ∀ᶠ x in 𝓝 u, F (r (F x)) = F x := by
    have : Tendsto F (𝓝 u) (𝓝 (F t0)) := by rw [ht0F]; exact (hF.cont.tendsto u)
    exact this.eventually e2
  have e4 : ∀ᶠ x in 𝓝 u, 0 < x := lt_mem_nhds hu
  filter_upwards [e1, e3, e4] with x h1 h3 h4
  exact (hF.sig_eq h4 h1 h3).symm

theorem sig_neg {u : ℝ} (hu : 0 < u) : sig F u < 0 := (hF.sig_spec hu).1
theorem F_sig {u : ℝ} (hu : 0 < u) : F (sig F u) = F u := (hF.sig_spec hu).2

theorem sig_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt (sig F) (deriv F u / deriv F (sig F u)) u := by
  have hs := (hF.sig_analytic hu).differentiableAt.hasDerivAt
  have hc : HasDerivAt (fun x => F (sig F x)) (deriv F (sig F u) * deriv (sig F) u) u :=
    HasDerivAt.comp u (hF.differentiable (sig F u)).hasDerivAt hs
  have hc2 : HasDerivAt (fun x => F (sig F x)) (deriv F u) u := by
    have : (fun x => F (sig F x)) =ᶠ[𝓝 u] F :=
      (lt_mem_nhds hu).mono fun x hx => hF.F_sig hx
    exact (hF.differentiable u).hasDerivAt.congr_of_eventuallyEq this
  have h := hc.unique hc2
  have hne : deriv F (sig F u) ≠ 0 := (hF.neg _ (hF.sig_neg hu)).ne
  rw [show deriv F u / deriv F (sig F u) = deriv (sig F) u by field_simp; linarith]
  exact hs

theorem sig_tendsto : Tendsto (sig F) atTop atBot := by
  rw [tendsto_atBot]
  intro M
  -- F is bounded above on [min M 0 , 0]; F(sig u) = F u → ∞
  set M' := min M (-1) with hM'
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := M') (b := 0)).exists_bound_of_continuousOn
    hF.cont.continuousOn
  have hev : ∀ᶠ u in atTop, C < F u := hF.top.eventually (eventually_gt_atTop C)
  filter_upwards [hev, eventually_gt_atTop 0] with u hu hu0
  by_contra hcon
  push Not at hcon
  have hneg := hF.sig_neg hu0
  have hmem : sig F u ∈ Icc M' 0 := ⟨le_trans (min_le_left _ _) hcon.le, hneg.le⟩
  have := hC _ hmem
  rw [hF.F_sig hu0, Real.norm_eq_abs] at this
  linarith [le_abs_self (F u)]

theorem sig_tendsto_zero : Tendsto (sig F) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm : 0 < min ε 1 / 2 := by have := lt_min hε one_pos; linarith
  have h1 : F (-(min ε 1 / 2)) > 1 := hF.one_lt_neg (by linarith)
  have hc : ∀ᶠ u in 𝓝 (0:ℝ), F u < F (-(min ε 1 / 2)) := by
    have := hF.cont.continuousAt (x := 0)
    exact this.eventually (gt_mem_nhds (by rw [hF.zero]; linarith) : ∀ᶠ y in 𝓝 (F 0), y < F (-(min ε 1 / 2)))
  have hc' : ∀ᶠ u in 𝓝[>] (0:ℝ), F u < F (-(min ε 1 / 2)) := eventually_nhdsWithin_of_eventually_nhds hc
  filter_upwards [hc', self_mem_nhdsWithin] with u hu hu0
  have hu0' : 0 < u := hu0
  have hneg := hF.sig_neg hu0'
  rw [Real.dist_eq, sub_zero, abs_of_neg hneg]
  by_contra hcon
  push Not at hcon
  have hle : sig F u ≤ -(min ε 1 / 2) := by
    have : min ε 1 / 2 < ε := by
      have := min_le_left ε 1; linarith
    linarith
  have := hF.strictAntiOn.antitoneOn (show sig F u ∈ Iic 0 from hneg.le)
    (show -(min ε 1 / 2) ∈ Iic 0 from by
      show -(min ε 1 / 2) ≤ 0
      linarith) hle
  rw [hF.F_sig hu0'] at this
  linarith

theorem sig_ratio {g : ℝ → ℝ} (hg : ContinuousAt g 0) (hg0 : 0 < g 0)
    (hFg : ∀ t, F t = 1 + t ^ 2 * g t) :
    Tendsto (fun u => -(sig F u) / u) (𝓝[>] 0) (𝓝 1) := by
  have hσ := hF.sig_tendsto_zero
  have h1 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun u => g (sig F u)) (𝓝[>] 0) (𝓝 (g 0)) := hg.tendsto.comp hσ
  have h3 : Tendsto (fun u => g u / g (sig F u)) (𝓝[>] 0) (𝓝 1) := by
    have := h1.div h2 hg0.ne'
    rwa [div_self hg0.ne'] at this
  have h4 : Tendsto (fun u => Real.sqrt (g u / g (sig F u))) (𝓝[>] 0) (𝓝 1) := by
    have := (Real.continuous_sqrt.tendsto 1).comp h3
    rw [Real.sqrt_one] at this
    exact this
  refine h4.congr' ?_
  have hpos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < g (sig F u) :=
    h2.eventually (lt_mem_nhds hg0)
  filter_upwards [hpos, self_mem_nhdsWithin] with u hgs hu
  have hu' : 0 < u := hu
  have hneg := hF.sig_neg hu'
  have hFeq : sig F u ^ 2 * g (sig F u) = u ^ 2 * g u := by
    have := hF.F_sig hu'
    rw [hFg, hFg u] at this; linarith
  have hsq : (-(sig F u) / u) ^ 2 = g u / g (sig F u) := by
    field_simp; linarith
  rw [← hsq, Real.sqrt_sq (div_nonneg (by linarith) hu'.le)]

end Conv
end JeffriesDiceTournaments.Ties
