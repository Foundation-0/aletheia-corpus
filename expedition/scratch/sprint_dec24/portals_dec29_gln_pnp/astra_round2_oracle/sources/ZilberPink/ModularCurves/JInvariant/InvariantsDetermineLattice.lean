import Mathlib
import ZilberPink.ModularCurves.LocalBranches.Statements
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.WeierstrassParametrisation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.J.InvariantsDetermineLattice

open Filter Topology

noncomputable section

theorem eventuallyEq_zero_of_second_order_ode {h H k : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (hk : AnalyticAt ℂ k 0)
    (hd : deriv h =ᶠ[𝓝 0] H) (hd2 : deriv H =ᶠ[𝓝 0] fun z => k z * h z)
    (h0 : h 0 = 0) (H0 : H 0 = 0) : h =ᶠ[𝓝 0] 0 := by
  have hH : AnalyticAt ℂ H 0 := hh.deriv.congr hd
  have o1 : analyticOrderAt H 0 + 1 = analyticOrderAt h 0 := by
    have := hh.analyticOrderAt_deriv_add_one
    simp only [h0, sub_zero] at this
    rwa [analyticOrderAt_congr hd] at this
  have o2 : analyticOrderAt (fun z => k z * h z) 0 + 1 = analyticOrderAt H 0 := by
    have := hH.analyticOrderAt_deriv_add_one
    simp only [H0, sub_zero] at this
    rwa [analyticOrderAt_congr hd2] at this
  have o3 : analyticOrderAt (fun z => k z * h z) 0 = analyticOrderAt k 0 + analyticOrderAt h 0 :=
    analyticOrderAt_mul hk hh
  suffices ht : analyticOrderAt h 0 = ⊤ from
    (analyticOrderAt_eq_top.mp ht).mono fun z hz => by simpa using hz
  by_contra hne
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hn] at o1 o3
  rw [o3] at o2
  rw [← o2] at o1
  have key : ∀ m : ℕ∞, m + (n : ℕ∞) + 1 + 1 ≠ (n : ℕ∞) := by
    intro m
    induction m using ENat.recTopCoe with
    | top => simp
    | coe j =>
      intro he
      have he' : j + n + 1 + 1 = n := by exact_mod_cast he
      omega
  exact key _ o1

theorem hasDerivAt_comp_add_const {f : ℂ → ℂ} {f' z a : ℂ} (hf : HasDerivAt f f' (z + a)) :
    HasDerivAt (fun w => f (w + a)) f' z := by
  have := hf.comp z ((hasDerivAt_id' z).add_const a)
  rw [mul_one] at this
  exact this

theorem ev_shift (L : PeriodPair) {a : ℂ} (ha : a ∉ L.lattice) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z + a ∉ L.lattice := by
  have ht : Tendsto (fun z : ℂ => z + a) (𝓝 0) (𝓝 a) := by
    have := (continuous_add_const a).tendsto (0 : ℂ)
    rwa [zero_add] at this
  exact ht.eventually (L.isClosed_lattice.isOpen_compl.mem_nhds ha)

theorem local_eq (L L' : PeriodPair) (hg : L.g₂ = L'.g₂) {a a' : ℂ} (ha : a ∉ L.lattice)
    (ha' : a' ∉ L'.lattice) (hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L' a')
    (hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L' a') :
    (fun z => PeriodPair.weierstrassP L (z + a) - PeriodPair.weierstrassP L' (z + a')) =ᶠ[𝓝 0] 0 := by
  have hev := (ev_shift L ha).and (ev_shift L' ha')
  have an1 : AnalyticAt ℂ (fun z => PeriodPair.weierstrassP L (z + a)) 0 :=
    (L.analyticOnNhd_weierstrassP a ha).comp_of_eq (f := fun z : ℂ => z + a) (by fun_prop) (by simp)
  have an2 : AnalyticAt ℂ (fun z => PeriodPair.weierstrassP L' (z + a')) 0 :=
    (L'.analyticOnNhd_weierstrassP a' ha').comp_of_eq (f := fun z : ℂ => z + a') (by fun_prop)
      (by simp)
  refine eventuallyEq_zero_of_second_order_ode (H := fun z => PeriodPair.derivWeierstrassP L (z + a) -
      PeriodPair.derivWeierstrassP L' (z + a'))
    (k := fun z => 6 * (PeriodPair.weierstrassP L (z + a) + PeriodPair.weierstrassP L' (z + a')))
    (an1.sub an2) (analyticAt_const.mul (an1.add an2)) ?_ ?_ ?_ ?_
  · exact hev.mono fun z hz => ((hasDerivAt_comp_add_const (IsogenyEstimate.TranscendenceArgument.WeierstrassUniformization.hasDerivAt_wp L hz.1)).sub
      (hasDerivAt_comp_add_const (IsogenyEstimate.TranscendenceArgument.WeierstrassUniformization.hasDerivAt_wp L' hz.2))).deriv
  · refine hev.mono fun z hz => ?_
    refine ((hasDerivAt_comp_add_const (IsogenyEstimate.TranscendenceArgument.WeierstrassUniformization.deriv_derivWeierstrassP L hz.1)).sub
      (hasDerivAt_comp_add_const (IsogenyEstimate.TranscendenceArgument.WeierstrassUniformization.deriv_derivWeierstrassP L' hz.2))).deriv.trans ?_
    beta_reduce
    rw [hg]
    ring
  · simp [hP]
  · simp [hD]

theorem glob_eq (L L' : PeriodPair) (hg : L.g₂ = L'.g₂) {a a' : ℂ} (ha : a ∉ L.lattice)
    (ha' : a' ∉ L'.lattice) (hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L' a')
    (hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L' a') :
    ∀ z, z + a ∉ L.lattice → z + a' ∉ L'.lattice →
      PeriodPair.weierstrassP L (z + a) = PeriodPair.weierstrassP L' (z + a') := by
  set O : Set ℂ := {z | z + a ∉ L.lattice ∧ z + a' ∉ L'.lattice} with hOdef
  have hOc : Oᶜ.Countable := by
    have hsub : Oᶜ ⊆ (fun w => w - a) '' (L.lattice : Set ℂ) ∪
        (fun w => w - a') '' (L'.lattice : Set ℂ) := by
      intro z hz
      simp only [hOdef, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not] at hz
      rcases hz with hz | hz
      · exact Or.inl ⟨z + a, hz, by ring⟩
      · exact Or.inr ⟨z + a', hz, by ring⟩
    exact (((IsogenyEstimate.TranscendenceArgument.WeierstrassUniformization.lat_countable L).image _).union
      ((IsogenyEstimate.TranscendenceArgument.WeierstrassUniformization.lat_countable L').image _)).mono hsub
  have hO : IsPreconnected O := IsogenyEstimate.TranscendenceArgument.WeierstrassUniformization.isPreconnected_of_countable_compl hOc
  have han : AnalyticOnNhd ℂ
      (fun z => PeriodPair.weierstrassP L (z + a) - PeriodPair.weierstrassP L' (z + a')) O := by
    intro z hz
    exact ((L.analyticOnNhd_weierstrassP _ hz.1).comp_of_eq (f := fun w : ℂ => w + a)
      (by fun_prop) rfl).sub
      ((L'.analyticOnNhd_weierstrassP _ hz.2).comp_of_eq (f := fun w : ℂ => w + a') (by fun_prop) rfl)
  have h0 : (0 : ℂ) ∈ O := ⟨by simpa using ha, by simpa using ha'⟩
  have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hO h0
    (local_eq L L' hg ha ha' hP hD)
  intro z hz hz'
  have := heq ⟨hz, hz'⟩
  simpa [sub_eq_zero] using this

theorem shift_mem (L L' : PeriodPair) (a a' : ℂ)
    (hF : ∀ z, z + a ∉ L.lattice → z + a' ∉ L'.lattice →
      PeriodPair.weierstrassP L (z + a) = PeriodPair.weierstrassP L' (z + a'))
    {l : ℂ} (hl : l ∈ L.lattice) : l - a + a' ∈ L'.lattice := by
  by_contra hc
  have hG : AnalyticAt ℂ (fun w => PeriodPair.weierstrassP L' (w + (l - a + a'))) 0 :=
    (L'.analyticOnNhd_weierstrassP _ hc).comp_of_eq (f := fun w : ℂ => w + (l - a + a'))
      (by fun_prop) (by simp)
  refine IsogenyEstimate.TranscendenceArgument.WeierstrassUniformization.wp_not_analytic L hG ?_
  have e2 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w + (l - a + a') ∉ L'.lattice :=
    nhdsWithin_le_nhds (ev_shift L' hc)
  filter_upwards [IsogenyEstimate.TranscendenceArgument.WeierstrassUniformization.ev_notin L, e2] with w hw1 hw2
  have hz1 : (w + l - a) + a ∉ L.lattice := by
    rw [show w + l - a + a = w + l by ring, IsogenyEstimate.TranscendenceArgument.WeierstrassUniformization.lat_mem_add L hl]
    exact hw1
  have hz2 : (w + l - a) + a' ∉ L'.lattice := by
    rw [show w + l - a + a' = w + (l - a + a') by ring]
    exact hw2
  have := hF _ hz1 hz2
  rw [show w + l - a + a = w + l by ring, IsogenyEstimate.TranscendenceArgument.WeierstrassUniformization.wp_add_lat L w hl,
    show w + l - a + a' = w + (l - a + a') by ring] at this
  exact this

theorem lat_le (L L' : PeriodPair) (a a' : ℂ)
    (hF : ∀ z, z + a ∉ L.lattice → z + a' ∉ L'.lattice →
      PeriodPair.weierstrassP L (z + a) = PeriodPair.weierstrassP L' (z + a')) :
    L.lattice ≤ L'.lattice := by
  intro l hl
  have h1 := shift_mem L L' a a' hF hl
  have h2 := shift_mem L L' a a' hF (zero_mem L.lattice)
  have h3 := sub_mem h1 h2
  rwa [show l - a + a' - (0 - a + a') = l by ring] at h3

theorem invariantsDetermineLattice_aux : ZilberPinkModularCurves.P.J3a := by
  intro L L' h2 h3
  obtain ⟨a, ha⟩ :=
    IsogenyEstimate.TranscendenceArgument.WeierstrassUniformization.exists_notin_of_countable (IsogenyEstimate.TranscendenceArgument.WeierstrassUniformization.lat_countable L)
  have hE : IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L' 0 = IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L 0 := by
    simp only [IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve, h2, h3]
  have hns : (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L' 0).toAffine.Nonsingular (IsogenyEstimate.TranscendenceArgument.U.xL L 0 a)
      (IsogenyEstimate.TranscendenceArgument.U.yL L a) := by
    rw [hE]
    exact IsogenyEstimate.TranscendenceArgument.WeierstrassUniformization.latticeCubicCurve_nonsingular L 0 ha
  obtain ⟨a', ha'⟩ := IsogenyEstimate.TranscendenceArgument.WeierstrassUniformization.psi_onto L' 0 (.some _ _ hns)
  have ha'n : a' ∉ L'.lattice := by
    intro hm
    rw [IsogenyEstimate.TranscendenceArgument.WeierstrassUniformization.psi_lat L' 0 hm] at ha'
    exact WeierstrassCurve.Affine.Point.some_ne_zero hns ha'.symm
  rw [IsogenyEstimate.TranscendenceArgument.WeierstrassUniformization.psi_some L' 0 ha'n] at ha'
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at ha'
  obtain ⟨hx, hy⟩ := ha'
  simp only [IsogenyEstimate.TranscendenceArgument.U.xL, IsogenyEstimate.TranscendenceArgument.U.yL] at hx hy
  have hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L' a' := by
    linear_combination -hx
  have hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L' a' := by
    linear_combination -2 * hy
  have hF := glob_eq L L' h2 ha ha'n hP hD
  have hF' : ∀ z, z + a' ∉ L'.lattice → z + a ∉ L.lattice →
      PeriodPair.weierstrassP L' (z + a') = PeriodPair.weierstrassP L (z + a) :=
    fun z h1 h2 => (hF z h2 h1).symm
  exact le_antisymm (lat_le L L' a a' hF) (lat_le L' L a' a hF')

end

end ZilberPinkModularCurves.J.InvariantsDetermineLattice

namespace ZilberPinkModularCurves.J

theorem invariantsDetermineLattice_holds : ZilberPinkModularCurves.P.J3a := InvariantsDetermineLattice.invariantsDetermineLattice_aux

end ZilberPinkModularCurves.J
