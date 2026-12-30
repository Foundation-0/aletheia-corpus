import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.WeierstrassUniformization

open Filter Topology

noncomputable section


theorem lat_countable (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  refine (Set.countable_range (fun p : ℤ × ℤ => (p.1 : ℂ) * L.ω₁ + p.2 * L.ω₂)).mono ?_
  intro x hx
  obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hx
  exact ⟨(m, n), h⟩

theorem compl_preconn {S : Set ℂ} (hS : S.Countable) : IsPreconnected Sᶜ :=
  (hS.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected

theorem isolated_zeros {O : Set ℂ} (hc : IsPreconnected O) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F O) {p : ℂ} (hp : p ∈ O) (hFp : F p ≠ 0) {x : ℂ} (hx : x ∈ O) :
    ∀ᶠ z in 𝓝[≠] x, F z ≠ 0 := by
  rcases (hF x hx).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx h hp) hFp
  · exact h

theorem zeros_countable {O : Set ℂ} (hc : IsPreconnected O) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F O) {p : ℂ} (hp : p ∈ O) (hFp : F p ≠ 0) :
    {z | z ∈ O ∧ F z = 0}.Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  refine IsDiscrete.of_nhdsWithin fun x hx => ?_
  have h := isolated_zeros hc hF hp hFp hx.1
  rw [le_pure_iff, mem_nhdsWithin_iff_eventually]
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with z hz hzZ
  by_contra hne
  exact hz hne hzZ.2

theorem periodic_const (L : PeriodPair) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hp : ∀ z, ∀ l ∈ L.lattice, g (z + l) = g z) (z w : ℂ) : g z = g w :=
  hg.apply_eq_apply_of_bounded (IsZLattice.isCompact_range_of_periodic L.lattice _
    hg.continuous fun z l hl => hp z l hl).isBounded z w

theorem wp_eq_except (L : PeriodPair) {l₀ : ℂ} (h : l₀ ∈ L.lattice) (z : ℂ) :
    PeriodPair.weierstrassP L z = L.weierstrassPExcept l₀ z + (1 / (z - l₀) ^ 2 - 1 / l₀ ^ 2) :=
  (L.weierstrassPExcept_add ⟨l₀, h⟩ z).symm

theorem wp_add_lat (L : PeriodPair) (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    PeriodPair.weierstrassP L (z + l) = PeriodPair.weierstrassP L z :=
  L.weierstrassP_add_coe z ⟨l, hl⟩

theorem derivWeierstrassP_add_lattice (L : PeriodPair) (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    PeriodPair.derivWeierstrassP L (z + l) = PeriodPair.derivWeierstrassP L z :=
  L.derivWeierstrassP_add_coe z ⟨l, hl⟩

theorem exists_weierstrassP_eq₂ (L : PeriodPair) (x0 : ℂ) :
    ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x0 := by
  classical
  by_contra hcon
  push Not at hcon
  set g : ℂ → ℂ := fun z => if z ∈ L.lattice then 0 else (PeriodPair.weierstrassP L z - x0)⁻¹
    with hgdef
  have hdiff : Differentiable ℂ g := by
    intro z
    by_cases hz : z ∈ L.lattice
    · have hQ : AnalyticAt ℂ (L.weierstrassPExcept z) z := L.analyticAt_weierstrassPExcept z
      have hA : AnalyticAt ℂ (fun u => (u - z) ^ 2 /
          (1 + (u - z) ^ 2 * (L.weierstrassPExcept z u - 1 / z ^ 2 - x0))) z := by
        apply AnalyticAt.div (by fun_prop) (by fun_prop)
        simp
      refine (hA.congr ?_).differentiableAt
      filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds z] with u hu
      by_cases huz : u = z
      · subst huz; simp [hgdef, hz]
      · have huL : u ∉ L.lattice := fun h => hu ⟨h, huz⟩
        have hsub : u - z ≠ 0 := sub_ne_zero.mpr huz
        have hrel : PeriodPair.weierstrassP L u - x0 =
            (1 + (u - z) ^ 2 * (L.weierstrassPExcept z u - 1 / z ^ 2 - x0)) / (u - z) ^ 2 := by
          rw [wp_eq_except L hz u]
          field_simp
          ring
        simp only [hgdef, huL, if_false]
        rw [hrel, inv_div]
    · have hA : AnalyticAt ℂ (fun u => (PeriodPair.weierstrassP L u - x0)⁻¹) z :=
        ((L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const).inv
          (sub_ne_zero.mpr (hcon z hz))
      refine (hA.congr ?_).differentiableAt
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with u hu
      have hu' : u ∉ L.lattice := hu
      simp [hgdef, hu']
  have hper : ∀ z, ∀ l ∈ L.lattice, g (z + l) = g z := by
    intro z l hl
    have hmem : z + l ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hl
    simp only [hgdef, hmem, wp_add_lat L z hl]
  have h1 := periodic_const L hdiff hper (L.ω₁ / 2) 0
  have hn : L.ω₁ / 2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  simp only [hgdef, hn, if_false, Submodule.zero_mem, if_true] at h1
  exact inv_ne_zero (sub_ne_zero.mpr (hcon _ hn)) h1


theorem wp_not_analytic (L : PeriodPair) {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) :
    ¬ (PeriodPair.weierstrassP L =ᶠ[𝓝[≠] 0] G) := by
  intro h
  have h1 := L.order_weierstrassP 0 (Submodule.zero_mem _)
  rw [meromorphicOrderAt_congr h] at h1
  have h2 := hG.meromorphicOrderAt_nonneg
  rw [h1] at h2
  have h3 : ((0 : ℤ) : WithTop ℤ) ≤ ((-2 : ℤ) : WithTop ℤ) := by simpa using h2
  exact absurd (WithTop.coe_le_coe.mp h3) (by norm_num)

theorem ev_notin (L : PeriodPair) : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∉ L.lattice := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with z hz hz'
  exact fun h => hz' ⟨h, hz⟩

theorem wp_ne_somewhere (L : PeriodPair) (a : ℂ) :
    ∃ p, p ∉ L.lattice ∧ PeriodPair.weierstrassP L p ≠ a := by
  by_contra h
  push Not at h
  apply wp_not_analytic L (analyticAt_const (v := a))
  filter_upwards [ev_notin L] with z hz
  exact h z hz

theorem exists_derivWeierstrassP_ne_zero (L : PeriodPair) :
    ∃ p, p ∉ L.lattice ∧ PeriodPair.derivWeierstrassP L p ≠ 0 := by
  by_contra h
  push Not at h
  have hO : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := compl_preconn (lat_countable L)
  have hd : DifferentiableOn ℂ (PeriodPair.weierstrassP L) (L.lattice : Set ℂ)ᶜ :=
    L.differentiableOn_weierstrassP
  have hd' : Set.EqOn (deriv (PeriodPair.weierstrassP L)) 0 (L.lattice : Set ℂ)ᶜ := by
    intro z hz
    rw [PeriodPair.deriv_weierstrassP]
    exact h z hz
  obtain ⟨p, hp, hne⟩ := wp_ne_somewhere L (PeriodPair.weierstrassP L (L.ω₁ / 2))
  exact hne (hO.is_const_of_deriv_eq_zero hc hd hd' hp L.ω₁_div_two_notMem_lattice)

theorem hasDerivAt_wp (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L z) z := by
  have := (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  rwa [PeriodPair.deriv_weierstrassP] at this

theorem derivWeierstrassP_sq_eventuallyEq (L : PeriodPair) {v : ℂ} (hv : v ∉ L.lattice) :
    (fun z => PeriodPair.derivWeierstrassP L z ^ 2) =ᶠ[𝓝 v]
      (fun z => 4 * PeriodPair.weierstrassP L z ^ 3 - L.g₂ * PeriodPair.weierstrassP L z - L.g₃) := by
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hv] with z hz
  exact L.derivWeierstrassP_sq z hz

theorem deriv_derivWeierstrassP (L : PeriodPair) {u : ℂ} (hu : u ∉ L.lattice) :
    HasDerivAt (PeriodPair.derivWeierstrassP L)
      (6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2) u := by
  have hA : AnalyticAt ℂ (PeriodPair.derivWeierstrassP L) u :=
    L.analyticOnNhd_derivWeierstrassP u hu
  suffices hs : deriv (PeriodPair.derivWeierstrassP L) u =
      6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2 by
    rw [← hs]; exact hA.differentiableAt.hasDerivAt
  have key : ∀ v, v ∉ L.lattice → PeriodPair.derivWeierstrassP L v ≠ 0 →
      deriv (PeriodPair.derivWeierstrassP L) v =
        6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2 := by
    intro v hv hne
    have hD := (L.analyticOnNhd_derivWeierstrassP v hv).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun z => PeriodPair.derivWeierstrassP L z ^ 2)
        (2 * PeriodPair.derivWeierstrassP L v * deriv (PeriodPair.derivWeierstrassP L) v) v := by
      exact (hD.fun_pow 2).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun z => 4 * PeriodPair.weierstrassP L z ^ 3 -
          L.g₂ * PeriodPair.weierstrassP L z - L.g₃)
        ((12 * PeriodPair.weierstrassP L v ^ 2 - L.g₂) * PeriodPair.derivWeierstrassP L v) v := by
      have hP := hasDerivAt_wp L hv
      exact ((((hP.fun_pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃).congr_deriv
        (by norm_num; ring)
    have h3 := h1.unique (h2.congr_of_eventuallyEq (derivWeierstrassP_sq_eventuallyEq L hv))
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hne)
    linear_combination h3
  obtain ⟨p, hp, hpne⟩ := exists_derivWeierstrassP_ne_zero L
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := compl_preconn (lat_countable L)
  have hiso := isolated_zeros hc L.analyticOnNhd_derivWeierstrassP hp hpne hu
  have hcont : ContinuousAt (fun v => deriv (PeriodPair.derivWeierstrassP L) v -
      (6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2)) u := by
    have h1 : ContinuousAt (deriv (PeriodPair.derivWeierstrassP L)) u := hA.deriv.continuousAt
    have h2 : ContinuousAt (PeriodPair.weierstrassP L) u :=
      (L.analyticOnNhd_weierstrassP u hu).continuousAt
    exact h1.sub (((h2.pow 2).const_mul 6).sub continuousAt_const)
  have hev : ∀ᶠ v in 𝓝[≠] u, deriv (PeriodPair.derivWeierstrassP L) v -
      (6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2) = 0 := by
    filter_upwards [hiso, mem_nhdsWithin_of_mem_nhds
      (L.isClosed_lattice.isOpen_compl.mem_nhds hu)] with v hv hvO
    rw [key v hvO hv, sub_self]
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {u}ᶜ))
  have := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun v hv => hv.symm))
  exact sub_eq_zero.mp this

theorem open_ne {O : Set ℂ} (hO : IsOpen O) {F : ℂ → ℂ} (hF : ContinuousOn F O) (b : ℂ) :
    IsOpen {z | z ∈ O ∧ F z ≠ b} :=
  hF.isOpen_inter_preimage hO isOpen_ne

theorem isPreconnected_of_countable_compl {V : Set ℂ} (h : Vᶜ.Countable) : IsPreconnected V := by
  simpa using compl_preconn h

theorem nonempty_of_compl {V : Set ℂ} (h : Vᶜ.Countable) : V.Nonempty := by
  simpa using (h.dense_compl ℂ).nonempty

theorem lat_mem_add (L : PeriodPair) {z l : ℂ} (hl : l ∈ L.lattice) :
    z + l ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hl

theorem omega1_ne (L : PeriodPair) : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0
  simpa using this

theorem indep_int (L : PeriodPair) {m n : ℤ} (h : (m : ℂ) * L.ω₁ = n * L.ω₂) :
    m = 0 ∧ n = 0 := by
  have := LinearIndependent.pair_iff.mp L.indep (m : ℝ) (-(n : ℝ)) (by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    linear_combination h)
  refine ⟨by exact_mod_cast this.1, ?_⟩
  have h2 := this.2
  exact_mod_cast neg_eq_zero.mp h2

theorem not_singular (L : PeriodPair) {z₁ : ℂ} (hz₁ : z₁ ∉ L.lattice)
    (hd : PeriodPair.derivWeierstrassP L z₁ = 0) :
    12 * PeriodPair.weierstrassP L z₁ ^ 2 ≠ L.g₂ := by
  intro hg
  obtain ⟨a, ha⟩ : ∃ a, PeriodPair.weierstrassP L z₁ = a := ⟨_, rfl⟩
  rw [ha] at hg
  have hode := L.derivWeierstrassP_sq z₁ hz₁
  rw [hd, ha] at hode
  have hg3 : L.g₃ = -8 * a ^ 3 := by linear_combination hode + a * hg
  have fac : ∀ z, z ∉ L.lattice → PeriodPair.derivWeierstrassP L z ^ 2 =
      4 * (PeriodPair.weierstrassP L z - a) ^ 2 * (PeriodPair.weierstrassP L z + 2 * a) := by
    intro z hz
    linear_combination L.derivWeierstrassP_sq z hz + PeriodPair.weierstrassP L z * hg - hg3
  set V : Set ℂ := {z | z ∉ L.lattice ∧ PeriodPair.derivWeierstrassP L z ≠ 0 ∧
      PeriodPair.weierstrassP L z ≠ a} with hV
  have hO : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := compl_preconn (lat_countable L)
  have hVopen : IsOpen V := by
    have hO1 := open_ne hO L.differentiableOn_derivWeierstrassP.continuousOn 0
    have := open_ne hO1 (L.differentiableOn_weierstrassP.continuousOn.mono
      (fun z hz => hz.1)) a
    convert this using 1
    ext z
    simp [hV, and_assoc]
  have hVc : Vᶜ.Countable := by
    obtain ⟨p1, hp1, hp1'⟩ := exists_derivWeierstrassP_ne_zero L
    obtain ⟨p2, hp2, hp2'⟩ := wp_ne_somewhere L a
    have hA2 : AnalyticOnNhd ℂ (fun z => PeriodPair.weierstrassP L z - a)
        (L.lattice : Set ℂ)ᶜ := fun z hz => (L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const
    have c1 := zeros_countable hc L.analyticOnNhd_derivWeierstrassP hp1 hp1'
    have c2 := zeros_countable hc hA2 hp2 (sub_ne_zero.mpr hp2')
    refine ((lat_countable L).union (c1.union c2)).mono ?_
    intro z hz
    by_cases hzL : z ∈ L.lattice
    · exact Or.inl hzL
    · right
      by_cases hD0 : PeriodPair.derivWeierstrassP L z = 0
      · exact Or.inl ⟨hzL, hD0⟩
      · right
        refine ⟨hzL, ?_⟩
        by_contra hPa
        exact hz ⟨hzL, hD0, fun e => hPa (sub_eq_zero.mpr e)⟩
  have hVpc : IsPreconnected V := isPreconnected_of_countable_compl hVc
  obtain ⟨p, hp⟩ := nonempty_of_compl hVc
  have hVper : ∀ z ∈ V, ∀ l ∈ L.lattice, z + l ∈ V := by
    intro z hz l hl
    refine ⟨fun e => hz.1 ((lat_mem_add L hl).mp e), ?_, ?_⟩
    · rw [derivWeierstrassP_add_lattice L z hl]; exact hz.2.1
    · rw [wp_add_lat L z hl]; exact hz.2.2
  obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, h = fun z => PeriodPair.derivWeierstrassP L z /
      (2 * (PeriodPair.weierstrassP L z - a)) := ⟨_, rfl⟩
  have hhper : ∀ z, ∀ l ∈ L.lattice, h (z + l) = h z := by
    intro z l hl
    rw [hh]
    simp only [wp_add_lat L z hl, derivWeierstrassP_add_lattice L z hl]
  have hsq : ∀ z ∈ V, h z ^ 2 = PeriodPair.weierstrassP L z + 2 * a := by
    intro z hz
    have hne : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
    rw [hh, div_pow, fac z hz.1]
    field_simp
    ring
  have hder : ∀ z ∈ V, HasDerivAt h (PeriodPair.weierstrassP L z - a) z := by
    intro z hz
    have hne : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
    have hne2 : 2 * (PeriodPair.weierstrassP L z - a) ≠ 0 := mul_ne_zero two_ne_zero hne
    have h1 := (deriv_derivWeierstrassP L hz.1).div (((hasDerivAt_wp L hz.1).sub_const a).const_mul 2) hne2
    rw [hh]
    refine h1.congr_deriv ?_
    rw [div_eq_iff (pow_ne_zero 2 hne2)]
    linear_combination (-2) * fac z hz.1 + (PeriodPair.weierstrassP L z - a) * hg
  by_cases ha0 : a = 0
  · have hG : ∀ z ∈ V, HasDerivAt (fun z => (h z)⁻¹ + z) 0 z := by
      intro z hz
      have hne : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
      have hhz : h z ≠ 0 := by
        rw [hh]; exact div_ne_zero hz.2.1 (mul_ne_zero two_ne_zero hne)
      have hP0 : PeriodPair.weierstrassP L z ≠ 0 := by
        have := hz.2.2; rwa [ha0] at this
      have h1 := ((hder z hz).inv hhz).add (hasDerivAt_id' z)
      refine h1.congr_deriv ?_
      rw [hsq z hz, ha0, sub_zero, mul_zero, add_zero, neg_div, div_self hP0]
      ring
    have hdiffon : DifferentiableOn ℂ (fun z => (h z)⁻¹ + z) V :=
      fun z hz => (hG z hz).differentiableAt.differentiableWithinAt
    have hzero : Set.EqOn (deriv (fun z => (h z)⁻¹ + z)) 0 V := fun z hz => (hG z hz).deriv
    have hp1 : p + L.ω₁ ∈ V := hVper p hp L.ω₁ L.ω₁_mem_lattice
    have e := hVopen.is_const_of_deriv_eq_zero hVpc hdiffon hzero hp1 hp
    simp only [hhper p L.ω₁ L.ω₁_mem_lattice] at e
    exact omega1_ne L (by linear_combination e)
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (3 * a) two_pos
    have hs0 : s ≠ 0 := by
      rintro rfl
      apply ha0
      linear_combination -hs / 3
    have hwit : ∀ z ∈ V, ∀ t : ℂ, t ^ 2 = s ^ 2 → h z = t → False := by
      intro z hz t ht e
      have e2 := hsq z hz
      rw [e, ht] at e2
      exact hz.2.2 (by linear_combination -e2 + hs)
    have hder' : ∀ z ∈ V, HasDerivAt h (h z ^ 2 - s ^ 2) z := by
      intro z hz
      refine (hder z hz).congr_deriv ?_
      rw [hsq z hz, hs]
      ring
    have hq : ∀ z ∈ V, HasDerivAt
        (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z)) 0 z := by
      intro z hz
      have hne : h z + s ≠ 0 := fun e =>
        hwit z hz (-s) (by ring) (by linear_combination e)
      have h1 := (((hder' z hz).sub_const s).div ((hder' z hz).add_const s) hne).mul
        (((hasDerivAt_id' z).const_mul (-(2 * s))).cexp)
      refine h1.congr_deriv ?_
      simp only [Pi.div_apply]
      field_simp
      ring
    have hdiffon : DifferentiableOn ℂ
        (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z)) V :=
      fun z hz => (hq z hz).differentiableAt.differentiableWithinAt
    have hzero : Set.EqOn
        (deriv (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z))) 0 V :=
      fun z hz => (hq z hz).deriv
    have key : ∀ l ∈ L.lattice, Complex.exp (-(2 * s) * l) = 1 := by
      intro l hl
      have hpl : p + l ∈ V := hVper p hp l hl
      have e := hVopen.is_const_of_deriv_eq_zero hVpc hdiffon hzero hpl hp
      simp only [hhper p l hl] at e
      have hq0 : (h p - s) / (h p + s) ≠ 0 :=
        div_ne_zero (fun e' => hwit p hp s rfl (by linear_combination e'))
          (fun e' => hwit p hp (-s) (by ring) (by linear_combination e'))
      rw [mul_add, Complex.exp_add] at e
      have e3 : (h p - s) / (h p + s) * Complex.exp (-(2 * s) * p) *
          (Complex.exp (-(2 * s) * l) - 1) = 0 := by linear_combination e
      rcases mul_eq_zero.mp e3 with e4 | e4
      · exact absurd e4 (mul_ne_zero hq0 (Complex.exp_ne_zero _))
      · exact sub_eq_zero.mp e4
    obtain ⟨n1, hn1⟩ := Complex.exp_eq_one_iff.mp (key _ L.ω₁_mem_lattice)
    obtain ⟨n2, hn2⟩ := Complex.exp_eq_one_iff.mp (key _ L.ω₂_mem_lattice)
    have h2s : -(2 * s) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero hs0)
    have hrel : (n2 : ℂ) * L.ω₁ = n1 * L.ω₂ := by
      have e5 : -(2 * s) * ((n2 : ℂ) * L.ω₁ - n1 * L.ω₂) = 0 := by
        linear_combination (n2 : ℂ) * hn1 - (n1 : ℂ) * hn2
      linear_combination (mul_eq_zero.mp e5).resolve_left h2s
    obtain ⟨_, hn1z⟩ := indep_int L hrel
    have e6 : -(2 * s) * L.ω₁ = 0 := by rw [hn1, hn1z]; simp
    rcases mul_eq_zero.mp e6 with e7 | e7
    · exact h2s e7
    · exact omega1_ne L e7

theorem latticeCubicCurve_nonsingular (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L c).toAffine.Nonsingular (IsogenyEstimate.TranscendenceArgument.U.xL L c z) (IsogenyEstimate.TranscendenceArgument.U.yL L z) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  have hode := L.derivWeierstrassP_sq z hz
  refine ⟨?_, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff']
    simp only [IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve, IsogenyEstimate.TranscendenceArgument.U.xL, IsogenyEstimate.TranscendenceArgument.U.yL]
    linear_combination (1 / 4) * hode
  · by_cases hd : PeriodPair.derivWeierstrassP L z = 0
    · left
      have hns := not_singular L hz hd
      intro e
      apply hns
      simp only [IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve, IsogenyEstimate.TranscendenceArgument.U.xL, IsogenyEstimate.TranscendenceArgument.U.yL] at e
      linear_combination -4 * e
    · right
      intro e
      apply hd
      simp only [IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve, IsogenyEstimate.TranscendenceArgument.U.xL, IsogenyEstimate.TranscendenceArgument.U.yL] at e
      linear_combination e

theorem psi_some (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L c (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L c) z = .some _ _ (latticeCubicCurve_nonsingular L c hz) := by
  unfold IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation
  rw [dif_pos ⟨hz, latticeCubicCurve_nonsingular L c hz⟩]

theorem psi_lat (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∈ L.lattice) :
    IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L c (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L c) z = 0 := by
  unfold IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation
  rw [dif_neg (fun h => h.1 hz)]

theorem wp_zero_rel (L : PeriodPair) (z : ℂ) :
    PeriodPair.weierstrassP L z = L.weierstrassPExcept 0 z + 1 / z ^ 2 := by
  rw [wp_eq_except L (Submodule.zero_mem _) z]
  simp

theorem derivWeierstrassP_eq_except_zero_sub (L : PeriodPair) (z : ℂ) :
    PeriodPair.derivWeierstrassP L z = L.derivWeierstrassPExcept 0 z - 2 / z ^ 3 := by
  have h : L.derivWeierstrassPExcept 0 z = PeriodPair.derivWeierstrassP L z + 2 / (z - 0) ^ 3 :=
    L.derivWeierstrassPExcept_def ⟨0, Submodule.zero_mem _⟩ z
  rw [sub_zero] at h
  linear_combination -h

theorem hasDerivAt_wp_sub (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    HasDerivAt (fun t => PeriodPair.weierstrassP L (w - t))
      (-PeriodPair.derivWeierstrassP L (w - z)) z := by
  have h1 := (hasDerivAt_wp L h).comp z ((hasDerivAt_id' z).const_sub w)
  exact h1.congr_deriv (by ring)

theorem hasDerivAt_derivWeierstrassP_sub (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    HasDerivAt (fun t => PeriodPair.derivWeierstrassP L (w - t))
      (-(6 * PeriodPair.weierstrassP L (w - z) ^ 2 - L.g₂ / 2)) z := by
  have h1 := (deriv_derivWeierstrassP L h).comp z ((hasDerivAt_id' z).const_sub w)
  exact h1.congr_deriv (by ring)

def goodSet (L : PeriodPair) (w : ℂ) : Set ℂ :=
  {z | z ∉ L.lattice ∧ w - z ∉ L.lattice ∧
    PeriodPair.weierstrassP L z ≠ PeriodPair.weierstrassP L (w - z)}

def weierstrassChordSlope (L : PeriodPair) (w z : ℂ) : ℂ :=
  (PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z)) /
    (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)))

theorem shift_countable (L : PeriodPair) (w : ℂ) : {z : ℂ | w - z ∈ L.lattice}.Countable := by
  refine ((lat_countable L).image (fun l => w - l)).mono ?_
  intro z hz
  exact ⟨w - z, hz, by ring⟩

theorem isOpen_notMem_lattice_and_sub_notMem (L : PeriodPair) (w : ℂ) :
    IsOpen {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} := by
  have h1 : IsOpen {z : ℂ | z ∉ L.lattice} := L.isClosed_lattice.isOpen_compl
  have h2 : IsOpen {z : ℂ | w - z ∉ L.lattice} :=
    L.isClosed_lattice.isOpen_compl.preimage (continuous_const.sub continuous_id)
  exact h1.inter h2

theorem countable_compl_notMem_lattice_and_sub_notMem (L : PeriodPair) (w : ℂ) :
    ({z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice})ᶜ.Countable := by
  refine ((lat_countable L).union (shift_countable L w)).mono ?_
  intro z hz
  by_cases h : z ∈ L.lattice
  · exact Or.inl h
  · right
    by_contra h'
    exact hz ⟨h, h'⟩

theorem analyticAt_weierstrassP_sub (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    AnalyticAt ℂ (fun t => PeriodPair.weierstrassP L (w - t)) z :=
  (L.analyticOnNhd_weierstrassP (w - z) h).comp
    (analyticAt_const.sub analyticAt_id : AnalyticAt ℂ (fun t : ℂ => w - t) z)

theorem analyticAt_derivWeierstrassP_sub (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    AnalyticAt ℂ (fun t => PeriodPair.derivWeierstrassP L (w - t)) z :=
  (L.analyticOnNhd_derivWeierstrassP (w - z) h).comp
    (analyticAt_const.sub analyticAt_id : AnalyticAt ℂ (fun t : ℂ => w - t) z)

theorem goodSet_open (L : PeriodPair) (w : ℂ) : IsOpen (goodSet L w) := by
  have hF : ContinuousOn
      (fun z => PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))
      {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} := fun z hz =>
    ((L.analyticOnNhd_weierstrassP z hz.1).continuousAt.sub
      (analyticAt_weierstrassP_sub L hz.2).continuousAt).continuousWithinAt
  have := open_ne (isOpen_notMem_lattice_and_sub_notMem L w) hF 0
  convert this using 1
  ext z
  simp [goodSet, sub_eq_zero, and_assoc]

theorem goodSet_compl (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    (goodSet L w)ᶜ.Countable := by
  have hpc : IsPreconnected {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} :=
    isPreconnected_of_countable_compl (countable_compl_notMem_lattice_and_sub_notMem L w)
  have hA : AnalyticOnNhd ℂ
      (fun z => PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))
      {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} :=
    fun z hz => (L.analyticOnNhd_weierstrassP z hz.1).sub (analyticAt_weierstrassP_sub L hz.2)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have hwit : ∃ p ∈ {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice},
      PeriodPair.weierstrassP L p - PeriodPair.weierstrassP L (w - p) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply wp_not_analytic L (analyticAt_weierstrassP_sub L hw0)
    have hev : ∀ᶠ t in 𝓝 (0:ℂ), w - t ∉ L.lattice :=
      (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
        (L.isClosed_lattice.isOpen_compl.mem_nhds hw0)
    filter_upwards [ev_notin L, mem_nhdsWithin_of_mem_nhds hev] with t ht1 ht2
    exact sub_eq_zero.mp (hcon t ⟨ht1, ht2⟩)
  obtain ⟨p, hp, hpne⟩ := hwit
  have c1 := zeros_countable hpc hA hp hpne
  refine ((countable_compl_notMem_lattice_and_sub_notMem L w).union c1).mono ?_
  intro z hz
  by_cases h : z ∈ {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice}
  · right
    refine ⟨h, ?_⟩
    by_contra h'
    exact hz ⟨h.1, h.2, fun e => h' (sub_eq_zero.mpr e)⟩
  · exact Or.inl h

theorem neBot_nhdsWithin_goodSet (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    (𝓝[goodSet L w] (0:ℂ)).NeBot := by
  have hd : Dense (goodSet L w) := by simpa using (goodSet_compl L hw).dense_compl ℂ
  exact mem_closure_iff_nhdsWithin_neBot.mp (hd.closure_eq ▸ Set.mem_univ _)

theorem goodSet_le (L : PeriodPair) (w : ℂ) : 𝓝[goodSet L w] (0:ℂ) ≤ 𝓝[≠] 0 :=
  nhdsWithin_mono _ (fun z hz h => hz.1 (by rw [Set.mem_singleton_iff.mp h]; exact Submodule.zero_mem _))

theorem hasDerivAt_chordSlope (L : PeriodPair) {w z : ℂ} (hz : z ∈ goodSet L w) :
    HasDerivAt (weierstrassChordSlope L w) (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) z := by
  have hne : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  have hne2 := mul_ne_zero (two_ne_zero (α := ℂ)) hne
  have h1 := ((deriv_derivWeierstrassP L hz.1).sub (hasDerivAt_derivWeierstrassP_sub L hz.2.1)).div
    (((hasDerivAt_wp L hz.1).sub (hasDerivAt_wp_sub L hz.2.1)).const_mul 2) hne2
  have e1 := L.derivWeierstrassP_sq z hz.1
  have e2 := L.derivWeierstrassP_sq (w - z) hz.2.1
  show HasDerivAt (fun t => (PeriodPair.derivWeierstrassP L t - PeriodPair.derivWeierstrassP L (w - t)) /
    (2 * (PeriodPair.weierstrassP L t - PeriodPair.weierstrassP L (w - t)))) _ z
  refine h1.congr_deriv ?_
  simp only [Pi.sub_apply]
  rw [div_eq_iff (pow_ne_zero 2 hne2)]
  linear_combination -2 * e1 + 2 * e2

theorem two_mul_chordSlope_mul_sub_eq (L : PeriodPair) {w z : ℂ} (hz : z ∈ goodSet L w) :
    2 * weierstrassChordSlope L w z * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) =
      PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z) := by
  have hne : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  unfold weierstrassChordSlope
  calc _ = (PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z)) /
        (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))) *
        (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))) := by ring
    _ = _ := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hne)

theorem alg_m (z m q r p2 d2 Pz Dz : ℂ) (hz0 : z ≠ 0) (hne : Pz - p2 ≠ 0)
    (hPz : Pz = q + 1 / z ^ 2) (hDz : Dz = r - 2 / z ^ 3) (hl : 2 * m * (Pz - p2) = Dz - d2) :
    1 + z ^ 2 * (q - p2) ≠ 0 ∧
      m = -1 / z + z * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) := by
  have hP2 : z ^ 2 * Pz = z ^ 2 * q + 1 := by
    rw [hPz, mul_add, mul_one_div_cancel (pow_ne_zero 2 hz0)]
  have hD3 : z ^ 3 * Dz = z ^ 3 * r - 2 := by
    rw [hDz, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 3 hz0)]
  have hdeq : 1 + z ^ 2 * (q - p2) = z ^ 2 * (Pz - p2) := by linear_combination -hP2
  have hden : 1 + z ^ 2 * (q - p2) ≠ 0 := by
    rw [hdeq]; exact mul_ne_zero (pow_ne_zero 2 hz0) hne
  refine ⟨hden, ?_⟩
  have key : m * (z * (1 + z ^ 2 * (q - p2))) =
      -(1 + z ^ 2 * (q - p2)) + z ^ 2 * (z * r / 2 + q - z * d2 / 2 - p2) := by
    linear_combination (z ^ 3 / 2) * hl - (m * z) * hP2 + (1 / 2) * hD3
  have hm' : m = (-(1 + z ^ 2 * (q - p2)) + z ^ 2 * (z * r / 2 + q - z * d2 / 2 - p2)) /
      (z * (1 + z ^ 2 * (q - p2))) := by
    rw [eq_div_iff (mul_ne_zero hz0 hden)]; exact key
  rw [hm']
  field_simp
  try ring

theorem alg_X (c z m q r p2 d2 Pz Dz : ℂ) (hz0 : z ≠ 0) (hne : Pz - p2 ≠ 0)
    (hPz : Pz = q + 1 / z ^ 2) (hDz : Dz = r - 2 / z ^ 3) (hl : 2 * m * (Pz - p2) = Dz - d2) :
    m ^ 2 - c - (Pz - c / 3) - (p2 - c / 3) =
      -2 * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) +
        z ^ 2 * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) ^ 2 - c -
          (q - c / 3) - (p2 - c / 3) := by
  obtain ⟨hden, hm⟩ := alg_m z m q r p2 d2 Pz Dz hz0 hne hPz hDz hl
  rw [hm, hPz]
  field_simp
  ring

theorem alg_Y (c z m q r p2 d2 Pz Dz Pw : ℂ) (hz0 : z ≠ 0) (hne : Pz - p2 ≠ 0)
    (hPz : Pz = q + 1 / z ^ 2) (hDz : Dz = r - 2 / z ^ 3) (hl : 2 * m * (Pz - p2) = Dz - d2) :
    -(Dz / 2 + m * ((Pw - c / 3) - (Pz - c / 3))) =
      -(r / 2 + z * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) * (Pw - q) -
        ((Pw - p2) / z + z * (Pw - q) * (q - p2) + (r - d2) / 2) / (1 + z ^ 2 * (q - p2))) := by
  obtain ⟨hden, hm⟩ := alg_m z m q r p2 d2 Pz Dz hz0 hne hPz hDz hl
  rw [hm, hPz, hDz]
  field_simp
  ring

theorem c0_tendsto {F : ℂ → ℂ} {s : Set ℂ} (h : ContinuousAt F 0) :
    Tendsto F (𝓝[s] 0) (𝓝 (F 0)) :=
  h.tendsto.mono_left nhdsWithin_le_nhds

theorem nu_cont (L : PeriodPair) {w : ℂ} (hw0 : w - 0 ∉ L.lattice) :
    ContinuousAt (fun t => (t * L.derivWeierstrassPExcept 0 t / 2 + L.weierstrassPExcept 0 t -
      t * PeriodPair.derivWeierstrassP L (w - t) / 2 - PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)))) 0 := by
  have hQc := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hRc := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have hPc := (analyticAt_weierstrassP_sub L hw0).continuousAt
  have hDc := (analyticAt_derivWeierstrassP_sub L hw0).continuousAt
  have hden0 : (1 : ℂ) + id 0 ^ 2 * (L.weierstrassPExcept 0 0 -
      PeriodPair.weierstrassP L (w - 0)) ≠ 0 := by simp
  exact (((((continuousAt_id.mul hRc).div_const 2).add hQc).sub
    ((continuousAt_id.mul hDc).div_const 2)).sub hPc).div
    (continuousAt_const.add ((continuousAt_id.pow 2).mul (hQc.sub hPc))) hden0

theorem chord_X (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) :
    ∀ z ∈ goodSet L w, weierstrassChordSlope L w z ^ 2 - c - (PeriodPair.weierstrassP L z - c / 3) -
      (PeriodPair.weierstrassP L (w - z) - c / 3) = PeriodPair.weierstrassP L w - c / 3 := by
  obtain ⟨X, hX⟩ : ∃ X : ℂ → ℂ, X = fun t => weierstrassChordSlope L w t ^ 2 - c -
      (PeriodPair.weierstrassP L t - c / 3) - (PeriodPair.weierstrassP L (w - t) - c / 3) :=
    ⟨_, rfl⟩
  have hXd : ∀ z ∈ goodSet L w, HasDerivAt X 0 z := by
    intro z hz
    have h1 := ((((hasDerivAt_chordSlope L hz).fun_pow 2).sub_const c).sub
      ((hasDerivAt_wp L hz.1).sub_const (c / 3))).sub
        ((hasDerivAt_wp_sub L hz.2.1).sub_const (c / 3))
    rw [hX]
    refine h1.congr_deriv ?_
    have hl := two_mul_chordSlope_mul_sub_eq L hz
    norm_num
    linear_combination hl
  obtain ⟨K, hK⟩ := (goodSet_open L w).exists_is_const_of_deriv_eq_zero
    (isPreconnected_of_countable_compl (goodSet_compl L hw))
    (fun z hz => (hXd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hXd z hz).deriv)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have hQc := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hPc := (analyticAt_weierstrassP_sub L hw0).continuousAt
  obtain ⟨nu, hnu⟩ : ∃ nu : ℂ → ℂ, nu = fun t => (t * L.derivWeierstrassPExcept 0 t / 2 +
      L.weierstrassPExcept 0 t - t * PeriodPair.derivWeierstrassP L (w - t) / 2 -
      PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t))) := ⟨_, rfl⟩
  have hnuc : ContinuousAt nu 0 := by rw [hnu]; exact nu_cont L hw0
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = fun t => -2 * nu t + t ^ 2 * nu t ^ 2 - c -
      (L.weierstrassPExcept 0 t - c / 3) - (PeriodPair.weierstrassP L (w - t) - c / 3) :=
    ⟨_, rfl⟩
  have hEc : ContinuousAt E 0 := by
    rw [hE]
    exact ((((continuousAt_const.mul hnuc).add ((continuousAt_id.pow 2).mul (hnuc.pow 2))).sub
      continuousAt_const).sub (hQc.sub continuousAt_const)).sub (hPc.sub continuousAt_const)
  have hE0 : E 0 = PeriodPair.weierstrassP L w - c / 3 := by
    rw [hE, hnu]
    simp
    try ring
  have hEX : ∀ z ∈ goodSet L w, X z = E z := by
    intro z hz
    have hz0 : z ≠ 0 := fun h => hz.1 (h ▸ Submodule.zero_mem _)
    rw [hX, hE, hnu]
    exact alg_X c z (weierstrassChordSlope L w z) (L.weierstrassPExcept 0 z) (L.derivWeierstrassPExcept 0 z)
      (PeriodPair.weierstrassP L (w - z)) (PeriodPair.derivWeierstrassP L (w - z))
      (PeriodPair.weierstrassP L z) (PeriodPair.derivWeierstrassP L z) hz0
      (sub_ne_zero.mpr hz.2.2) (wp_zero_rel L z) (derivWeierstrassP_eq_except_zero_sub L z) (two_mul_chordSlope_mul_sub_eq L hz)
  have := neBot_nhdsWithin_goodSet L hw
  have h1 : Tendsto E (𝓝[goodSet L w] 0) (𝓝 (E 0)) := c0_tendsto hEc
  have h2 : Tendsto E (𝓝[goodSet L w] 0) (𝓝 K) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => by
      rw [← hEX z hz, hK z hz])
  have hKv : K = PeriodPair.weierstrassP L w - c / 3 := by rw [tendsto_nhds_unique h2 h1, hE0]
  intro z hz
  have := hK z hz
  rw [hX] at this
  exact this.trans hKv

theorem chord_Y (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) :
    ∀ z ∈ goodSet L w, -(PeriodPair.derivWeierstrassP L z / 2 + weierstrassChordSlope L w z *
      ((PeriodPair.weierstrassP L w - c / 3) - (PeriodPair.weierstrassP L z - c / 3))) =
        PeriodPair.derivWeierstrassP L w / 2 := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℂ → ℂ, Y = fun t => -(PeriodPair.derivWeierstrassP L t / 2 +
      weierstrassChordSlope L w t * ((PeriodPair.weierstrassP L w - c / 3) -
        (PeriodPair.weierstrassP L t - c / 3))) := ⟨_, rfl⟩
  have hYd : ∀ z ∈ goodSet L w, HasDerivAt Y 0 z := by
    intro z hz
    have h1 := (((deriv_derivWeierstrassP L hz.1).div_const 2).add ((hasDerivAt_chordSlope L hz).mul
      ((hasDerivAt_const z (PeriodPair.weierstrassP L w - c / 3)).sub
        ((hasDerivAt_wp L hz.1).sub_const (c / 3))))).neg
    rw [hY]
    refine h1.congr_deriv ?_
    have hl := two_mul_chordSlope_mul_sub_eq L hz
    have hXv := chord_X L c hw z hz
    have e1 := L.derivWeierstrassP_sq z hz.1
    have e2 := L.derivWeierstrassP_sq (w - z) hz.2.1
    have hne : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
      sub_ne_zero.mpr hz.2.2
    simp only [Pi.sub_apply]
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) hne)
    linear_combination (-(2 * weierstrassChordSlope L w z * (PeriodPair.weierstrassP L z -
      PeriodPair.weierstrassP L (w - z)) - PeriodPair.derivWeierstrassP L z -
        PeriodPair.derivWeierstrassP L (w - z))) * hl + e1 - e2 +
      4 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) ^ 2 * hXv
  obtain ⟨K, hK⟩ := (goodSet_open L w).exists_is_const_of_deriv_eq_zero
    (isPreconnected_of_countable_compl (goodSet_compl L hw))
    (fun z hz => (hYd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hYd z hz).deriv)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have hQc := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hRc := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have hPc := (analyticAt_weierstrassP_sub L hw0).continuousAt
  have hDc := (analyticAt_derivWeierstrassP_sub L hw0).continuousAt
  obtain ⟨nu, hnu⟩ : ∃ nu : ℂ → ℂ, nu = fun t => (t * L.derivWeierstrassPExcept 0 t / 2 +
      L.weierstrassPExcept 0 t - t * PeriodPair.derivWeierstrassP L (w - t) / 2 -
      PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t))) := ⟨_, rfl⟩
  have hnuc : ContinuousAt nu 0 := by rw [hnu]; exact nu_cont L hw0
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = fun t => -(L.derivWeierstrassPExcept 0 t / 2 +
      t * nu t * (PeriodPair.weierstrassP L w - L.weierstrassPExcept 0 t) -
      ((PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t +
        t * (PeriodPair.weierstrassP L w - L.weierstrassPExcept 0 t) *
          (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)) +
        (L.derivWeierstrassPExcept 0 t - PeriodPair.derivWeierstrassP L (w - t)) / 2) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)))) := ⟨_, rfl⟩
  have hEY : ∀ z ∈ goodSet L w, Y z = E z := by
    intro z hz
    have hz0 : z ≠ 0 := fun h => hz.1 (h ▸ Submodule.zero_mem _)
    rw [hY, hE, hnu]
    exact alg_Y c z (weierstrassChordSlope L w z) (L.weierstrassPExcept 0 z) (L.derivWeierstrassPExcept 0 z)
      (PeriodPair.weierstrassP L (w - z)) (PeriodPair.derivWeierstrassP L (w - z))
      (PeriodPair.weierstrassP L z) (PeriodPair.derivWeierstrassP L z)
      (PeriodPair.weierstrassP L w) hz0
      (sub_ne_zero.mpr hz.2.2) (wp_zero_rel L z) (derivWeierstrassP_eq_except_zero_sub L z) (two_mul_chordSlope_mul_sub_eq L hz)
  have := neBot_nhdsWithin_goodSet L hw
  have hg0 := hasDerivAt_wp_sub L (w := w) (z := 0) hw0
  have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hg0).neg
  have hS : Tendsto (fun t => (PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t)
      (𝓝[goodSet L w] 0) (𝓝 (PeriodPair.derivWeierstrassP L w)) := by
    have e : ∀ t : ℂ, -(t⁻¹ • (PeriodPair.weierstrassP L (w - (0 + t)) -
        PeriodPair.weierstrassP L (w - 0))) =
        (PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t := by
      intro t
      simp only [smul_eq_mul, zero_add, sub_zero]
      ring
    have h3 := hsl.congr e
    rw [neg_neg, sub_zero] at h3
    exact h3.mono_left (goodSet_le L w)
  have tid : Tendsto (fun t : ℂ => t) (𝓝[goodSet L w] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have tQ := c0_tendsto (s := goodSet L w) hQc
  have tR := c0_tendsto (s := goodSet L w) hRc
  have tP := c0_tendsto (s := goodSet L w) hPc
  have tD := c0_tendsto (s := goodSet L w) hDc
  have tn := c0_tendsto (s := goodSet L w) hnuc
  have tW : Tendsto (fun _ : ℂ => PeriodPair.weierstrassP L w) (𝓝[goodSet L w] 0)
      (𝓝 (PeriodPair.weierstrassP L w)) := tendsto_const_nhds
  have tden := (tendsto_const_nhds (x := (1 : ℂ))).add ((tid.pow 2).mul (tQ.sub tP))
  have hden0 : (1 : ℂ) + 0 ^ 2 * (L.weierstrassPExcept 0 0 -
      PeriodPair.weierstrassP L (w - 0)) ≠ 0 := by simp
  have hlim := ((((tR.div_const 2).add ((tid.mul tn).mul (tW.sub tQ))).sub
    (((hS.add ((tid.mul (tW.sub tQ)).mul (tQ.sub tP))).add ((tR.sub tD).div_const 2)).div
      tden hden0))).neg
  have h2 : Tendsto E (𝓝[goodSet L w] 0) (𝓝 K) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => by
      rw [← hEY z hz, hK z hz])
  rw [hE] at h2
  have hv := tendsto_nhds_unique h2 hlim
  have hKv : K = PeriodPair.derivWeierstrassP L w / 2 := by
    rw [hv]
    simp
    try ring
  intro z hz
  have := hK z hz
  rw [hY] at this
  exact this.trans hKv

theorem exists_notin_of_countable {S : Set ℂ} (h : S.Countable) : ∃ t, t ∉ S := by
  obtain ⟨t, ht⟩ := nonempty_of_compl (V := Sᶜ) (by simpa using h)
  exact ⟨t, ht⟩

theorem some_eq {W : WeierstrassCurve ℂ} {x y x' y' : ℂ} {h : W.toAffine.Nonsingular x y}
    {h' : W.toAffine.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = .some x' y' h' := by
  subst hx
  subst hy
  rfl

theorem psi_good (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) {z : ℂ}
    (hz : z ∈ goodSet L w) :
    IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L c (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L c) z + IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L c (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L c) (w - z) =
      IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L c (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L c) w := by
  have hX := chord_X L c hw z hz
  have hY := chord_Y L c hw z hz
  rw [psi_some L c hz.1, psi_some L c hz.2.1, psi_some L c hw]
  have hne : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  have hx : IsogenyEstimate.TranscendenceArgument.U.xL L c z ≠ IsogenyEstimate.TranscendenceArgument.U.xL L c (w - z) := by
    simp only [IsogenyEstimate.TranscendenceArgument.U.xL]
    intro e
    exact hne (by linear_combination e)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  have hsl : (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L c).toAffine.slope (IsogenyEstimate.TranscendenceArgument.U.xL L c z) (IsogenyEstimate.TranscendenceArgument.U.xL L c (w - z))
      (IsogenyEstimate.TranscendenceArgument.U.yL L z) (IsogenyEstimate.TranscendenceArgument.U.yL L (w - z)) = weierstrassChordSlope L w z := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hx' : IsogenyEstimate.TranscendenceArgument.U.xL L c z - IsogenyEstimate.TranscendenceArgument.U.xL L c (w - z) ≠ 0 := sub_ne_zero.mpr hx
    unfold weierstrassChordSlope
    rw [div_eq_div_iff hx' (mul_ne_zero two_ne_zero hne)]
    simp only [IsogenyEstimate.TranscendenceArgument.U.xL, IsogenyEstimate.TranscendenceArgument.U.yL]
    ring
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  rw [hsl]
  refine ⟨?_, ?_⟩
  · simp only [WeierstrassCurve.Affine.addX, IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve, IsogenyEstimate.TranscendenceArgument.U.xL]
    linear_combination hX
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve,
      IsogenyEstimate.TranscendenceArgument.U.xL, IsogenyEstimate.TranscendenceArgument.U.yL]
    linear_combination hY - weierstrassChordSlope L w z * hX

theorem psi_add_lat (L : PeriodPair) (c z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L c (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L c) (z + l) =
      IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L c (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L c) z := by
  by_cases hz : z ∈ L.lattice
  · rw [psi_lat L c hz, psi_lat L c (L.lattice.add_mem hz hl)]
  · have hzl : z + l ∉ L.lattice := fun h => hz ((lat_mem_add L hl).mp h)
    rw [psi_some L c hz, psi_some L c hzl]
    simp only [IsogenyEstimate.TranscendenceArgument.U.xL, IsogenyEstimate.TranscendenceArgument.U.yL, wp_add_lat L z hl, derivWeierstrassP_add_lattice L z hl]

theorem psi_neg (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L c (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L c) (-z) =
      -IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L c (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L c) z := by
  have hnz : -z ∉ L.lattice := fun h => hz (by simpa using L.lattice.neg_mem h)
  rw [psi_some L c hnz, psi_some L c hz, WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq, IsogenyEstimate.TranscendenceArgument.U.xL, IsogenyEstimate.TranscendenceArgument.U.yL,
    WeierstrassCurve.Affine.negY, IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve, PeriodPair.weierstrassP_neg,
    PeriodPair.derivWeierstrassP_neg]
  refine ⟨trivial, ?_⟩
  ring

theorem weierstrassParam_add_sub_aux (L : PeriodPair) (c w z : ℂ) (hw : w ∉ L.lattice) :
    IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L c (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L c) z + IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L c (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L c) (w - z) =
      IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L c (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L c) w := by
  by_cases hz : z ∈ L.lattice
  · rw [psi_lat L c hz, zero_add, sub_eq_add_neg, psi_add_lat L c w (L.lattice.neg_mem hz)]
  by_cases hwz : w - z ∈ L.lattice
  · rw [psi_lat L c hwz, add_zero]
    have e : z = w + -(w - z) := by ring
    rw [e, psi_add_lat L c w (L.lattice.neg_mem hwz)]
  have B1 := goodSet_compl L hwz
  have B2b : {t : ℂ | z + t ∈ L.lattice}.Countable := by
    refine ((lat_countable L).image (fun l => l - z)).mono ?_
    intro t ht
    exact ⟨z + t, ht, by ring⟩
  have B2c : {t : ℂ | t ∈ (L.lattice : Set ℂ)ᶜ ∧
      PeriodPair.weierstrassP L t - PeriodPair.weierstrassP L z = 0}.Countable := by
    obtain ⟨p, hp, hpne⟩ := wp_ne_somewhere L (PeriodPair.weierstrassP L z)
    exact zeros_countable (compl_preconn (lat_countable L))
      (fun t ht => (L.analyticOnNhd_weierstrassP t ht).sub analyticAt_const) hp
      (sub_ne_zero.mpr hpne)
  have B3 : {t : ℂ | z + t ∈ (goodSet L w)ᶜ}.Countable := by
    refine ((goodSet_compl L hw).image (fun u => u - z)).mono ?_
    intro t ht
    exact ⟨z + t, ht, by ring⟩
  obtain ⟨t, ht⟩ := exists_notin_of_countable
    (((B1.union (lat_countable L)).union (B2b.union B2c)).union B3)
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, not_not, Set.mem_ofPred_eq,
    SetLike.mem_coe] at ht
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := ht
  have g1 := psi_good L c hwz h1
  have g2 : z ∈ goodSet L (z + t) := by
    refine ⟨hz, ?_, ?_⟩
    · rw [show z + t - z = t by ring]; exact h2
    · rw [show z + t - z = t by ring]
      intro e
      exact h4 ⟨h2, sub_eq_zero.mpr e.symm⟩
  have g3 := psi_good L c hw h5
  have g4 := psi_good L c h3 g2
  rw [show z + t - z = t by ring] at g4
  rw [show w - (z + t) = w - z - t by ring] at g3
  rw [← g1, ← add_assoc, g4, g3]

theorem weierstrassParam_add_aux (L : PeriodPair) (c a b : ℂ) :
    IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L c (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L c) (a + b) =
      IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L c (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L c) a + IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L c (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L c) b := by
  by_cases hab : a + b ∈ L.lattice
  · rw [psi_lat L c hab]
    by_cases ha : a ∈ L.lattice
    · have hb : b ∈ L.lattice := by
        have := L.lattice.sub_mem hab ha
        rwa [add_sub_cancel_left] at this
      rw [psi_lat L c ha, psi_lat L c hb, add_zero]
    · have hb : b = -a + (a + b) := by ring
      rw [hb, psi_add_lat L c (-a) hab, psi_neg L c ha, add_neg_cancel]
  · have := weierstrassParam_add_sub_aux L c (a + b) a hab
    rw [show a + b - a = b by ring] at this
    exact this.symm

theorem psi_zero_iff (L : PeriodPair) (c z : ℂ) :
    IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L c (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L c) z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun h => ?_, psi_lat L c⟩
  by_contra hz
  rw [psi_some L c hz] at h
  exact WeierstrassCurve.Affine.Point.some_ne_zero _ h

theorem psi_onto (L : PeriodPair) (c : ℂ) :
    Function.Surjective (IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L c (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L c)) := by
  intro P0
  rcases P0 with _ | ⟨x0, y0, h0⟩
  · exact ⟨0, psi_lat L c (Submodule.zero_mem _)⟩
  · obtain ⟨z, hz, hPz⟩ := exists_weierstrassP_eq₂ L (x0 + c / 3)
    have hx : IsogenyEstimate.TranscendenceArgument.U.xL L c z = x0 := by simp [IsogenyEstimate.TranscendenceArgument.U.xL, hPz]
    have e1 := (latticeCubicCurve_nonsingular L c hz).1
    have e0 := h0.1
    rw [WeierstrassCurve.Affine.equation_iff'] at e1 e0
    rw [hx] at e1
    simp only [IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve] at e1 e0
    have hy : (IsogenyEstimate.TranscendenceArgument.U.yL L z - y0) * (IsogenyEstimate.TranscendenceArgument.U.yL L z + y0) = 0 := by
      linear_combination e1 - e0
    rcases mul_eq_zero.mp hy with h | h
    · refine ⟨z, ?_⟩
      rw [psi_some L c hz]
      exact some_eq hx (sub_eq_zero.mp h)
    · refine ⟨-z, ?_⟩
      rw [psi_neg L c hz, psi_some L c hz, WeierstrassCurve.Affine.Point.neg_some]
      refine some_eq hx ?_
      simp only [WeierstrassCurve.Affine.negY, IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve]
      linear_combination -h

theorem sub_mem_lattice_of_weierstrassP_eq_aux (L : PeriodPair) (a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b)
    (hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b) :
    a - b ∈ L.lattice := by
  have heq : IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L 0 (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L 0) a =
      IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L 0 (IsogenyEstimate.TranscendenceArgument.U.LatticeCubicCurve L 0) b := by
    rw [psi_some L 0 ha, psi_some L 0 hb]
    simp only [IsogenyEstimate.TranscendenceArgument.U.xL, IsogenyEstimate.TranscendenceArgument.U.yL, hP, hD]
  have h1 := weierstrassParam_add_aux L 0 a (-b)
  rw [psi_neg L 0 hb, ← heq, add_neg_cancel, ← sub_eq_add_neg] at h1
  exact (psi_zero_iff L 0 (a - b)).mp h1

end

end IsogenyEstimate.TranscendenceArgument.WeierstrassUniformization

namespace IsogenyEstimate.TranscendenceArgument

theorem sub_mem_lattice_of_weierstrassP_eq : IsogenyEstimate.TranscendenceArgument.U.U2a := fun L a b ha hb hP hD =>
  WeierstrassUniformization.sub_mem_lattice_of_weierstrassP_eq_aux L a b ha hb hP hD

theorem weierstrassParam_add_sub : IsogenyEstimate.TranscendenceArgument.U.U2b := fun L c w z hw => WeierstrassUniformization.weierstrassParam_add_sub_aux L c w z hw

theorem weierstrassParam_add : IsogenyEstimate.TranscendenceArgument.U.U2c := fun L c a b => WeierstrassUniformization.weierstrassParam_add_aux L c a b

theorem weierstrassP_surjective_off_lattice : IsogenyEstimate.TranscendenceArgument.U.U2d := fun L x0 => WeierstrassUniformization.exists_weierstrassP_eq₂ L x0

theorem U2_holds : IsogenyEstimate.TranscendenceArgument.U.U2 := fun L c =>
  ⟨WeierstrassUniformization.weierstrassParam_add_aux L c, WeierstrassUniformization.psi_zero_iff L c, WeierstrassUniformization.psi_onto L c⟩

end IsogenyEstimate.TranscendenceArgument
