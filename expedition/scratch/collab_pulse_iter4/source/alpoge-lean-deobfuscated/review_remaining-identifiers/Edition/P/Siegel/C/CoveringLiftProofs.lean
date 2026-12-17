/- Reading edition
Proves uniqueness of continuous lifts, analytic lifting on discs, path and homotopy
lifting for covering sets, and derives fiber joining across nearby generic directions and
from local sections.
-/

import P.Siegel.M.MonodromyConnectivityStatements
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)

theorem continuous_lift_unique : LiftUniqueness := by
  intro g d e _ _ h S Γ hc Y _ D f β β' hD hf hβ hβ' hm u0 hu0 h0 u hu
  have key := hD.induction₂ (fun x y => β x = β' x ↔ β y = β' y) (fun x hx => ?_)
    (fun x y z _ _ _ h1 h2 => h1.trans h2) (fun x y _ _ h1 => h1.symm) hu0 hu
  · exact key.1 h0
  by_cases hx0 : β x = β' x
  · obtain ⟨W, hW, hinj⟩ := hc.inj _ (hm x hx).1
    have h1 : ∀ᶠ y in 𝓝[D] x, (f y, β y) ∈ W := ((hf x hx).prodMk (hβ x hx)) hW
    have h2 : ∀ᶠ y in 𝓝[D] x, (f y, β' y) ∈ W := ((hf x hx).prodMk (hβ' x hx)) (by rw [hx0] at hW; exact hW)
    filter_upwards [h1, h2, self_mem_nhdsWithin] with y a1 a2 hy
    have := hinj ⟨(hm y hy).1, a1⟩ ⟨(hm y hy).2, a2⟩ rfl
    exact ⟨fun _ => congrArg Prod.snd this, fun _ => hx0⟩
  · have h1 : ∀ᶠ y in 𝓝[D] x, β y - β' y ≠ 0 :=
      ((hβ x hx).sub (hβ' x hx)).eventually_ne (sub_ne_zero.2 hx0)
    filter_upwards [h1] with y hy
    exact ⟨fun a => absurd a hx0, fun a => absurd a (sub_ne_zero.1 hy)⟩

theorem analytic_disc_lift : ReductionImplication3 := by
  intro hUpperHalfPlane g d e _ _ h S Γ hc c R f hR hf hMapSpec q hq
  have hI : ∀ u ∈ upperHalf, u + I ≠ 0 := by
    intro u hu h0
    have := congrArg Complex.im h0
    have hu' : 0 < u.im := hu
    simp at this
    linarith
  have hφ : ∀ u ∈ upperHalf, c + R * ((u - I) / (u + I)) ∈ ball c R := by
    intro u hu
    have hu' : 0 < u.im := hu
    have h1 : ‖u - I‖ < ‖u + I‖ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
      simp [Complex.normSq_apply]
      nlinarith
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    have h2 : ‖u - I‖ / ‖u + I‖ < 1 := (div_lt_one (norm_pos_iff.2 (hI u hu))).2 h1
    nlinarith
  have hRadiusCastNe : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hden : ∀ t ∈ ball c R, (R : ℂ) - (t - c) ≠ 0 := by
    intro t ht h0
    rw [mem_ball, dist_eq_norm, ← sub_eq_zero.1 h0, Complex.norm_real, Real.norm_of_nonneg hR.le] at ht
    exact lt_irrefl _ ht
  have hψ : ∀ t ∈ ball c R, I * ((R + (t - c)) / (R - (t - c))) ∈ upperHalf := by
    intro t ht
    have hd := hden t ht
    rw [mem_ball, dist_eq_norm] at ht
    generalize t - c = s at ht hd
    have h1 : s.re * s.re + s.im * s.im < R * R := by
      have := (sq_lt_sq₀ (norm_nonneg _) hR.le).2 ht
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      nlinarith
    show 0 < (I * ((R + s) / (R - s))).im
    have h2 : 0 < normSq (R - s) := normSq_pos.2 hd
    rw [I_mul_im, div_re, ← add_div]
    refine div_pos ?_ h2
    simp
    nlinarith
  have hinv : ∀ t ∈ ball c R, c + R * ((I * ((R + (t - c)) / (R - (t - c))) - I) /
      (I * ((R + (t - c)) / (R - (t - c))) + I)) = t := by
    intro t ht
    have hd := hden t ht
    have h2 := hI _ (hψ t ht)
    rw [← eq_sub_iff_add_eq', ← mul_div_assoc, div_eq_iff h2]
    field_simp
    ring
  have hIMem : I ∈ upperHalf := by show 0 < I.im; simp
  obtain ⟨β, hβ, hBeta, hBetaAux⟩ := hUpperHalfPlane g d e h S Γ hc (fun u => f (c + R * ((u - I) / (u + I))))
    (fun u hu => (hf _ (hφ u hu)).comp_of_eq (f := fun u => c + R * ((u - I) / (u + I)))
      (analyticAt_const.add (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).div
        (analyticAt_id.add analyticAt_const) (hI u hu)))) rfl)
    (fun u hu => hMapSpec _ (hφ u hu)) I hIMem q (by simpa using hq)
  refine ⟨fun t => β (I * ((R + (t - c)) / (R - (t - c)))), fun t ht => ?_, by simpa [hRadiusCastNe] using hBeta,
    fun t ht => ?_⟩
  · exact (hβ _ (hψ t ht)).comp_of_eq (f := fun t => I * ((R + (t - c)) / (R - (t - c))))
      (analyticAt_const.mul ((analyticAt_const.add (analyticAt_id.sub analyticAt_const)).div
        (analyticAt_const.sub (analyticAt_id.sub analyticAt_const)) (hden t ht))) rfl
  · have := hBetaAux _ (hψ t ht)
    simp only [hinv t ht] at this
    exact this

theorem path_and_homotopy_lifting : tracedHeight := by
  intro d Φ _ _ h S hc
  set U : Set (d → ℂ) := {w | eval w h ≠ 0} with hU
  have hCovering := hc.2.isCoveringMap_restrictPreimage
  set p : S → d → ℂ := fun p => p.1.1 with hp
  refine ⟨fun f q hf hq => ?_, fun H a c hH h1 hac ha hcc => ?_⟩
  · obtain ⟨Γ, hΓ, h0⟩ := hCovering.exists_path_lifts ⟨fun t => ⟨f t, hf t⟩, by fun_prop⟩ ⟨⟨(f 0, q), hq⟩, hf 0⟩ rfl
    refine ⟨⟨fun t => (Γ t).1.1.2, by fun_prop⟩, by simp [h0], fun t => ?_⟩
    have : (Γ t).1.1.1 = f t := congrArg Subtype.val (congrFun hΓ t)
    rw [← this]
    exact (Γ t).1.2
  · let H' : C(UnitInterval × UnitInterval, U) := ⟨fun x => ⟨H (x.2, x.1), hH _⟩, by fun_prop⟩
    let a' : C(UnitInterval, p ⁻¹' U) := ⟨fun s => ⟨⟨(H (s, 0), a s), ha s⟩, hH _⟩, by fun_prop⟩
    let c' : UnitInterval → p ⁻¹' U := fun t => ⟨⟨(H (0, t), c t), hcc t⟩, hH _⟩
    have hc' : Continuous c' := by fun_prop
    let L := hCovering.liftHomotopy H' a' (fun _ => rfl)
    have hL : ∀ x, U.restrictPreimage p (L x) = H' x := congrFun (hCovering.liftHomotopy_lifts H' a' fun _ => rfl)
    have hLiftZero : ∀ s, L (0, s) = a' s := hCovering.liftHomotopy_zero H' a' fun _ => rfl
    have e1 : (fun t => L (t, 0)) = c' := by
      refine hCovering.eq_of_comp_eq (by fun_prop) hc' (funext fun t => hL (t, 0)) 0 ?_
      rw [hLiftZero]
      exact Subtype.ext (Subtype.ext (Prod.ext rfl hac))
    have e2 : L (1, 1) = L (1, 0) := by
      refine hCovering.const_of_comp (g := fun s => L (1, s)) (by fun_prop) (fun s s' => ?_) 1 0
      rw [hL, hL]
      exact Subtype.ext ((h1 s).trans (h1 s').symm)
    refine ⟨⟨fun t => (L (t, 1)).1.1.2, by fun_prop⟩, ?_, ?_, fun t => ?_⟩
    · show (L (0, 1)).1.1.2 = a 1
      rw [hLiftZero]; rfl
    · show (L (1, 1)).1.1.2 = c 1
      rw [e2, congrFun e1 1]
    · have : (L (t, 1)).1.1.1 = H (1, t) := congrArg Subtype.val (hL (t, 1))
      rw [← this]
      exact (L (t, 1)).1.2

theorem exists_homotopy_lift (hl : tracedHeight) {d Φ : Type} [Fintype d] [TopologicalSpace Φ] {h : MvPolynomial d ℂ} {S : Set ((d → ℂ) × Φ)}
    (hc : ApproximableFamily h S) (H : UnitInterval → UnitInterval → d → ℂ) (a c : UnitInterval → Φ) (cH : Continuous fun x : UnitInterval × UnitInterval => H x.1 x.2)
    (hContA : Continuous a) (cc : Continuous c) (h0 : ∀ s t, eval (H s t) h ≠ 0) (h1 : ∀ s, H s 1 = H 0 1)
    (h2 : a 0 = c 0) (h3 : ∀ s, (H s 0, a s) ∈ S) (h4 : ∀ t, (H 0 t, c t) ∈ S) :
    ∃ c' : C(UnitInterval, Φ), c' 0 = a 1 ∧ c' 1 = c 1 ∧ ∀ t, (H 1 t, c' t) ∈ S :=
  (hl d Φ h S hc).2 ⟨_, cH⟩ ⟨a, hContA⟩ ⟨c, cc⟩ (fun x => h0 x.1 x.2) h1 h2 h3 h4

theorem joined_in_thickening : TracedHeightImplication := by
  intro hl push d Φ _ _ h S b o o' ρ q q' hc hfin hsep hPathSpec ⟨γ, hγ⟩
  obtain ⟨r, hr, hr0, hr1⟩ := push _ ρ hfin hsep
  have hq : (b, q) ∈ S := by simpa using (hγ 0).2
  have hn : ∀ t, (γ t).1 ∉ hPrimeCase h b o := fun t h0 => hc.1 _ (hγ t).2 h0
  have hrc : Continuous fun t => r (γ t).1 := hr.comp_continuous (by fun_prop) hn
  have hContR : Continuous fun x : UnitInterval × UnitInterval => r (γ x.2).1 := hrc.comp continuous_snd
  obtain ⟨c1, hContPath, hEndpoint, h12⟩ := exists_homotopy_lift hl hc
    (fun s t => b + ((((1 - (s : ℝ) : ℝ) : ℂ) * (γ t).1 + ((s : ℝ) : ℂ) * r (γ t).1) • o))
    (fun _ => q) (fun t => (γ t).2) (continuous_const.add (Continuous.smul (Continuous.add (by fun_prop)
      (Continuous.mul (by fun_prop) hContR)) continuous_const)) continuous_const (by fun_prop)
    (fun s t => by have := (hr1 _ (hn t)).2 s s.2; simpa only [hPrimeCase, Set.mem_setOf_eq] using this)
    (fun s => by simp [hr0]) (by simp) (fun s => by simpa [hr0] using hq) (fun t => by simpa using (hγ t).2)
  obtain ⟨c2, hCont9, h21, hEnd⟩ := exists_homotopy_lift hl hc (fun s t => b + r (γ t).1 • ((1 - (s : ℝ)) • o + (s : ℝ) • o'))
    (fun _ => q) c1 (continuous_const.add (Continuous.smul hContR (by fun_prop))) continuous_const c1.2
    (fun s t => by have := hPathSpec s s.2 _ (hr1 _ (hn t)).1; simpa only [hPrimeCase, Set.mem_setOf_eq] using this)
    (fun s => by simp [hr0]) (by simpa using hContPath.symm) (fun s => by simpa [hr0] using hq)
    (fun t => by simpa using h12 t)
  refine ⟨⟨⟨fun t => (r (γ t).1, c2 t), hrc.prodMk c2.2⟩, ?_, ?_⟩, fun t => ⟨(hr1 _ (hn t)).1, ?_⟩⟩
  · simpa [hr0] using hCont9
  · simpa [hr0] using h21.trans hEndpoint
  · simpa using hEnd t

theorem generic_join_transfer : GenericJoinedTransferAssembly := by
  intro hLift additional_joint_input_proof root move d Φ _ _ h D S b q q' hc hb hD o o' ho ho'
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have hfin : ∀ o, (hPrimeCase h b o).Finite := fun o => ((additional_joint_input_proof d h b hb).1 o).1
  refine (hLift d D hD0).isPreconnected.induction₂'
    (fun o o' => JoinedIn (valuation_condition_algebraic_iff S b o Set.univ) (0, q) (0, q') → JoinedIn (valuation_condition_algebraic_iff S b o' Set.univ) (0, q) (0, q'))
    (fun x hx => ?_) (fun x y z _ _ _ h1 h2 a => h2 (h1 a)) ho ho'
  obtain ⟨ρ, ε, hε, H⟩ := root d h b x hb hfin (hD x hx)
  have key : ∀ u ∈ ball x ε, ∀ v ∈ ball x ε, JoinedIn (valuation_condition_algebraic_iff S b u Set.univ) (0, q) (0, q') →
      JoinedIn (valuation_condition_algebraic_iff S b v Set.univ) (0, q) (0, q') := by
    intro u hu v hVMem a
    refine (move d Φ h S b u v ρ q q' hc (hfin u) (H u hu).1 (fun s hs t ht => (H u hu).2 _ ?_ t ht) a).mono
      fun z hz => ⟨trivial, hz.2⟩
    exact convex_ball x ε hu hVMem (sub_nonneg.2 hs.2) hs.1 (by ring)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hε)] with y hy
  exact ⟨key x (mem_ball_self hε) y hy, key y hy x (mem_ball_self hε)⟩

theorem local_section_joins_base : LocalSectionJoinAssembly := by
  intro hl additional_joint_input_proof d Φ _ _ h S b w r σ hc hb hr hσ hS
  have hfin := ((additional_joint_input_proof d h b hb).1 (w - b)).1
  have hrank : 1 < Module.rank ℝ ℂ := Complex.rank_real_complex ▸ Nat.one_lt_ofNat
  have hw := hS w (mem_ball_self hr)
  obtain ⟨c, hPathAvoids⟩ := (hfin.countable.isPathConnected_compl_of_one_lt_rank hrank).joinedIn 1
    (by simpa [hPrimeCase] using hc.1 _ hw) 0 (by simpa [hPrimeCase] using hb)
  obtain ⟨c1, hContPath, h12⟩ := (hl d Φ h S hc).1 ⟨fun t => b + c t • (w - b), by fun_prop⟩ (σ w) hPathAvoids
    (by simpa using hw)
  refine ⟨c1 1, ?_⟩
  have hEventuallyEvalNe : ∀ᶠ x in 𝓝 w, ∀ t ∈ (Set.univ : Set UnitInterval), eval (b + c t • (x - b)) h ≠ 0 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
    have : Continuous fun z : (d → ℂ) × UnitInterval => eval (b + c z.2 • (z.1 - b)) h :=
      (MvPolynomial.continuous_eval h).comp (by fun_prop)
    exact this.continuousAt.eventually_ne (hPathAvoids t)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hEventuallyEvalNe.and (ball_mem_nhds w hr))
  filter_upwards [ball_mem_nhds w hε] with x hx
  have hs : ∀ s : UnitInterval, (1 - (s : ℝ)) • w + (s : ℝ) • x ∈ ball w ε := fun s =>
    convex_ball w ε (mem_ball_self hε) hx (sub_nonneg.2 s.2.2) s.2.1 (by ring)
  obtain ⟨c2, hCont9, h21, hEnd⟩ := (hl d Φ h S hc).2
    ⟨fun z => b + c z.2 • ((1 - (z.1 : ℝ)) • w + (z.1 : ℝ) • x - b), by fun_prop⟩
    ⟨fun s => σ ((1 - (s : ℝ)) • w + (s : ℝ) • x), hσ.comp_continuous (by fun_prop) fun s => (hball _ (hs s)).2⟩
    c1 (fun z => (hball _ (hs z.1)).1 z.2 trivial) (fun s => by simp) (by simpa using hContPath.symm)
    (fun s => by simpa using hS _ (hball _ (hs s)).2) (fun t => by simpa using h12 t)
  refine ⟨⟨⟨fun t => (c t, c2 t), by fun_prop⟩, ?_, ?_⟩, fun t => ⟨trivial, ?_⟩⟩
  · simpa using hCont9
  · simpa using h21
  · simpa using hEnd t

end Siegel2.uniformHeightOrSubspace
