/- Reading edition
Studies the group action on fibres of a covering family, proving action laws, local
analytic sections, connectivity of fibres, and existence of lifts along lines with
controlled monodromy bounds.
-/

import P.Siegel.D.DiscChainEncodingProofs
import P.Siegel.U.UpperRayAnalyticPeriodicity
import P.MixedShimura.E.EquivariantPeriodMapsAndCycles
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.uniformHeightOrSubspace
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf)
open MvPolynomial (eval)

section
variable (hAnalyticInput9 : AnalyticUniformization.ActionCocycleIdentities) {G G' : ℕ} {d e : Type} [Fintype d] [Fintype e] {Γ : Subgroup (SubFamily G)}
section
variable {h : MvPolynomial d ℂ} {S : Set (ParameterFiberPair G d e)} (hc : IsEquivariantSheetCover h S Γ)
include hAnalyticInput9 hc
theorem analyticAt_fullBoxFactor_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {γ : SubFamily G} (hγ : γ ∈ Γ) {σ : E → StepFiber G e} {x : E}
    {w : d → ℂ} (hσ : AnalyticAt ℂ σ x) (hx : (w, σ x) ∈ S) : AnalyticAt ℂ (fun y => actFiber γ (σ y)) x :=
  (((hAnalyticInput9 G (σ x).1).2 γ ((hc.mem _ hx).2 γ hγ)).1.comp_of_eq (f := fun y => (σ y).1) (analyticAt_fst.comp hσ) rfl).prod
    (analyticAt_snd.comp hσ)
theorem fullBoxFactor_mul (γ : SubFamily G) {δ : SubFamily G} (hδ : δ ∈ Γ) {w : d → ℂ} {q : StepFiber G e} (hq : (w, q) ∈ S) :
    actFiber (γ * δ) q = actFiber γ (actFiber δ q) := by
  rw [actFiber, actFiber, actFiber, (((hAnalyticInput9 G q.1).2 δ ((hc.mem _ hq).2 δ hδ)).2.2.2 γ).2]
omit hc [Fintype e] in
theorem fullBoxFactor_one (q : StepFiber G e) : actFiber 1 q = q := by rw [actFiber, (hAnalyticInput9 G q.1).1]
theorem fullBoxFactor_inv_cancel2 {δ : SubFamily G} (hδ : δ ∈ Γ) {w : d → ℂ} {q : StepFiber G e} (hq : (w, q) ∈ S) : actFiber δ⁻¹ (actFiber δ q) = q := by
  rw [← fullBoxFactor_mul hAnalyticInput9 hc _ hδ hq, inv_mul_cancel, fullBoxFactor_one hAnalyticInput9]
theorem exists_local_analytic_section4 {b : d → ℂ} (hb : eval b h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball b r → ∃ σ : (d → ℂ) → StepFiber G e, AnalyticOnNhd ℂ σ (ball b r) ∧
      (∀ x ∈ ball b r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hc.loc b hb
  refine ⟨r, hr, fun p hp hpb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := h2 p hp hpb
  exact ⟨fun x => actFiber γ (σ x), fun x hx => analyticAt_fullBoxFactor_comp hAnalyticInput9 hc hγ ((h1 σ hσ).1 x hx) ((h1 σ hσ).2 x hx),
    fun x hx => hc.exists_stabilize_of_monotone γ hγ _ ((h1 σ hσ).2 x hx), e1.symm⟩

theorem joinedIn_fibre_of_connected (coveringMap_holds : AnalyticUniformization.CoverIsCoveringMap) (hUniformA : GenericDirectionJoinedTransfer) (hUniformB : BallComplementPreconnectedDense) (hUniformC : LocalSectionJoinsBaseFiber) {D : MvPolynomial d ℂ} {b o : d → ℂ}
    (hS : IsPreconnected S) (hD : ∀ o, eval o D ≠ 0 → IsMaximalFiber h b o) (ho : eval o D ≠ 0) (q q' : StepFiber G e)
    (hq : (b, q) ∈ S) (hq' : (b, q') ∈ S) : JoinedIn (valuation_condition_algebraic_iff S b o Set.univ) (0, q) (0, q') := by
  have intCast_mulVec_eq : uniformHeightOrSubspace.ApproximableFamily h S := ⟨fun p hp => (hc.mem p hp).1, coveringMap_holds G d e h S Γ hc⟩
  have hb : eval b h ≠ 0 := intCast_mulVec_eq.1 (b, q) hq
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have sec : ∀ p ∈ S, ∃ r > 0, ∃ σ : (d → ℂ) → StepFiber G e, ContinuousOn σ (ball p.1 r) ∧
      (∀ x ∈ ball p.1 r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 ∧ Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) ∧
      ∀ᶠ p' in 𝓝[S] p, σ p'.1 = p'.2 := by
    intro p hp
    obtain ⟨r, hr, H⟩ := exists_local_analytic_section4 hAnalyticInput9 hc (intCast_mulVec_eq.1 p hp)
    obtain ⟨σ, h1, h2, h3⟩ := H p hp (mem_ball_self hr)
    have ht : Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [ball_mem_nhds _ hr] using h2⟩
      have := (continuousAt_id.prodMk (h1 _ (mem_ball_self hr)).continuousAt).tendsto
      simpa [h3] using this
    refine ⟨r, hr, σ, h1.continuousOn, h2, h3, ht, ?_⟩
    obtain ⟨W, hW, hinj⟩ := hc.inj p hp
    have hW' : S ∩ W ∈ 𝓝[S] p := inter_mem_nhdsWithin S hW
    have h5 : Tendsto Prod.fst (𝓝[S] p) (𝓝 p.1) := continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hW', (ht.comp h5) hW'] with p' a1 a2
    exact congrArg Prod.snd (hinj a2 a1 rfl)
  let compatible : ParameterFiberPair G d e → StepFiber G e → Prop := fun p constC4 =>
    ∀ᶠ p' in 𝓝[S] p, JoinedIn (valuation_condition_algebraic_iff S b (p'.1 - b) Set.univ) (1, p'.2) (0, constC4)
  have A1 : ∀ p ∈ S, ∃ constC4, compatible p constC4 := by
    intro p hp
    obtain ⟨r, hr, σ, h1, h2, -, -, h5⟩ := sec p hp
    obtain ⟨constC4, hPointRelation⟩ := hUniformC d _ h S b p.1 r σ intCast_mulVec_eq hb hr h1 h2
    refine ⟨constC4, ?_⟩
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually hPointRelation] with p' a1 a2
    rwa [a1] at a2
  have hRelatedPointsJoined : ∀ p ∈ S, ∀ constC4 constD, compatible p constC4 → compatible p constD → JoinedIn (valuation_condition_algebraic_iff S b o Set.univ) (0, constC4) (0, constD) := by
    intro p hp constC4 constD a1 a2
    obtain ⟨r, hr, σ, -, -, -, h4, -⟩ := sec p hp
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 ((hUniformB d D b b 1 hD0).2 p.1) _ (h4.eventually (a1.and a2))
    exact hUniformA d _ h D S b constC4 constD intCast_mulVec_eq hb hD _ _ hx' ho (hx.1.symm.trans hx.2)
  have hRelatedAtBase : ∀ q, (b, q) ∈ S → compatible (b, q) q := by
    intro q hq
    obtain ⟨r, hr, σ, h1, h2, h3, -, h5⟩ := sec _ hq
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hr)]
      with p' a1 a2
    have hs : ∀ t : UnitInterval, b + ((t : ℝ) : ℂ) • (p'.1 - b) ∈ ball b r := fun t =>
      (convex_ball b r).add_smul_sub_mem (mem_ball_self hr) a2 t.2
    refine JoinedIn.symm ⟨⟨⟨fun t => (((t : ℝ) : ℂ), σ (b + ((t : ℝ) : ℂ) • (p'.1 - b))), ?_⟩, ?_, ?_⟩,
      fun t => ⟨trivial, h2 _ (hs t)⟩⟩
    · exact Continuous.prodMk (by fun_prop) (h1.comp_continuous (by fun_prop) hs)
    · simpa using h3
    · simpa using a1
  refine hS.induction₂ (fun p p' => ∀ constC4 constD, compatible p constC4 → compatible p' constD → JoinedIn (valuation_condition_algebraic_iff S b o Set.univ) (0, constC4) (0, constD))
    (fun x hx => ?_) (fun x y z _ hy _ h1 h2 constC4 constD a1 a2 => ?_) (fun x y _ _ h1 constC4 constD a1 a2 => (h1 _ _ a2 a1).symm)
    hq hq' q q' (hRelatedAtBase q hq) (hRelatedAtBase q' hq')
  · obtain ⟨q0, h0⟩ := A1 x hx
    filter_upwards [eventually_eventually_nhdsWithin.2 h0, self_mem_nhdsWithin] with y a0 hy constC4 constD a1 a2
    exact (hRelatedPointsJoined x hx _ _ a1 h0).trans (hRelatedPointsJoined y hy _ _ a0 a2)
  · obtain ⟨q0, h0⟩ := A1 y hy
    exact (h1 _ _ a1 h0).trans (h2 _ _ h0 a2)

theorem exists_ball_uniform_image_equivalence (haAux6 : AnalyticDiscDistortion) {f : Point3 G → Point3 G'} {π : Γ →* SubFamily G'} {R : ℝ} (hf : EquivariantPeriodMap S Γ f π R) {b : d → ℂ}
    (hb : eval b h ≠ 0) (hR : ‖b‖ + 1 ≤ R) : ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
      ∃ q', (b, q') ∈ S ∧ ∀ γ ∈ Γ, ∀ (G'' : ℕ) (F : Point3 G' → Point3 G''), AnalyticOnNhd ℂ F (heightSubmodule G') →
        Set.MapsTo F (heightSubmodule G') (heightSubmodule G'') → Eqv 3 (sym (F (f (actFiber γ q').1))) (sym (F (f (actFiber γ q).1))) := by
  obtain ⟨r, hr, H⟩ := exists_local_analytic_section4 hAnalyticInput9 hc hb
  have m1 := min_le_left r 1
  have hMinLe := min_le_right r 1
  refine ⟨min r 1 / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨σ, han, hSigma, e0⟩ := H _ hq (ball_subset_ball (by linarith) hw)
  have hSmallBall : ∀ t ∈ ball (0 : ℂ) 2, ‖t • (w - b)‖ < min r 1 := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < min r 1 / 2 := by rwa [mem_ball, dist_eq_norm] at hw
    rw [norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := fun t ht => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact (hSmallBall t ht).trans_le m1
  have h1 : AnalyticOnNhd ℂ (fun t : ℂ => σ (b + t • (w - b))) (ball 0 2) :=
    han.comp (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl
  refine ⟨σ b, hSigma b (mem_ball_self hr), fun γ hγ G'' F hF hF' => ?_⟩
  have h2 : AnalyticOnNhd ℂ (fun t : ℂ => actFiber γ (σ (b + t • (w - b)))) (ball 0 2) := fun t ht =>
    analyticAt_fullBoxFactor_comp hAnalyticInput9 hc hγ (h1 t ht) (hSigma _ (hl t ht))
  have h3 : ∀ t ∈ ball (0 : ℂ) 2, f (actFiber γ (σ (b + t • (w - b)))).1 ∈ heightSubmodule G' := fun t ht =>
    hf.mem (b + t • (w - b), actFiber γ (σ (b + t • (w - b)))) (hc.exists_stabilize_of_monotone γ hγ _ (hSigma _ (hl t ht)))
      ((norm_add_le _ _).trans (by linarith [hSmallBall t ht]))
  have hContour : SubmoduleReindexing.IsAnalyticDisc ⟨0, 2, fun t => F (f (actFiber γ (σ (b + t • (w - b)))).1)⟩ :=
    ⟨two_pos, hF.comp (hf.hAnalytic2.comp (analyticOnNhd_fst h2) (Set.mapsTo_univ _ _)) h3, fun t ht => hF' (h3 t ht)⟩
  have := haAux6 G'' _ hContour 1 (by simp)
  simp only [sub_zero, norm_one, zero_smul, add_zero, one_smul, add_sub_cancel] at this
  have e1 : σ w = q := e0
  rw [← e1]
  norm_num at this
  exact this

theorem exists_lift_along_line (uniq : LiftUniqueness) (lift : AnalyticLiftStatement) (b o : d → ℂ) (hP : (hPrimeCase h b o).Finite) (hn : (hPrimeCase h b o).Nonempty) :
    ∃ σ : ℂ × StepFiber G e → ℂ → StepFiber G e, let P := hPrimeCase h b o
    let r : ℂ × StepFiber G e → ℂ × StepFiber G e → Prop := fun p q => IsNearPair P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) ∧
        ∀ γ ∈ Γ, r (p.1, actFiber γ p.2) (q.1, actFiber γ q.2)) ∧ AnalyticOnNhd ℂ (σ p) (ball p.1 (infDist p.1 P)) ∧
      ∀ γ ∈ Γ, Set.EqOn (σ (p.1, actFiber γ p.2)) (fun t => actFiber γ (σ p t)) (ball p.1 (infDist p.1 P))) ∧
    ∀ A p q, JoinedIn (valuation_condition_algebraic_iff S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ valuation_condition_algebraic_iff S b o A ∧ y ∈ valuation_condition_algebraic_iff S b o A) p q := by
  have hnot : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, p.1 ∉ hPrimeCase h b o := fun p hp h0 => (hc.mem _ hp.2).1 h0
  have hR : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, 0 < infDist p.1 (hPrimeCase h b o) := fun p hp => infDist_pos_of_not_mem hP hn (hnot p hp)
  have hf : Continuous fun t : ℂ => b + t • o := by fun_prop
  have ex : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, ∃ β : ℂ → StepFiber G e, AnalyticOnNhd ℂ β (ball p.1 (infDist p.1 (hPrimeCase h b o))) ∧
      β p.1 = p.2 ∧ ∀ u ∈ ball p.1 (infDist p.1 (hPrimeCase h b o)), (b + u • o, β u) ∈ S := fun p hp =>
    lift G d e h S Γ hc p.1 _ (fun t => b + t • o) (hR p hp)
      (fun t _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (fun u hu h0 => ball_infDist_subset_compl hu h0) p.2 hp.2
  choose! σ h1 h2 h3 using ex
  refine ⟨σ, ?_⟩
  intro P r
  have hClosed : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, ∀ q, r p q → q ∈ valuation_condition_algebraic_iff S b o Set.univ := fun p hp q hr =>
    ⟨trivial, hr.2 ▸ h3 p hp _ (hr.1.mem_ball_infDist hP hn)⟩
  have agree : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, ∀ q, r p q →
      Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) := fun p hp q hr =>
    have hq := hClosed p hp q hr
    uniq G d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      hf.continuousOn ((h1 p hp).continuousOn.mono Set.inter_subset_left)
      ((h1 q hq).continuousOn.mono Set.inter_subset_right) (fun u hu => ⟨h3 p hp u hu.1, h3 q hq u hu.2⟩) q.1
      ⟨hr.1.mem_ball_infDist hP hn, mem_ball_self (hR q hq)⟩ (hr.2.trans (h2 q hq).symm)
  have hSymm : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, ∀ q, r p q → r q p := fun p hp q hr =>
    ⟨hr.1.symm _ _, (agree p hp q hr ⟨mem_ball_self (hR p hp), (hr.1.symm _ _).mem_ball_infDist hP hn⟩).symm.trans (h2 p hp)⟩
  have st : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, ∀ γ ∈ Γ, (p.1, actFiber γ p.2) ∈ valuation_condition_algebraic_iff S b o Set.univ := fun p hp γ hγ =>
    ⟨trivial, hc.exists_stabilize_of_monotone γ hγ _ hp.2⟩
  have inv : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, ∀ γ ∈ Γ,
      Set.EqOn (σ (p.1, actFiber γ p.2)) (fun t => actFiber γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ hγ =>
    uniq G d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ (convex_ball _ _).isPreconnected hf.continuousOn
      (h1 _ (st p hp γ hγ)).continuousOn
      (fun t ht => (analyticAt_fullBoxFactor_comp hAnalyticInput9 hc hγ (h1 p hp t ht) (h3 p hp t ht)).continuousAt.continuousWithinAt)
      (fun u hu => ⟨h3 _ (st p hp γ hγ) u hu, hc.exists_stabilize_of_monotone γ hγ _ (h3 p hp u hu)⟩) p.1 (mem_ball_self (hR p hp))
      ((h2 _ (st p hp γ hγ)).trans (congrArg (actFiber γ) (h2 p hp).symm))
  refine ⟨fun p hp => ⟨⟨near_of_dist_le_eleventh hP hn (hnot p hp) ?_, h2 p hp⟩, h3 p hp, fun q hr => ⟨hSymm p hp q hr, agree p hp q hr,
    fun γ hγ => ⟨hr.1, (inv p hp γ hγ (hr.1.mem_ball_infDist hP hn)).trans (congrArg (actFiber γ) hr.2)⟩⟩, h1 p hp, inv p hp⟩, ?_⟩
  · rw [sub_self, norm_zero]; exact div_nonneg infDist_nonneg (by norm_num)
  rintro A p q ⟨c, hcSpec⟩
  have hu : ∀ t, c t ∈ valuation_condition_algebraic_iff S b o Set.univ := fun t => ⟨trivial, (hcSpec t).2⟩
  have := PreconnectedSpace.induction₂' (fun s t : UnitInterval =>
    Relation.ReflTransGen (fun x y => r x y ∧ x ∈ valuation_condition_algebraic_iff S b o A ∧ y ∈ valuation_condition_algebraic_iff S b o A) (c s) (c t)) (fun s => ?_)
    ⟨fun _ _ _ a1 a2 => a1.trans a2⟩ 0 1
  · rwa [c.source, c.target] at this
  have c1 : Continuous fun t => (c t).1 := by fun_prop
  have a1 : ∀ᶠ t in 𝓝 s, ‖(c s).1 - (c t).1‖ < infDist (c s).1 P / 11 :=
    (continuous_const.sub c1).norm.continuousAt.eventually_lt continuousAt_const
      (by rw [Pi.sub_apply, sub_self, norm_zero]; exact div_pos (hR _ (hu s)) (by norm_num))
  obtain ⟨W, hW, hinj⟩ := hc.inj _ (hu s).2
  have c2 : Continuous fun t => (b + (c t).1 • o, (c t).2) := by fun_prop
  have hPathCont : ContinuousAt (fun t => (b + (c t).1 • o, σ (c s) (c t).1)) s :=
    (hf.comp c1).continuousAt.prodMk
      (ContinuousAt.comp (f := fun t => (c t).1) (h1 _ (hu s) _ (mem_ball_self (hR _ (hu s)))).continuousAt
        c1.continuousAt)
  have a2 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, (c t).2) ∈ W := c2.continuousAt.eventually_mem hW
  have a3 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, σ (c s) (c t).1) ∈ W :=
    hPathCont.eventually_mem (by rw [h2 _ (hu s)]; exact hW)
  filter_upwards [a1, a2, a3] with t b1 b2 first_index_card_le_two_pow_T
  have hBoundAtS := near_of_dist_le_eleventh hP hn (hnot _ (hu s)) b1.le
  have hr : r (c s) (c t) :=
    ⟨hBoundAtS, congrArg Prod.snd (hinj ⟨h3 _ (hu s) _ (hBoundAtS.mem_ball_infDist hP hn), first_index_card_le_two_pow_T⟩ ⟨(hu t).2, b2⟩ rfl)⟩
  exact ⟨.single ⟨hr, hcSpec s, hcSpec t⟩, .single ⟨hSymm _ (hu s) _ hr, hcSpec t, hcSpec s⟩⟩

@[reducible] def fiberMulAction2 (b o : d → ℂ) : MulAction Γ (valuation_condition_algebraic_iff S b o Set.univ) where
  smul γ x := ⟨(x.1.1, actFiber γ.1 x.1.2), trivial, hc.exists_stabilize_of_monotone γ.1 γ.2 _ x.2.2⟩
  one_smul x := Subtype.ext (show (x.1.1, actFiber 1 x.1.2) = x.1 by rw [fullBoxFactor_one hAnalyticInput9])
  mul_smul γ δ x := Subtype.ext (show (x.1.1, actFiber (γ.1 * δ.1) x.1.2) = (x.1.1, actFiber γ.1 (actFiber δ.1 x.1.2)) by
    rw [fullBoxFactor_mul hAnalyticInput9 hc _ δ.2 x.2.2])
end

include hAnalyticInput9 in
theorem exists_equivariant_period_le (analyticContinuation_holds : AnalyticUniformization.AnalyticLiftingUpperHalfPlane) (uniq : LiftUniqueness) {h : MvPolynomial (Option d) ℂ} {S : Set (ParameterFiberPair G (Option d) e)}
    (hc : IsEquivariantSheetCover h S Γ) {X r : ℝ} {y : d → ℂ} (hO : IsFiniteUpToGroup X S Γ) (hNonzero : ∀ u ∈ upperHalf, eval (upperRay r y u) h ≠ 0) :
    (∀ u ∈ upperHalf, ∀ q, (upperRay r y u, q) ∈ S → ∃ β, IsUpperRayLift S r y β ∧ β u = q) ∧
    ∀ β, IsUpperRayLift S r y β → (∀ β', IsUpperRayLift S r y β' → ∀ γ ∈ Γ, β' I = actFiber γ (β I) → ∀ u ∈ upperHalf, β' u = actFiber γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ upperHalf, β (u + m) = actFiber T (β u) := by
  classical
  have hact : ∀ β, IsUpperRayLift S r y β → ∀ γ ∈ Γ, IsUpperRayLift S r y fun u => actFiber γ (β u) := fun β hβ γ hγ =>
    ⟨fun u hu => analyticAt_fullBoxFactor_comp hAnalyticInput9 hc hγ (hβ.1 u hu) (hβ.2 u hu), fun u hu => hc.exists_stabilize_of_monotone γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', IsUpperRayLift S r y β → IsUpperRayLift S r y β' → ∀ u ∈ upperHalf, β u = β' u → Set.EqOn β β' upperHalf :=
    fun β β' h1 h2 => uniq G _ e h S Γ hc ℂ upperHalf (upperRay r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
      (upperRay_analytic r y upperHalf).continuousOn h1.1.continuousOn h2.1.continuousOn fun u hu => ⟨h1.2 u hu, h2.2 u hu⟩
  refine ⟨fun u hu q hq => ?_, fun β hβ => ⟨fun β' hβ' γ hγ e0 => heq _ _ hβ' (hact β hβ γ hγ) I I_mem_region e0, ?_⟩⟩
  · obtain ⟨β, h1, h2, h3⟩ := analyticContinuation_holds G _ e h S Γ hc _ (upperRay_analytic r y upperHalf) hNonzero u hu q hq
    exact ⟨β, ⟨h1, h3⟩, h2⟩
  obtain ⟨T, hT, -, hT2⟩ := hO (upperRay r y I)
  have h1 : ∀ j : ℕ, ∃ γ ∈ Γ, actFiber γ (β (I + j)) ∈ T := fun j =>
    hT2 _ (by rw [← upperRay_add_nat r y I j]; exact hβ.2 _ (add_nat_mem_region _ I_mem_region j))
  choose γ hγ hm using h1
  have key : ∀ j m : ℕ, actFiber (γ j) (β (I + j)) = actFiber (γ (j + m)) (β (I + (j + m : ℕ))) →
      ∀ u ∈ upperHalf, β (u + m) = actFiber ((γ (j + m))⁻¹ * γ j) (β u) := by
    intro j m e0
    refine heq (fun u => β (u + m)) _ ⟨hβ.1.comp (analyticOnNhd_id.add analyticOnNhd_const) fun u hu => add_nat_mem_region u hu m,
      fun u hu => by rw [← upperRay_add_nat r y u m]; exact hβ.2 _ (add_nat_mem_region u hu m)⟩
      (hact β hβ _ (Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _))) (I + j) (add_nat_mem_region _ I_mem_region j) ?_
    rw [fullBoxFactor_mul hAnalyticInput9 hc _ (hγ _) (hβ.2 _ (add_nat_mem_region _ I_mem_region j)), e0, fullBoxFactor_inv_cancel2 hAnalyticInput9 hc (hγ _) (hβ.2 _ (add_nat_mem_region _ I_mem_region _)),
      Nat.cast_add, add_assoc]
  have fin : ∀ j k : ℕ, j < k → k < T.card + 1 → actFiber (γ j) (β (I + j)) = actFiber (γ k) (β (I + k)) →
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ upperHalf, β (u + m) = actFiber T (β u) := by
    intro j k hjk hk e0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    exact ⟨m, _, Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _), by omega,
      le_trans (Nat.cast_le.2 (by omega)) hT, key j m e0⟩
  obtain ⟨j, hj, k, hk, hjk, e0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (by simp) (f := fun j : ℕ => actFiber (γ j) (β (I + j))) fun j _ => hm j
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · exact fin j k h1 (Finset.mem_range.1 hk) e0
  · exact fin k j h1 (Finset.mem_range.1 hj) e0.symm

end

theorem exists_line_monodromy_bound (hAnalyticInput9 : AnalyticUniformization.ActionCocycleIdentities) (coveringMap_holds : AnalyticUniformization.CoverIsCoveringMap) (uniq : LiftUniqueness) (exists_int_lift_of_reduction : AnalyticLiftStatement) (move : boundedWeightRealization) (two : ProductCompatibility4) (scaleChain : BlockStatementFamily) (ch : BoundedFrobeniusPrime) :
    ∃ C : ℕ, ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
    (S : Set (ParameterFiberPair G d e)) (Γ : Subgroup (SubFamily G)) (b o : d → ℂ) (ρ Y R : ℝ) (f : Point3 G → Point3 G') (π : Γ →* SubFamily G'),
    IsEquivariantSheetCover h S Γ → EquivariantPeriodMap S Γ f π R → ‖b‖ + Real.exp (C * Y ^ 3) * ‖o‖ ≤ R → (hPrimeCase h b o).Finite → (hPrimeCase h b o).Nonempty →
    IsWellSeparated (hPrimeCase h b o) ρ → 1 ≤ Y → ((hPrimeCase h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → IsFiniteUpToGroup Y S Γ → (∃ q, (b, q) ∈ S) →
    (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (valuation_condition_algebraic_iff S b o Set.univ) (0, q) (0, q')) →
    ∃ (σ : ℂ → StepFiber G e) (a : SubmoduleReindexing G') (k : ℕ), a.IsAnalyticDisc ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
      (∀ t, a.β t = f (σ t).1) ∧ (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ R) ∧
      Submonoid.closure {γ : Γ | RelChain IntegralAdjoints k a (a.map (act5 (π γ)))} = ⊤ ∧
      ∀ q, (b, q) ∈ S → ∃ γ : Γ, ∃ a', RelChain IntegralAdjoints k a a' ∧ a'.β a'.c = act5 (π γ) (f q.1) := by
  classical
  obtain ⟨C, two⟩ := two
  refine ⟨6 * C + 11, fun G G' d e _ _ h S Γ b o ρ Y R f π hc hf hR hP hn hsep hY hYBound hρ hRhoAux ⟨q₀, hq₀⟩ hj => ?_⟩
  have intCast_mulVec_eq : uniformHeightOrSubspace.ApproximableFamily h S := ⟨fun p hp => (hc.mem p hp).1, coveringMap_holds G d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := exists_lift_along_line hAnalyticInput9 hc uniq exists_int_lift_of_reduction b o hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ valuation_condition_algebraic_iff S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [valuation_condition_algebraic_iff]
  let act := fiberMulAction2 hAnalyticInput9 hc b o
  let el : valuation_condition_algebraic_iff S b o Set.univ → SubmoduleReindexing G' := fun p => ⟨p.1.1, infDist p.1.1 (hPrimeCase h b o), fun t => f (σ p.1 t).1⟩
  let r : valuation_condition_algebraic_iff S b o Set.univ → valuation_condition_algebraic_iff S b o Set.univ → Prop := fun p q =>
    IsNearPair (hPrimeCase h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : valuation_condition_algebraic_iff S b o Set.univ) s, RelChain (IsNearPair (hPrimeCase h b o)) k x.1.1 s →
      ∃ y : valuation_condition_algebraic_iff S b o Set.univ, y.1.1 = s ∧ RelChain r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, chain_zero_iff.1 hs, chain_zero_iff.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := chain_succ_iff.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.mem_ball_infDist hP hn)⟩, rfl, chain_succ_iff.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, hT0Card, -, hT0Cover⟩ := hRhoAux b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (valuation_condition_algebraic_iff S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : valuation_condition_algebraic_iff S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) hT0Card, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : valuation_condition_algebraic_iff S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := scaleChain Γ (valuation_condition_algebraic_iff S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ squareThickening (hPrimeCase h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY hYBound hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' intCast_mulVec_eq hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := hT0Cover q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 + Y ≤ (6 * C + 11) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    have hMulLeftLe : Y ≤ Y ^ 3 := le_self_pow₀ hY three_ne_zero
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨hKeyLeft, G2⟩ := key
  push_cast at hR ⊢
  let N : ℂ → ℝ := fun t => ‖t‖ + infDist t (hPrimeCase h b o)
  have hM : 2 ^ K * Real.exp Y ≤ Real.exp ((6 * C + 11) * Y ^ 3) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show (K : ℝ) + Y ≤ _ by linarith))
    rw [Real.exp_add, ← Real.exp_one_pow]
    gcongr
    linarith [Real.add_one_le_exp 1]
  have hNZeroLeExpY : N 0 ≤ Real.exp Y := by
    obtain ⟨p, hp⟩ := hn
    have a1 := infDist_le_dist_of_mem (x := 0) hp
    rw [dist_comm, dist_zero_right] at a1
    have a2 : 1 / ρ ≤ Real.exp Y := by
      rw [div_le_iff₀ hsep.1]
      have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    simp only [N, norm_zero]
    linarith [(hsep.2.2.1 p hp).2]
  have nb : ∀ s, N s ≤ 2 ^ K * Real.exp Y → ∀ t ∈ ball s (infDist s (hPrimeCase h b o)), ‖b + t • o‖ ≤ R := by
    intro s hs t ht
    rw [mem_ball, dist_eq_norm] at ht
    refine (norm_add_le _ _).trans (le_trans ?_ hR)
    rw [norm_smul]
    gcongr
    have := norm_sub_norm_le t s
    simp only [N] at hs
    linarith
  have ok : ∀ x : valuation_condition_algebraic_iff S b o Set.univ, N x.1.1 ≤ 2 ^ K * Real.exp Y → (el x).IsAnalyticDisc := fun x hx =>
    ⟨infDist_pos_of_not_mem hP hn (H1 _ x.2).1.1.1, hf.hAnalytic2.comp (analyticOnNhd_fst (H1 _ x.2).2.2.2.1) (Set.mapsTo_univ _ _),
      fun t ht => hf.mem _ ((H1 _ x.2).2.1 t ht) (nb _ hx t ht)⟩
  have up : ∀ k ≤ K, (2 : ℝ) ^ k * Real.exp Y ≤ 2 ^ K * Real.exp Y := fun k hk => by gcongr; exact one_le_two
  have chain : ∀ k ≤ K, ∀ y, RelChain r k f₀ y → N y.1.1 ≤ 2 ^ k * Real.exp Y ∧ RelChain IntegralAdjoints k (el f₀) (el y) := by
    intro k
    induction k with
    | zero => intro _ y hy; rw [← chain_zero_iff.1 hy]; exact ⟨by simpa using hNZeroLeExpY, chain_zero_iff.2 rfl⟩
    | succ k ih =>
      intro hk y hy
      obtain ⟨x, a1, a2⟩ := chain_succ_iff.1 hy
      obtain ⟨a3, hMulLeftLe⟩ := ih (by omega) x a1
      have hDistLe := (lipschitz_infDist_pt (hPrimeCase h b o)).dist_le_mul x.1.1 y.1.1
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at hDistLe
      have hNYLePowMulExp : N y.1.1 ≤ 2 ^ (k + 1) * Real.exp Y := by
        have b1 := a2.1.2.2
        have b2 := min_le_left (infDist x.1.1 (hPrimeCase h b o)) (infDist y.1.1 (hPrimeCase h b o))
        have first_index_card_le_two_pow_T := norm_sub_norm_le y.1.1 x.1.1
        rw [norm_sub_rev] at first_index_card_le_two_pow_T
        have hInfDistNonneg : 0 ≤ infDist x.1.1 (hPrimeCase h b o) := infDist_nonneg
        simp only [N] at a3 ⊢
        rw [pow_succ]
        linarith [(abs_le.1 hDistLe).1, norm_nonneg x.1.1]
      exact ⟨hNYLePowMulExp, chain_succ_iff.2 ⟨_, hMulLeftLe, ok x (a3.trans (up k (by omega))), ok y (hNYLePowMulExp.trans (up _ hk)), a2.1.2.2, hDistLe,
        fun t ht => congrArg (fun q : StepFiber G e => f q.1) (((H1 _ x.2).2.2.1 _ a2).2.1 ht)⟩⟩
  have last : ∀ (γ : Γ) x, RelChain r K f₀ (γ • x) → RelChain IntegralAdjoints (K + 1) (el f₀) ((el x).map (act5 (π γ))) := by
    intro γ x a
    obtain ⟨a1, a2⟩ := chain K le_rfl _ a
    refine chain_succ_iff.2 ⟨_, a2, (ch G' 0 _ (ok _ a1)).2.1 _ rfl rfl fun t ht => ?_⟩
    have a3 := hf.stab γ _ ((H1 _ x.2).2.1 t ht)
    have hMulLeftLe : σ (x.1.1, actFiber γ.1 x.1.2) t = actFiber γ.1 (σ x.1 t) := (H1 _ x.2).2.2.2.2 γ.1 γ.2 ht
    show f (σ (x.1.1, actFiber γ.1 x.1.2) t).1 = act5 (π γ) (f (σ x.1 t).1)
    rw [hMulLeftLe]
    exact a3
  have hNFZeroLePowMulExp : N f₀.1.1 ≤ 2 ^ K * Real.exp Y := hNZeroLeExpY.trans (by simpa using up 0 (Nat.zero_le _))
  refine ⟨σ f₀.1, el f₀, K + 1, ok _ hNFZeroLePowMulExp, rfl, ?_, ?_, fun _ => rfl,
    fun t ht => ⟨(H1 _ f₀.2).2.1 t ht, nb _ hNFZeroLePowMulExp t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; linarith
  · exact eq_top_iff.2 (hKeyLeft.symm.le.trans (Submonoid.closure_mono fun γ hγ => last γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ, _, last γ _ a, congrArg (fun x : StepFiber G e => act5 (π γ) (f x.1)) (H1 _ ((fib _).2 hq)).1.2⟩

end MixedShimura2.Special2
