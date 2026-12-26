/- Reading edition
Studies analytic sections of group-equivariant sheet covers, proving action identities,
local section existence and uniqueness, and convexity of the upper half-plane, then
derives covering, lifting, identity principle and surjectivity consequences.
-/

import P.PureShimura.A.AnalyticActionAlgebraicCoverFramework
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.FunctionalTranscendence.H
open Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric

variable {g : ActionDatum} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (ParameterFiberPair g d e)}
  {Γ : Subgroup (SubFamily g)}

omit [Fintype d] in
theorem analyticAt_boxFactor (j : ActionCocycleIdentities) (γ : SubFamily g) {q : StepFiber g e} (hq : InDomain γ q.1) :
    AnalyticAt ℂ (actFiber (e := e) γ) q :=
  (AnalyticAt.comp (f := fun q : StepFiber g e => q.1) ((j g q.1).2 γ hq).1 analyticAt_fst).prod analyticAt_snd

omit [Fintype d] [Fintype e] in
theorem boxFactor_mul (j : ActionCocycleIdentities) (γ' γ : SubFamily g) {q : StepFiber g e} (hq : InDomain γ q.1) :
    actFiber (γ' * γ) q = actFiber γ' (actFiber γ q) := Prod.ext (((j g q.1).2 γ hq).2.2.2 γ').2 rfl

omit [Fintype d] [Fintype e] in
theorem boxFactor_one (j : ActionCocycleIdentities) (q : StepFiber g e) : actFiber 1 q = q := Prod.ext (j g q.1).1 rfl

def IsAnalyticSection (S : Set (ParameterFiberPair g d e)) (D : Set (d → ℂ)) (σ : (d → ℂ) → StepFiber g e) : Prop :=
  AnalyticOnNhd ℂ σ D ∧ ∀ w ∈ D, (w, σ w) ∈ S

theorem IsAnalyticSection.act2 (j : ActionCocycleIdentities) (hc : IsEquivariantSheetCover h S Γ) {D : Set (d → ℂ)} {σ : (d → ℂ) → StepFiber g e} (hσ : IsAnalyticSection S D σ)
    {γ : SubFamily g} (hγ : γ ∈ Γ) : IsAnalyticSection S D fun w => actFiber γ (σ w) :=
  ⟨fun w hw => AnalyticAt.comp (f := σ) (analyticAt_boxFactor j γ ((hc.mem _ (hσ.2 w hw)).2 γ hγ)) (hσ.1 w hw),
    fun w hw => hc.exists_stabilize_of_monotone γ hγ _ (hσ.2 w hw)⟩

theorem exists_local_analytic_section (j : ActionCocycleIdentities) (hc : IsEquivariantSheetCover h S Γ) {w0 : d → ℂ} (h0 : MvPolynomial.eval w0 h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball w0 r → ∃ σ, IsAnalyticSection S (ball w0 r) σ ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, hB, hp⟩ := hc.loc w0 h0
  refine ⟨r, hr, fun p hS hb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, h1⟩ := hp p hS hb
  exact ⟨_, IsAnalyticSection.act2 j hc (hB σ hσ) hγ, h1.symm⟩

theorem evalGraphClosure (hc : IsEquivariantSheetCover h S Γ) {w : d → ℂ} {σ : (d → ℂ) → StepFiber g e} (hσ : ContinuousAt σ w)
    (hS : ∀ᶠ y in 𝓝 w, (y, σ y) ∈ S) : ∀ᶠ p in 𝓝 (w, σ w), p ∈ S → σ p.1 = p.2 := by
  obtain ⟨W, hW, hi⟩ := hc.inj _ hS.self_of_nhds
  have h1 : ∀ᶠ y in 𝓝 w, (y, σ y) ∈ S ∩ W :=
    hS.and ((continuousAt_id.prodMk hσ).eventually (p := fun p => p ∈ W) hW)
  have h2 : Tendsto (fun p : ParameterFiberPair g d e => p.1) (𝓝 (w, σ w)) (𝓝 w) := continuousAt_fst
  filter_upwards [hW, h2.eventually h1] with p hp hp' hpS
  exact congrArg Prod.snd (hi hp' ⟨hpS, hp⟩ rfl)

theorem IsAnalyticSection.evalGraphClosure (hc : IsEquivariantSheetCover h S Γ) {D : Set (d → ℂ)} (hD : IsOpen D) {σ : (d → ℂ) → StepFiber g e} (hσ : IsAnalyticSection S D σ)
    {p : ParameterFiberPair g d e} (hw : p.1 ∈ D) (hp : σ p.1 = p.2) : ∀ᶠ q in 𝓝 p, q ∈ S → q.1 ∈ D ∧ σ q.1 = q.2 := by
  have h1 := H.evalGraphClosure hc (hσ.1 _ hw).continuousAt (Filter.mem_of_superset (hD.mem_nhds hw) hσ.2)
  rw [hp] at h1
  filter_upwards [h1, (hD.preimage continuous_fst).mem_nhds hw] with q h2 h3 h4
  exact ⟨h3, h2 h4⟩

theorem IsAnalyticSection.eqOn_ball_of_eq_at_point (hc : IsEquivariantSheetCover h S Γ) {w0 : d → ℂ} {r : ℝ} {σ σ' : (d → ℂ) → StepFiber g e} (hσ : IsAnalyticSection S (ball w0 r) σ)
    (hσ' : IsAnalyticSection S (ball w0 r) σ') {w : d → ℂ} (hw : w ∈ ball w0 r) (he : σ w = σ' w) :
    Set.EqOn σ σ' (ball w0 r) := by
  refine hσ.1.eqOn_of_preconnected_of_eventuallyEq hσ'.1 (convex_ball w0 r).isPreconnected hw ?_
  have h1 := (continuousAt_id.prodMk (hσ'.1 w hw).continuousAt).eventually
    (hσ.evalGraphClosure hc isOpen_ball (p := (w, σ' w)) hw he)
  filter_upwards [h1, isOpen_ball.mem_nhds hw] with y h2 h3
  exact (h2 (hσ'.2 y h3)).2

theorem uniformization_holds2 : CoveringMapFromAction := by
  intro j g d e _ _ h S Γ hc w0 h0
  obtain ⟨r, hr, hp⟩ := exists_local_analytic_section j hc h0
  have hm := mem_ball_self (x := w0) hr
  by_cases hNonzero : ∃ q, (w0, q) ∈ S
  swap
  · refine (IsEvenlyCovered.of_preimage_eq_empty Empty (ball_mem_nhds w0 hr) ?_).to_isEvenlyCovered_preimage
    refine Set.eq_empty_of_forall_notMem fun p hb => hNonzero ?_
    obtain ⟨σ, hσ, -⟩ := hp p.1 p.2 hb
    exact ⟨_, hσ.2 _ hm⟩
  obtain ⟨q0, hqSpec⟩ := hNonzero
  obtain ⟨ι, v, hvMem, hi, hs⟩ : ∃ (ι : Type) (v : ι → StepFiber g e), (∀ i, (w0, v i) ∈ S) ∧ Function.Injective v ∧
      ∀ q, (w0, q) ∈ S → ∃ i, v i = q :=
    ⟨{q // (w0, q) ∈ S}, Subtype.val, fun i => i.2, Subtype.val_injective, fun q hq => ⟨⟨q, hq⟩, rfl⟩⟩
  choose σ hσ hSigma using fun i => hp _ (hvMem i) hm
  letI : TopologicalSpace ι := ⊥
  haveI : DiscreteTopology ι := ⟨rfl⟩
  haveI : Nonempty ι := ⟨(hs q0 hqSpec).choose⟩
  haveI : Nonempty ((d → ℂ) → S) := ⟨fun _ => ⟨_, hqSpec⟩⟩
  refine (IsEvenlyCovered.of_trivialization (t := IsOpen.trivializationDiscrete (f := fun p : S => p.1.1)
    (fun i => {p : S | p.1.1 ∈ ball w0 r ∧ σ i p.1.1 = p.1.2}) (ball w0 r) isOpen_ball ?_ ?_ ?_ ?_ ?_)
    hm).to_isEvenlyCovered_preimage
  · intro i W hW
    refine ⟨fun ho => (ho.preimage (by fun_prop)).inter (isOpen_iff_mem_nhds.2 fun p hp' => ?_),
      fun ho => isOpen_iff_mem_nhds.2 fun w hw => ?_⟩
    · exact (continuous_subtype_val.continuousAt.eventually ((hσ i).evalGraphClosure hc isOpen_ball hp'.1 hp'.2)).mono
        fun q hq => hq q.2
    · obtain ⟨O, hO, hPreimageEq⟩ := isOpen_induced_iff.1 ho
      have h1 : (w, σ i w) ∈ O := by
        have : (⟨_, (hσ i).2 w (hW hw)⟩ : S) ∈ Subtype.val ⁻¹' O := hPreimageEq ▸ ⟨hw, hW hw, rfl⟩
        exact this
      filter_upwards [(continuousAt_id.prodMk ((hσ i).1 w (hW hw)).continuousAt).eventually
        (p := fun p => p ∈ O) (hO.mem_nhds h1), isOpen_ball.mem_nhds (hW hw)] with y h2 h3
      have : (⟨_, (hσ i).2 y h3⟩ : S) ∈ Subtype.val ⁻¹' O := h2
      rw [hPreimageEq] at this
      exact this.1
  · intro i p hp' q hq hpq
    refine Subtype.ext (Prod.ext hpq ?_)
    rw [← hp'.2, ← hq.2]
    exact congrArg _ hpq
  · intro i w hw
    exact ⟨⟨_, (hσ i).2 w hw⟩, ⟨hw, rfl⟩, rfl⟩
  · intro i k hik
    refine Set.disjoint_left.2 fun p h1 h2 => hik (hi ?_)
    exact (hSigma i).symm.trans (((hσ i).eqOn_ball_of_eq_at_point hc (hσ k) h1.1 (h1.2.trans h2.2.symm) hm).trans (hSigma k))
  · intro p hb
    obtain ⟨τ, hτ, h1⟩ := hp p.1 p.2 hb
    obtain ⟨i, h2⟩ := hs _ (hτ.2 _ hm)
    exact Set.mem_iUnion.2 ⟨i, hb, ((hσ i).eqOn_ball_of_eq_at_point hc hτ hm ((hSigma i).trans h2) hb).trans h1⟩

theorem convex_upperHalf : Convex ℝ upperHalf := convex_halfSpace_im_gt 0
theorem isOpen_upperHalf2 : IsOpen upperHalf := isOpen_lt continuous_const continuous_im

theorem lift_extends : LiftingFromCoveringMap := by
  intro j hConn g d e _ _ h S Γ hc f hf hNonzero u0 hu0 q hq
  classical
  haveI := convex_upperHalf.contractibleSpace ⟨u0, hu0⟩
  haveI := convex_upperHalf.locallyPathConnectedSpace
  obtain ⟨F, ⟨h0, hF⟩, -⟩ := (hConn g d e h S Γ hc).existsUnique_continuousMap_lifts
    (⟨upperHalf.restrict f, hf.continuousOn.restrict⟩ : C(upperHalf, d → ℂ)) (a₀ := ⟨u0, hu0⟩) (e₀ := ⟨_, hq⟩) rfl
    fun a => hNonzero a.1 a.2
  let β : ℂ → StepFiber g e := fun u => if hu : u ∈ upperHalf then (F ⟨u, hu⟩).1.2 else q
  have hβ : ∀ u : upperHalf, (f u, β u) = (F u).1 := fun u => Prod.ext (congrFun hF u).symm (dif_pos u.2)
  have hS : ∀ u ∈ upperHalf, (f u, β u) ∈ S := fun u hu => (hβ ⟨u, hu⟩).symm ▸ (F ⟨u, hu⟩).2
  have hcont : ContinuousOn (fun u => (f u, β u)) upperHalf :=
    continuousOn_iff_continuous_restrict.2 ((continuous_subtype_val.comp F.continuous).congr fun u => (hβ u).symm)
  refine ⟨β, fun u hu => ?_, ?_, hS⟩
  · obtain ⟨r, hr, hp⟩ := exists_local_analytic_section j hc (hNonzero u hu)
    obtain ⟨σ, hσ, h1⟩ := hp _ (hS u hu) (mem_ball_self hr)
    refine (AnalyticAt.comp (f := f) (hσ.1 _ (mem_ball_self hr)) (hf u hu)).congr ?_
    filter_upwards [(hcont.continuousAt (isOpen_upperHalf2.mem_nhds hu)).eventually
      (hσ.evalGraphClosure hc isOpen_ball (mem_ball_self hr) h1), isOpen_upperHalf2.mem_nhds hu] with y h2 h3
    exact (h2 (hS y h3)).2
  · have := congrArg Prod.snd (hβ ⟨u0, hu0⟩)
    rw [h0] at this
    exact this

theorem connected_extends : IdentityPrincipleFromAction := by
  intro j g d e _ _ h S Γ hc hconn F hF ⟨w0, qZero, h1, h2⟩
  let Z : ParameterFiberPair g d e → Prop := fun p => ∀ᶠ q in 𝓝 p, q ∈ S → F q = 0
  have key : ∀ p ∈ S, ∀ᶠ p' in 𝓝[S] p, (Z p ↔ Z p') := fun p hp => by
    obtain ⟨r, hr, hs⟩ := exists_local_analytic_section j hc (hc.mem p hp).1
    obtain ⟨σ, hσ, h3⟩ := hs p hp (mem_ball_self hr)
    have han : AnalyticOnNhd ℝ (fun w => F (w, σ w)) (ball p.1 r) := fun w hw =>
      AnalyticAt.comp (f := fun w => (w, σ w)) (hF _ (hσ.2 w hw))
        (analyticAt_id.prod (hσ.1 w hw).restrictScalars)
    have hZIff : ∀ q : ParameterFiberPair g d e, q.1 ∈ ball p.1 r → σ q.1 = q.2 → (Z q ↔ ∀ w ∈ ball p.1 r, F (w, σ w) = 0) := by
      intro q hq hq'
      refine ⟨fun hz => han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hq ?_,
        fun hz => (hσ.evalGraphClosure hc isOpen_ball hq hq').mono fun y hy hyS => ?_⟩
      · have h4 : Tendsto (fun w => (w, σ w)) (𝓝 q.1) (𝓝 q) := by
          have := (continuousAt_id.prodMk (hσ.1 _ hq).continuousAt).tendsto
          simp only [id, hq'] at this
          exact this
        filter_upwards [h4.eventually hz, isOpen_ball.mem_nhds hq] with w h5 hEv2
        exact h5 (hσ.2 w hEv2)
      · have := hz _ (hy hyS).1
        rwa [(hy hyS).2] at this
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hσ.evalGraphClosure hc isOpen_ball (mem_ball_self hr) h3),
      self_mem_nhdsWithin] with q h4 h5
    rw [hZIff p (mem_ball_self hr) h3, hZIff q (h4 h5).1 (h4 h5).2]
  have h0 : Z (w0, qZero w0) := by
    have h4 : Tendsto (fun p : ParameterFiberPair g d e => p.1) (𝓝 (w0, qZero w0)) (𝓝 w0) := continuousAt_fst
    filter_upwards [evalGraphClosure hc h1 (h2.mono fun _ h => h.1), h4.eventually h2] with q h5 hEv2 h7
    have := hEv2.2
    rwa [h5 h7] at this
  intro p hp
  have := hconn.induction₂ (fun p p' => Z p ↔ Z p') key (fun _ _ _ _ _ _ a b => a.trans b)
    (fun _ _ _ _ a => a.symm) h2.self_of_nhds.1 hp
  exact (this.1 h0).self_of_nhds hp

theorem preconnected_induction : CoverSurjectiveFromConnected := by
  intro hConnected g d e _ _ h S Γ hc ⟨p, hp⟩ w hw
  have := (hConnected d h hc.ne).isPreconnected.induction₂ (fun w w' => (∃ q, (w, q) ∈ S) ↔ ∃ q, (w', q) ∈ S)
    (fun w hw => by
      obtain ⟨r, hr, 𝓑, -, hB, hs⟩ := hc.loc w hw
      have : ∀ y ∈ ball w r, ∀ y' ∈ ball w r, (∃ q, (y, q) ∈ S) → ∃ q, (y', q) ∈ S := by
        rintro y hy y' hy' ⟨q, hq⟩
        obtain ⟨-, -, σ, hσ, -⟩ := hs _ hq hy
        exact ⟨_, (hB σ hσ).2 y' hy'⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w hr)] with y hy
      exact ⟨this _ (mem_ball_self hr) _ hy, this _ hy _ (mem_ball_self hr)⟩)
    (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ a => a.symm) (hc.mem p hp).1 hw
  exact this.1 ⟨p.2, hp⟩

end PureShimura2.FunctionalTranscendence.H
