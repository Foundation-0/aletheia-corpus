import Ising.PaperI.ComplexAnalysis.Coverings.Definitions

/-!
# Stage C1a: global roots over a half-plane and the local monodromy (locked statements)

First half of the local analysis behind Lemma `lem:cover`
(`manuscript/ising_obstructions_combined.tex`
l.2414-2416: "each cycle of the local monodromy has some length `e`"). Plane analysis only.

* `combRS_rootSpace_isCoveringMapOn`: the projection `(z, y) ↦ z` from the root set
  `{(z, y) : P_z(y) = 0}` is a covering map over the good set. Route: over a small ball about a
  good point the root set is the disjoint union of the graphs of the `n` local roots of
  `artAlg_local_roots` (`ArtAlgSheets.lean`); build the trivialisation directly, or use
  `IsClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn` (`Mathlib/Topology/Covering/Basic.lean`)
  after restricting to the preimage of a closed ball of good points (roots are bounded there by
  `artAlg_root_bound`).
* `combRS_halfplane_roots`: on the half-plane `H = {Re w < log ε}` (convex, hence simply connected
  by `Convex.contractibleSpace`) with `z = c + exp w` ranging over the punctured disc, the roots
  are `n` global analytic functions `Y i`, and the deck shift `w ↦ w + 2πi` permutes them by a
  permutation `σ`. Route: pull the covering back along `w ↦ c + exp w`, lift through each root
  over a base point with `IsCoveringMap.existsUnique_continuousMap_lifts`
  (`Mathlib/Topology/Homotopy/Lifting.lean`); continuity plus `artAlg_root_eventuallyEq` makes the
  lifts analytic; uniqueness of lifts (two continuous root functions on the connected `H` that
  agree at a point agree everywhere) gives `σ`.

Both statements are proved. Helpers: `combRS_puiseuxLift_continuous_fin` (maps into `Fin n` with
closed fibres are continuous), `combRS_puiseuxLift_local_roots_spec` (the local roots are distinct
roots), `combRS_puiseuxLift_lift_unique` (uniqueness of root lifts on convex open sets),
`combRS_puiseuxLift_analyticOnNhd` (continuous root functions over an analytic map are analytic)
and `combRS_puiseuxLift_halfplane_good`.
-/

open Filter Topology Metric
open scoped ContDiff

namespace Ising3D

noncomputable section

/-- A map into `Fin n` all of whose fibres are closed is continuous: the preimage of any set is a
finite union of closed fibres, hence closed. -/
theorem combRS_puiseuxLift_continuous_fin {X : Type*} [TopologicalSpace X] {n : ℕ}
    (f : X → Fin n) (h : ∀ i, IsClosed (f ⁻¹' {i})) : Continuous f := by
  refine continuous_iff_isClosed.2 fun s _ ↦ ?_
  rw [← Set.biUnion_preimage_singleton]
  exact (Set.toFinite s).isClosed_biUnion fun i _ ↦ h i

/-- The local roots of `artAlg_local_roots` at a point `z` of their disc are roots of `P_z`, and
they are pairwise distinct there (the roots at a good point are simple). -/
theorem combRS_puiseuxLift_local_roots_spec {n : ℕ} (a : Fin n → ℂ → ℂ) (y : Fin n → ℂ → ℂ)
    {z : ℂ} (hz : z ∉ artAlgBad a ∧
      (artAlgPoly a z).roots = Multiset.map (fun i ↦ y i z) Finset.univ.val) :
    (∀ i, (artAlgPoly a z).IsRoot (y i z)) ∧ Function.Injective (fun i ↦ y i z) := by
  obtain ⟨hgood, hroots⟩ := hz
  have hnd : (artAlgPoly a z).roots.Nodup := (not_not.1 hgood).2
  refine ⟨fun i ↦ Polynomial.isRoot_of_mem_roots ?_, fun i j hij ↦ ?_⟩
  · rw [hroots]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
  · rw [hroots] at hnd
    exact Multiset.inj_on_of_nodup_map hnd i (Finset.mem_univ_val i) j (Finset.mem_univ_val j) hij

/-- **The root set is a covering over the good set** (l.2414: "the projection to `z` [is] a
finite unramified covering"). -/
theorem combRS_rootSpace_isCoveringMapOn {n : ℕ} (a : Fin n → ℂ → ℂ) :
    IsCoveringMapOn (fun x : {x : ℂ × ℂ // (artAlgPoly a x.1).IsRoot x.2} ↦ x.1.1)
      {z | z ∉ artAlgBad a} := by
  intro z₀ hz₀
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Fin n) ?_
  obtain ⟨δ, hδ, y, hy, hr⟩ := artAlg_local_roots a hz₀
  have hp : Continuous (fun x : {x : ℂ × ℂ // (artAlgPoly a x.1).IsRoot x.2} ↦ x.1.1) :=
    continuous_fst.comp continuous_subtypeVal
  have hroot : ∀ z ∈ ball z₀ δ, ∀ i, (artAlgPoly a z).IsRoot (y i z) :=
    fun z hz ↦ (combRS_puiseuxLift_local_roots_spec a y (hr z hz)).1
  have hinj : ∀ z ∈ ball z₀ δ, Function.Injective (fun i ↦ y i z) :=
    fun z hz ↦ (combRS_puiseuxLift_local_roots_spec a y (hr z hz)).2
  have hmem : ∀ e : (fun x : {x : ℂ × ℂ // (artAlgPoly a x.1).IsRoot x.2} ↦ x.1.1) ⁻¹'
      ball z₀ δ, ∃ i, y i e.1.1.1 = e.1.1.2 := by
    intro e
    have h : e.1.1.2 ∈ (artAlgPoly a e.1.1.1).roots :=
      (Polynomial.mem_roots (artAlgPoly_monic a _).ne_zero).2 e.1.2
    rw [(hr _ e.2).2, Multiset.mem_map] at h
    obtain ⟨i, -, hi⟩ := h
    exact ⟨i, hi⟩
  choose idx hidx using hmem
  have hidx_iff : ∀ e i, idx e = i ↔ y i e.1.1.1 = e.1.1.2 := by
    intro e i
    refine ⟨fun h ↦ h ▸ hidx e, fun h ↦ hinj _ e.2 ?_⟩
    simp only [hidx e, h]
  have hcont : ∀ i, ContinuousOn (y i) (ball z₀ δ) := fun i ↦ (hy i).continuousOn
  refine ⟨inferInstance, ball z₀ δ, mem_ball_self hδ, isOpen_ball, isOpen_ball.preimage hp,
    { toFun := fun e ↦ (⟨e.1.1.1, e.2⟩, idx e)
      invFun := fun u ↦ ⟨⟨(u.1.1, y u.2 u.1.1), hroot _ u.1.2 _⟩, u.1.2⟩
      left_inv := fun e ↦ by
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext rfl (hidx e)
      right_inv := fun u ↦ by
        refine Prod.ext rfl ?_
        exact (hidx_iff _ _).2 rfl
      continuous_toFun := by
        refine Continuous.prodMk (Continuous.subtype_mk (hp.comp continuous_subtypeVal) _) ?_
        refine combRS_puiseuxLift_continuous_fin _ fun i ↦ ?_
        have : idx ⁻¹' {i} = {e | y i e.1.1.1 = e.1.1.2} := by
          ext e
          exact hidx_iff e i
        rw [this]
        refine isClosed_eq ?_ (continuous_snd.comp (continuous_subtypeVal.comp
          continuous_subtypeVal))
        exact (hcont i).comp_continuous (hp.comp continuous_subtypeVal) fun e ↦ e.2
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        refine Continuous.prodMk (continuous_subtypeVal.comp continuous_fst) ?_
        refine continuous_prod_of_discrete_right.2 fun i ↦ ?_
        exact (hcont i).comp_continuous continuous_subtypeVal fun u ↦ u.2 }, fun e ↦ rfl⟩

/-- **Uniqueness of root lifts.** On a convex open set `A ⊆ ℂ`, two continuous maps into the root
set over the same map into the good set, equal at one point, are equal (uniqueness of lifts
through the covering `combRS_rootSpace_isCoveringMapOn`; `A` is contractible, hence simply
connected, and locally path connected). -/
theorem combRS_puiseuxLift_lift_unique {n : ℕ} (a : Fin n → ℂ → ℂ) {A : Set ℂ}
    (hA : Convex ℝ A) (hAo : IsOpen A)
    (g₁ g₂ : C(A, {x : ℂ × ℂ // (artAlgPoly a x.1).IsRoot x.2}))
    (hgood : ∀ w, (g₁ w).1.1 ∉ artAlgBad a) (hfst : ∀ w, (g₁ w).1.1 = (g₂ w).1.1)
    (w₀ : A) (h₀ : g₁ w₀ = g₂ w₀) : g₁ = g₂ := by
  have : ContractibleSpace A := hA.contractibleSpace ⟨w₀, w₀.2⟩
  have : LocallyPathConnectedSpace A := hAo.locallyPathConnectedSpace
  let f : C(A, ℂ) := ⟨fun w ↦ (g₁ w).1.1, by fun_prop⟩
  exact ((combRS_rootSpace_isCoveringMapOn a).existsUnique_continuousMap_lifts f
    (a₀ := w₀) (e₀ := g₁ w₀) rfl hgood).unique ⟨rfl, rfl⟩
    ⟨h₀.symm, funext fun w ↦ (hfst w).symm⟩

/-- **Continuous root functions are analytic.** Let `φ` be analytic on an open set `U` with values
in the good set, and let `Y` be continuous on `U` with `Y w` a root of `P_{φ w}`. Then `Y` is
analytic on `U`: near `w₁ ∈ U` it equals `y_j ∘ φ` for the local root `y_j` through `Y w₁`, by
uniqueness of lifts on a small disc. -/
theorem combRS_puiseuxLift_analyticOnNhd {n : ℕ} (a : Fin n → ℂ → ℂ) {U : Set ℂ}
    (hU : IsOpen U) {φ Y : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ U)
    (hgood : ∀ w ∈ U, φ w ∉ artAlgBad a) (hY : ContinuousOn Y U)
    (hroot : ∀ w ∈ U, (artAlgPoly a (φ w)).IsRoot (Y w)) : AnalyticOnNhd ℂ Y U := by
  intro w₁ hw₁
  obtain ⟨δ, hδ, y, hy, hr⟩ := artAlg_local_roots a (hgood w₁ hw₁)
  have hY₁ : Y w₁ ∈ (artAlgPoly a (φ w₁)).roots :=
    (Polynomial.mem_roots (artAlgPoly_monic a _).ne_zero).2 (hroot w₁ hw₁)
  rw [(hr _ (mem_ball_self hδ)).2, Multiset.mem_map] at hY₁
  obtain ⟨j, -, hj⟩ := hY₁
  have hopen : IsOpen (U ∩ φ ⁻¹' ball (φ w₁) δ) :=
    hφ.continuousOn.isOpen_inter_preimage hU isOpen_ball
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 hopen w₁
    ⟨hw₁, show φ w₁ ∈ ball (φ w₁) δ from mem_ball_self hδ⟩
  have hφc : Continuous fun w : ball w₁ ρ ↦ φ w.1 :=
    hφ.continuousOn.comp_continuous continuous_subtypeVal fun w ↦ (hρsub w.2).1
  have hyj : ∀ w ∈ ball w₁ ρ, (artAlgPoly a (φ w)).IsRoot (y j (φ w)) :=
    fun w hw ↦ (combRS_puiseuxLift_local_roots_spec a y (hr _ (hρsub hw).2)).1 j
  let g₁ : C(ball w₁ ρ, {x : ℂ × ℂ // (artAlgPoly a x.1).IsRoot x.2}) :=
    ⟨fun w ↦ ⟨(φ w.1, Y w.1), hroot w.1 (hρsub w.2).1⟩, Continuous.subtype_mk (hφc.prodMk
      (hY.comp_continuous continuous_subtypeVal fun w ↦ (hρsub w.2).1)) _⟩
  let g₂ : C(ball w₁ ρ, {x : ℂ × ℂ // (artAlgPoly a x.1).IsRoot x.2}) :=
    ⟨fun w ↦ ⟨(φ w.1, y j (φ w.1)), hyj w.1 w.2⟩, Continuous.subtype_mk (hφc.prodMk
      ((hy j).continuousOn.comp_continuous hφc fun w ↦ (hρsub w.2).2)) _⟩
  have hg : g₁ = g₂ := combRS_puiseuxLift_lift_unique a (convex_ball w₁ ρ) isOpen_ball g₁ g₂
    (fun w ↦ hgood w.1 (hρsub w.2).1) (fun _ ↦ rfl) ⟨w₁, mem_ball_self hρ⟩
    (Subtype.ext (Prod.ext rfl hj.symm))
  have heq : (fun w ↦ y j (φ w)) =ᶠ[𝓝 w₁] Y := by
    filter_upwards [ball_mem_nhds w₁ hρ] with w hw
    exact (congrArg (fun g ↦ (g ⟨w, hw⟩).1.2) hg).symm
  exact ((hy j _ (mem_ball_self hδ)).comp (hφ w₁ hw₁)).congr heq

/-- Under the hypothesis of `combRS_halfplane_roots`, the map `w ↦ c + exp w` sends the half-plane
`Re w < log ε` into the good set (`0 < |exp w| = exp (Re w) < ε`). -/
theorem combRS_puiseuxLift_halfplane_good {n : ℕ} (a : Fin n → ℂ → ℂ) {c : ℂ} {ε : ℝ}
    (hε : 0 < ε) (hgood : ∀ z : ℂ, 0 < ‖z - c‖ → ‖z - c‖ < ε → z ∉ artAlgBad a) (w : ℂ)
    (hw : w.re < Real.log ε) : c + Complex.exp w ∉ artAlgBad a := by
  have hn : ‖c + Complex.exp w - c‖ = Real.exp w.re := by
    rw [add_sub_cancel_left, Complex.norm_exp]
  apply hgood
  · rw [hn]
    exact Real.exp_pos _
  · rw [hn, ← Real.exp_log hε]
    exact Real.exp_lt_exp.2 hw

/-- **Global roots over a half-plane and the monodromy permutation** (l.2416). If the punctured
disc `0 < |z - c| < ε` contains no bad point, there are functions `Y i` analytic on the half-plane
`Re w < log ε` whose values at `w` are the `n` roots of `P_{c + exp w}`, and a permutation `σ` with
`Y i (w + 2πi) = Y (σ i) w`. -/
theorem combRS_halfplane_roots {n : ℕ} (a : Fin n → ℂ → ℂ) {c : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hgood : ∀ z : ℂ, 0 < ‖z - c‖ → ‖z - c‖ < ε → z ∉ artAlgBad a) :
    ∃ (Y : Fin n → ℂ → ℂ) (σ : Equiv.Perm (Fin n)),
      (∀ i, AnalyticOnNhd ℂ (Y i) {w : ℂ | w.re < Real.log ε}) ∧
      (∀ w : ℂ, w.re < Real.log ε →
        (artAlgPoly a (c + Complex.exp w)).roots =
          Multiset.map (fun i ↦ Y i w) Finset.univ.val) ∧
      ∀ i (w : ℂ), w.re < Real.log ε →
        Y i (w + 2 * (Real.pi : ℂ) * Complex.I) = Y (σ i) w := by
  classical
  have hHc : Convex ℝ {w : ℂ | w.re < Real.log ε} := convex_halfSpace_re_lt _
  have hHo : IsOpen {w : ℂ | w.re < Real.log ε} :=
    isOpen_lt Complex.continuous_re continuous_const
  have hgH := combRS_puiseuxLift_halfplane_good a hε hgood
  have hsh : ∀ w : ℂ, (w + 2 * (Real.pi : ℂ) * Complex.I).re = w.re := fun w ↦ by simp
  -- the base point `w₀` and the roots `y₀ i z₀` of `P` over `z₀ = c + exp w₀`
  set w₀ : ℂ := ((Real.log ε - 1 : ℝ) : ℂ)
  have hw₀ : w₀.re < Real.log ε := by simp [w₀]
  obtain ⟨δ₀, hδ₀, y₀, -, hr₀⟩ := artAlg_local_roots a (hgH w₀ hw₀)
  obtain ⟨hrroot, hrinj⟩ :=
    combRS_puiseuxLift_local_roots_spec a y₀ (hr₀ _ (mem_ball_self hδ₀))
  set H : Set ℂ := {w : ℂ | w.re < Real.log ε}
  have : ContractibleSpace H := hHc.contractibleSpace ⟨w₀, hw₀⟩
  have : LocallyPathConnectedSpace H := hHo.locallyPathConnectedSpace
  let f : C(H, ℂ) := ⟨fun w ↦ c + Complex.exp w.1, by fun_prop⟩
  -- the lift through each root over `z₀`
  have hlift : ∀ i, ∃ F : C(H, {x : ℂ × ℂ // (artAlgPoly a x.1).IsRoot x.2}),
      F ⟨w₀, hw₀⟩ = ⟨(c + Complex.exp w₀, y₀ i (c + Complex.exp w₀)), hrroot i⟩ ∧
      ∀ w, (F w).1.1 = c + Complex.exp w.1 := by
    intro i
    obtain ⟨F, ⟨hF0, hFp⟩, -⟩ :=
      (combRS_rootSpace_isCoveringMapOn a).existsUnique_continuousMap_lifts f
        (a₀ := ⟨w₀, hw₀⟩)
        (e₀ := ⟨(c + Complex.exp w₀, y₀ i (c + Complex.exp w₀)), hrroot i⟩) rfl
        fun w ↦ hgH w.1 w.2
    exact ⟨F, hF0, fun w ↦ congrFun hFp w⟩
  choose F hF0 hFp using hlift
  -- distinct lifts are disjoint
  have hdist : ∀ (w : H) i j, (F i w).1.2 = (F j w).1.2 → i = j := by
    intro w i j h
    have hij : F i = F j := combRS_puiseuxLift_lift_unique a hHc hHo (F i) (F j)
      (fun v ↦ by rw [hFp]; exact hgH v.1 v.2) (fun v ↦ by rw [hFp, hFp]) w
      (Subtype.ext (Prod.ext (by rw [hFp, hFp]) h))
    have h₀ := congrArg (fun F ↦ (F ⟨w₀, hw₀⟩).1.2) hij
    simp only [hF0] at h₀
    exact hrinj h₀
  let Y : Fin n → ℂ → ℂ := fun i w ↦ if hw : w.re < Real.log ε then (F i ⟨w, hw⟩).1.2 else 0
  have hY : ∀ i w (hw : w.re < Real.log ε), Y i w = (F i ⟨w, hw⟩).1.2 := by
    intro i w hw
    simp only [Y, hw, ↓reduceDIte]
  -- the roots
  have hroots : ∀ w : ℂ, w.re < Real.log ε → (artAlgPoly a (c + Complex.exp w)).roots =
      Multiset.map (fun i ↦ Y i w) Finset.univ.val := by
    intro w hw
    have hnd : (Multiset.map (fun i ↦ Y i w) Finset.univ.val).Nodup := by
      refine Multiset.Nodup.map (fun i j h ↦ hdist ⟨w, hw⟩ i j ?_) Finset.univ.nodup
      rw [← hY i w hw, ← hY j w hw]
      exact h
    have hsub : Multiset.map (fun i ↦ Y i w) Finset.univ.val ≤
        (artAlgPoly a (c + Complex.exp w)).roots := by
      rw [Multiset.le_iff_subset hnd]
      intro x hx
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
      rw [Polynomial.mem_roots (artAlgPoly_monic a _).ne_zero, hY i w hw]
      have h := (F i ⟨w, hw⟩).2
      rw [hFp] at h
      exact h
    refine (Multiset.eq_of_le_of_card_le hsub ?_).symm
    simp [artAlgPoly_card_roots]
  -- analyticity
  have hana : ∀ i, AnalyticOnNhd ℂ (Y i) H := by
    intro i
    refine combRS_puiseuxLift_analyticOnNhd a hHo
      (fun w _ ↦ analyticAt_const.add analyticAt_cexp) hgH ?_ fun w hw ↦ ?_
    · refine continuousOn_iff_continuous_domRestrict.2
        ((continuous_snd.comp (continuous_subtypeVal.comp (F i).continuous)).congr ?_)
      intro w
      exact (hY i w.1 w.2).symm
    · have h := (F i ⟨w, hw⟩).2
      rw [hFp] at h
      rw [hY i w hw]
      exact h
  -- the deck shift `w ↦ w + 2πi`
  have hmemsh : ∀ w : H, (w.1 + 2 * (Real.pi : ℂ) * Complex.I).re < Real.log ε := fun w ↦ by
    rw [hsh]
    exact w.2
  let G : Fin n → C(H, {x : ℂ × ℂ // (artAlgPoly a x.1).IsRoot x.2}) := fun i ↦
    ⟨fun w ↦ F i ⟨w.1 + 2 * (Real.pi : ℂ) * Complex.I, hmemsh w⟩,
      (F i).continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩
  have hGp : ∀ i w, (G i w).1.1 = c + Complex.exp w.1 := by
    intro i w
    simp only [G, ContinuousMap.coe_mk]
    rw [hFp]
    exact congrArg (c + ·) (Complex.exp_periodic w.1)
  have hσ : ∀ i, ∃ j, y₀ j (c + Complex.exp w₀) = (G i ⟨w₀, hw₀⟩).1.2 := by
    intro i
    have h : (G i ⟨w₀, hw₀⟩).1.2 ∈ (artAlgPoly a (c + Complex.exp w₀)).roots := by
      rw [Polynomial.mem_roots (artAlgPoly_monic a _).ne_zero]
      have h' := (G i ⟨w₀, hw₀⟩).2
      rw [hGp] at h'
      exact h'
    rw [(hr₀ _ (mem_ball_self hδ₀)).2, Multiset.mem_map] at h
    obtain ⟨j, -, hj⟩ := h
    exact ⟨j, hj⟩
  choose σf hσf using hσ
  have hGF : ∀ i, G i = F (σf i) := by
    intro i
    refine combRS_puiseuxLift_lift_unique a hHc hHo (G i) (F (σf i))
      (fun v ↦ by rw [hGp]; exact hgH v.1 v.2) (fun v ↦ by rw [hGp, hFp]) ⟨w₀, hw₀⟩ ?_
    rw [hF0]
    exact Subtype.ext (Prod.ext (hGp i _) (hσf i).symm)
  have hσinj : Function.Injective σf := by
    intro i i' h
    have h' : G i = G i' := by rw [hGF, hGF, h]
    exact hdist ⟨_, hmemsh ⟨w₀, hw₀⟩⟩ i i' (congrArg (fun g ↦ (g ⟨w₀, hw₀⟩).1.2) h')
  refine ⟨Y, Equiv.ofBijective σf (Finite.injective_iff_bijective.1 hσinj), hana, hroots, ?_⟩
  intro i w hw
  rw [hY i _ (by rw [hsh]; exact hw), Equiv.ofBijective_apply, hY _ w hw, ← hGF]
  rfl

end

end Ising3D
