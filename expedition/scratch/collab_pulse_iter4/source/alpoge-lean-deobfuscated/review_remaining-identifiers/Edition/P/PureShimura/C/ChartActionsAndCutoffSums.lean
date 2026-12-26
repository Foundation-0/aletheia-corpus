/- Reading edition
Builds analytic charts acted on by congruence subgroups, proves analyticity of cutoff sums
over group elements, and shows combined theta coordinates are invariant and locally
determine lifts.
-/

import P.PureShimura.F.FrameVarietyAndIteratedDerivatives
import P.PureShimura.R.RationalMatrixActionsAndCongruence
import P.PureShimura.T.ThetaSizeBoundsOnSiegelSets

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z.Place2
open Matrix Complex MvPolynomial Filter Topology Metric PureShimura2.Datum2 PureShimura2.H PureShimura2.Z.logT
open Siegel2.F (embed2)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
variable {s : ℕ} {w : smallCols s}

lemma exists_transcendence_basis {κ : Type} [Fintype κ] (η : κ → ℂ) : ∃ (s : ℕ) (I : Fin s → κ), IntegralBasisChange η I := by
  classical
  let P := fun s => ∃ I : Fin s → κ, AlgebraicIndependent ℚ (η ∘ I)
  obtain ⟨I, h⟩ := Nat.findGreatest_spec (P := P) (Fintype.card κ).zero_le ⟨Fin.elim0, algebraicIndependent_empty_type⟩
  refine ⟨_, I, h, fun j => not_not.1 fun c => ?_⟩
  have a : AlgebraicIndependent ℚ (η ∘ fun b => (_root_.finSuccEquiv _ b).elim j I) := by
    convert (AlgebraicIndependent.option_iff.2 ⟨h, c⟩).comp _ (_root_.finSuccEquiv _).injective using 1
    ext b
    simp only [Function.comp_apply]
    cases _root_.finSuccEquiv _ b <;> rfl
  exact (Nat.le_findGreatest (P := P) ((Fintype.card_fin _).symm.trans_le
    (Fintype.card_le_of_injective _ a.injective.of_comp)) ⟨_, a⟩).not_gt (Nat.lt_succ_self _)
lemma analyticAt_tsum {ι : Type} {f : ι → smallCols s → ℂ} {u : ι → ℝ} {r : ℝ} (hrZeroCond : 0 < r) (hu : Summable u)
    (d : ∀ i, DifferentiableOn ℂ (f i) (ball w r)) (b : ∀ i, ∀ z ∈ ball w r, ‖f i z‖ ≤ u i) :
    AnalyticAt ℂ (fun z => ∑' i, f i z) w :=
  HermitianTransfer.DomainAnalyticity.analytic_at_of_separate_diff hrZeroCond (continuousOn_tsum (fun i => (d i).continuousOn) hu b) fun _ hx j =>
    differentiableOn_tsum_of_summable_norm hu (fun i => HermitianTransfer.DomainAnalyticity.joinedRays (d i) hx j) isOpen_ball fun i _ ht => b i _ (HermitianTransfer.DomainAnalyticity.hRowEq hx ht)
lemma eventually_deriv_bounded {κ : Type} [Fintype κ] {β : smallCols s → κ → ℂ} (a : AnalyticAt ℂ β w) (i : ℕ) :
    ∃ x : ℝ, 1 ≤ x ∧ ∀ᶠ w' in 𝓝 w, ∀ j, DerivBounded (standard_statement s) i (fun w => β w j) w' x := by
  have : Finite {l : List (Fin s) // l.length ≤ i} := List.finite_length_le (Fin s) i
  obtain ⟨B, hB⟩ := Finite.exists_le fun q : κ × {l : List (Fin s) // l.length ≤ i} => ‖saturation5 (standard_statement s) q.2.1 (fun w => β w q.1) w‖
  exact ⟨1 + |B|, le_add_of_nonneg_right (abs_nonneg B), (eventually_all.2 fun q : κ × {l : List (Fin s) // l.length ≤ i} =>
    (analyticAt_iteratedDeriv analyticAt_const (analyticAt_pi_iff.1 a q.1) q.2.1).continuousAt.norm.eventually_le_const
      (((hB q).trans (le_abs_self B)).trans_lt (lt_one_add _))).mono fun _ h j l hl => h (j, ⟨l, hl⟩)⟩

variable {D : Datum2} {M M' : ℕ} {γ δ : IntGL D.n} {x p : Vec2 D.n ℝ}
lemma roundedWeight_le_scaled (h : M' ∣ M) (g : γ ∈ D.level2 M) : γ ∈ D.level2 M' := mem_congruence_of_congr g fun i j => (Int.natCast_dvd_natCast.2 h).trans (congr_one_of_mem_congruence g i j)
lemma exists_level_tsum_ne_zero {a : IntGL D.n → ℂ} (M0 : 0 < M') (h : Summable fun γ : D.level2 M' => a γ) (a1 : a 1 ≠ 0) :
    ∃ M, 0 < M ∧ M' ∣ M ∧ ∑' γ : D.level2 M, a γ ≠ 0 := by
  have b := (summable_subtype_iff_indicator (f := a) (s := (D.level2 M' : Set _))).1 h
  obtain ⟨t, ht⟩ := b.tsum_vanishing (ball_mem_nhds 0 (norm_pos_iff.2 a1))
  obtain ⟨B, hB⟩ := Finite.exists_le fun q : t × Fin D.n × Fin D.n => ((q.1.1.1 - 1) q.2.1 q.2.2).natAbs
  refine ⟨M' * (B + 1), by positivity, dvd_mul_right _ _, fun e => ?_⟩
  have := ht (D.level2 (M' * (B + 1)) \ {1}) (Set.disjoint_left.2 fun γ g c => g.2 (Units.ext (sub_eq_zero.1 (Matrix.ext fun i j =>
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (congr_one_of_mem_congruence g.1 i j) ((hB (⟨γ, c⟩, i, j)).trans_lt (by rw [Int.natAbs_natCast]; nlinarith))))))
  have e2 := Summable.tsum_union_disjoint (s := {1}) (t := D.level2 (M' * (B + 1)) \ {1}) Set.disjoint_sdiff_right (b.subtype _) (b.subtype _)
  rw [Set.union_diff_cancel (Set.singleton_subset_iff.2 (one_mem _)), tsum_singleton, Set.indicator_of_mem (one_mem _)] at e2
  have hIndicatorSumZero : ∑' γ : D.level2 (M' * (B + 1)), (D.level2 M' : Set _).indicator a γ = 0 :=
    (tsum_congr fun γ => Set.indicator_of_mem (roundedWeight_le_scaled (dvd_mul_right _ _) γ.2) a).trans e
  rw [mem_ball_zero_iff, eq_neg_of_add_eq_zero_right (e2.symm.trans hIndicatorSumZero), norm_neg] at this
  exact this.false

variable (c : ThetaCoordinateChange D) {z z' : smallCols s → smallCols c.N}
def actOnChart (γ : IntGL D.n) (z : smallCols s → smallCols c.N) (w : smallCols s) : smallCols c.N := c.cd (act2 γ (c.pt (z w)))
open Classical in
def indicatorOnRegion (W : Set (Vec2 D.n ℝ)) (F : (smallCols s → smallCols c.N) → smallCols s → ℂ) (z : smallCols s → smallCols c.N) (w : smallCols s) : ℂ :=
  if ∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W then F z w else 0
variable {c}
lemma pt_mem_of_mem_domain {v : smallCols c.N} (h : v ∈ c.Ω) : c.pt v ∈ D.X := (c.bij.1 v h).1
lemma actOnChart_mem_domain (g : γ ∈ D.level2 M) (h : z w ∈ c.Ω) : actOnChart c γ z w ∈ c.Ω ∧ c.pt (actOnChart c γ z w) = act2 γ (c.pt (z w)) :=
  ⟨(c.bij.2 _ (action_mem_domain2 g (pt_mem_of_mem_domain h))).1, (c.bij.2 _ (action_mem_domain2 g (pt_mem_of_mem_domain h))).2.1⟩
lemma analyticAt_actOnChart (g : γ ∈ D.level2 M) (h : z w ∈ c.Ω) (a : AnalyticAt ℂ z w) : AnalyticAt ℂ (actOnChart c γ z) w :=
  (c.holomorphic γ (Lower.isAut_unipotent_real g) _ h).comp a
lemma eventuallyEq_nhds_of_unique_germ (exists_int_lift_of_reduction : BoundedResidueBasisDegree) {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯} (M0 : 0 < M) (hCubeMul : 3 ∣ M) (b : D.Base M θ 𝒯) {c₀ : κ}
    (a : AnalyticAt ℂ z w) (a' : AnalyticAt ℂ z' w) (h : z w ∈ c.Ω) (n : θ (c.pt (z w)) c₀ ≠ 0) (e : z' w = z w)
    (r : ∀ᶠ w' in 𝓝 w, embed2 θ c₀ (c.pt (z' w')) = embed2 θ c₀ (c.pt (z w'))) : z' =ᶠ[𝓝 w] z := by
  obtain ⟨ψ, -, k, -⟩ := exists_int_lift_of_reduction D M κ θ 𝒯 M0 hCubeMul b c c₀ _ h n
  filter_upwards [r, a.continuousAt.eventually k, a'.continuousAt.eventually (e.symm ▸ k)] with w' k1_2 k2 hLower8
  rw [← hLower8, k1_2, k2]
variable {W : Set (Vec2 D.n ℝ)} {F : (smallCols s → smallCols c.N) → smallCols s → ℂ}
lemma cutoff_congr (hF : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w) (e : z =ᶠ[𝓝 w] z') : indicatorOnRegion c W F z w = indicatorOnRegion c W F z' w := by
  rw [indicatorOnRegion, indicatorOnRegion, hF _ _ _ e, eventually_congr (e.mono fun w' h => by rw [h])]
lemma tsum_cutoff_reindex (hF : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w) (g : δ ∈ D.level2 M) (h : ∀ᶠ w' in 𝓝 w, z w' ∈ c.Ω)
    (e : z' =ᶠ[𝓝 w] actOnChart c δ z) : ∑' γ : D.level2 M, indicatorOnRegion c W F (actOnChart c γ z') w = ∑' γ : D.level2 M, indicatorOnRegion c W F (actOnChart c γ z) w := by
  rw [← (Equiv.mulRight (⟨δ, g⟩ : D.level2 M)).tsum_eq fun γ => indicatorOnRegion c W F (actOnChart c γ z) w]
  refine tsum_congr fun γ => cutoff_congr hF ((h.and e).mono fun w' k => congrArg c.cd ?_)
  rw [k.2, (actOnChart_mem_domain g k.1).2, ← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply]; rfl
lemma differentiableOn_cutoff {U : RationalSubspace D.n} {r : ℝ} (hF : ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω → AnalyticAt ℂ (F z) w)
    (h : ∀ w' ∈ ball w r, AnalyticAt ℂ z w' ∧ z w' ∈ c.Ω) : DifferentiableOn ℂ (indicatorOnRegion c (D.subspaceSlice U p) F z) (ball w r) := by
  by_cases k : ∃ w₁ ∈ ball w r, ∀ᶠ w' in 𝓝 w₁, c.pt (z w') ∈ D.subspaceSlice U p
  · obtain ⟨w₁, k1_2, k2⟩ := k
    have m : ∀ w' ∈ ball w r, c.pt (z w') ∈ D.subspaceSlice U p := fun w' hw => ⟨pt_mem_of_mem_domain (h w' hw).2,
      (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ =>
        AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (f := fun w' => φ (c.pt (z w') - p))
          (fun w' hw => ((LinearMap.toContinuousLinearMap φ).analyticAt _).comp (((c.hAnalytic2.1 _ (h w' hw).2).comp
            (h w' hw).1.restrictScalars).sub analyticAt_const)) (convex_ball w r).isPreconnected k1_2
          (k2.mono fun w' k => (Submodule.mem_dualAnnihilator φ).1 hφ _ k.2) hw⟩
    exact DifferentiableOn.congr (fun w' hw => (hF z w' (h w' hw).1 (h w' hw).2).differentiableAt.differentiableWithinAt)
      fun w' hw => if_pos (mem_of_superset (isOpen_ball.mem_nhds hw) m)
  · exact (differentiableOn_const 0).congr fun w' hw => if_neg fun q => k ⟨w', hw, q⟩

variable {C : D.ThetaFamilyData} {a : ℕ} {𝒜 : Fin a → SquareMatrix D.n ℚ} {c₀ : Fin (C.r M)} {β : smallCols s → Fin (C.r M) ⊕ Fin a × Fin (C.r 3) × Fin (C.r 3) → ℂ}
variable (c z 𝒜 c₀ β) in
def HasCompatibleGaloisLift (w : smallCols s) : Prop := ∀ᶠ w' in 𝓝 w, AnalyticAt ℂ z w' ∧ z w' ∈ c.Ω ∧ C.θ M (c.pt (z w')) c₀ ≠ 0 ∧ etaOfScale C M 𝒜 c₀ (c.pt (z w')) = β w'
lemma projEmbed_level_conj_invariant {α : SquareMatrix D.n ℚ} (h : D.EquivariantBasisChanges D α) (g : δ ∈ D.level2 3) (m : x ∈ D.X) (i j : Fin (C.r 3)) :
    embed2 (C.θ 3) i (modularAction D (castMap2 δ * α) x) j = embed2 (C.θ 3) i (modularAction D α x) j := by
  rw [action_mul4, actOn_intCast_eq_arithmeticAction]
  exact ratio_eq_of_proportional2 (theta_proportional_under_congruence (first_index_card_le_two_pow_T C) g (mapsTo2 h m)) i j
variable (L : GradingRep M 𝒜)
include L
lemma base_of_canonical (C : D.ThetaFamilyData) : D.Base M (C.θ M) (C.𝒯 M) := (C.base M L.1 (residue_zero_iff_exists_nsmul L)).1
lemma first_joint_of_inputs (i : Fin a) : D.EquivariantBasisChanges D (𝒜 i) := L.2.1.elim fun _ h => (h.2 i).1.1
lemma combinedCoords_invariant (g : γ ∈ D.level2 M) (m : x ∈ D.X) : etaOfScale C M 𝒜 c₀ (act2 γ x) = etaOfScale C M 𝒜 c₀ x := by
  ext (j | ⟨i, j, j'⟩)
  · exact ratio_eq_of_proportional2 (theta_proportional_under_congruence (base_of_canonical L C) g m) c₀ j
  obtain ⟨δ, d, e⟩ := L.2.2 i γ g
  rw [← actOn_intCast_eq_arithmeticAction]
  exact (congrArg (embed2 (C.θ 3) j · j') ((action_mul4 _ _ x).symm.trans (congrArg (modularAction D · x) e))).trans (projEmbed_level_conj_invariant (first_joint_of_inputs L i) d m j j')
lemma HasCompatibleGaloisLift.modularAction (h : HasCompatibleGaloisLift c z 𝒜 c₀ β w) (g : γ ∈ D.level2 M) : HasCompatibleGaloisLift c (actOnChart c γ z) 𝒜 c₀ β w := h.mono fun w' k => by
  rw [(actOnChart_mem_domain g k.2.1).2, combinedCoords_invariant L g (pt_mem_of_mem_domain k.2.1)]
  exact ⟨analyticAt_actOnChart g k.2.1 k.1, (actOnChart_mem_domain g k.2.1).1, (ne_zero_iff_of_proportional3 (theta_proportional_under_congruence (base_of_canonical L C) g (pt_mem_of_mem_domain k.2.1)) c₀).2 k.2.2.1, k.2.2.2⟩
lemma HasCompatibleGaloisLift.eventuallyEq_nhds_of_unique_germ (exists_int_lift_of_reduction : BoundedResidueBasisDegree) (h : HasCompatibleGaloisLift c z 𝒜 c₀ β w) (h' : HasCompatibleGaloisLift c z' 𝒜 c₀ β w) : ∃ γ ∈ D.level2 M, z' =ᶠ[𝓝 w] actOnChart c γ z := by
  obtain ⟨a1, a2, a3, hAtPoint⟩ := h.self_of_nhds
  obtain ⟨b1, b2, first_index_card_le_two_pow_T, hAgree9⟩ := h'.self_of_nhds
  obtain ⟨γ, g, e⟩ := ((base_of_canonical L C).sep _ (pt_mem_of_mem_domain a2) _ (pt_mem_of_mem_domain b2)).1 (proportional_of_div_eq a3 first_index_card_le_two_pow_T fun j => congrFun (hAgree9.trans hAtPoint.symm) (.inl j))
  obtain ⟨d1, d2, d3, -⟩ := (h.modularAction L g).self_of_nhds
  exact ⟨γ, g, Place2.eventuallyEq_nhds_of_unique_germ exists_int_lift_of_reduction L.1 (residue_zero_iff_exists_nsmul L) (base_of_canonical L C) d1 b1 d2 d3 ((c.bij.1 _ b2).2.symm.trans (congrArg c.cd e))
    ((h'.and (h.modularAction L g)).mono fun w' k => funext fun j => congrFun (k.1.2.2.2.trans k.2.2.2.2.symm) (.inl j))⟩
lemma lift (exists_int_lift_of_reduction : BoundedResidueBasisDegree) (level2 : uniformGeneralTypeBound) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) {T} (hT : T ∈ C.𝒯 M) {I} (h : coefficientSpace (etaOfScale C M 𝒜 c₀ p) I β w)
    (n : ∏ i ∈ T, β w (.inl i) ≠ 0) (m : x ∈ D.X) (x0 : C.θ M x c₀ ≠ 0) (e : etaOfScale C M 𝒜 c₀ x = β w) :
    ∃ z, HasCompatibleGaloisLift c z 𝒜 c₀ β w ∧ z w = c.cd x := by
  obtain ⟨v1, v2, -⟩ := c.bij.2 x m
  obtain ⟨ψ, k1_2, k2, hLower8⟩ := exists_int_lift_of_reduction D M _ _ _ L.1 (residue_zero_iff_exists_nsmul L) (base_of_canonical L C) c c₀ _ v1 (by rwa [v2])
  have e' : β w ∘ .inl = embed2 (C.θ M) c₀ (c.pt (c.cd x)) := by rw [v2, ← e]; rfl
  have a0 := fun j => analyticAt_pi_iff.1 h.1 (.inl j)
  have a1 : AnalyticAt ℂ (fun w' => β w' ∘ .inl) w := analyticAt_pi_iff.2 a0
  have a2 := k1_2.comp_of_eq a1 e'
  have z0 : ψ (β w ∘ .inl) = c.cd x := e' ▸ k2.self_of_nhds
  refine ⟨fun w' => ψ (β w' ∘ .inl), ?_, z0⟩
  filter_upwards [a2.eventually_analyticAt, a2.continuousAt.eventually (c.op.1.mem_nhds (z0.symm ▸ v1 :)), h.2,
    a1.continuousAt.eventually (e'.symm ▸ hLower8 :), (Finset.analyticAt_fun_prod T fun j _ => a0 j).continuousAt.eventually_ne n]
    with w' b1 b2 first_index_card_le_two_pow_T hAgree9 hTMem11
  obtain ⟨x', m', n', e⟩ := (level2 D C M a 𝒜 c₀ L p hp p0).1 _ first_index_card_le_two_pow_T.1 ⟨T, hT, hTMem11⟩
  have r := (hAgree9 ⟨x', m', n', by rw [← e]; rfl⟩).trans (congrArg (· ∘ Sum.inl) e.symm)
  have hThetaNeZero : C.θ M (c.pt (ψ (β w' ∘ .inl))) c₀ ≠ 0 := (div_ne_zero_iff.1 ((congrFun r c₀).trans_ne (div_ne_zero n' n'))).1
  obtain ⟨γ, g, e2⟩ := ((base_of_canonical L C).sep _ m' _ (pt_mem_of_mem_domain b2)).1 (proportional_of_div_eq n' hThetaNeZero (congrFun r))
  exact ⟨b1, b2, hThetaNeZero, ((congrArg _ e2).trans (combinedCoords_invariant L g m')).trans e⟩

end PureShimura2.Z.Place2
