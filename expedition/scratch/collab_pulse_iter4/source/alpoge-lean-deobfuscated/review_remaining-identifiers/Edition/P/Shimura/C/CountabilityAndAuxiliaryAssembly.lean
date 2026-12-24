/- Reading edition
Proves rational subspaces of a countable finite dimensional space form a countable family
and assembles auxiliary inputs into intermediate statements about theta charts and optimal
families.
-/

import P.Shimura.B.BlockProjectionTranscendence
import P.Shimura.C.ChartPointsAndAnalyticCoords
import P.Shimura.P.ParabolicHullsAndRelations

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.G
open Matrix MvPolynomial Filter Topology Metric PureShimura2 MixedShimura3.A MixedDatum
open Siegel2.F (embed2 coordForm Closed2 Subvariety2)
open MixedShimura2 (EventuallyOnPositiveMultiples.mono EventuallyOnPositiveMultiples.conj2)
open PureShimura2.G (affineCoord2 hom eq_of_close analyticAt_aeval2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem exists_homogeneous_frame (hgZero2 : PureShimura2.G.HasInvariantPlacementSize) {D : Datum2} {M : ℕ} {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯} (m0 : 0 < M) (base_ad_cube_mul_vec : 3 ∣ M) (b : D.Base M θ 𝒯)
    (c : FunctionalTranscendence.ThetaCoordinateChange D) {y₁} (hy : y₁ ∈ D.X) : ∃ (c₀ : κ) (k : ℕ) (h : MvPolynomial κ ℂ), h.IsHomogeneous k ∧ eval (θ y₁) h ≠ 0 ∧
      (∀ i, AnalyticOnNhd ℂ (fun v => θ (c.pt v) i) c.Ω) ∧ (∀ y ∈ D.X, eval (θ y) h ≠ 0 → θ y c₀ ≠ 0) ∧
      HasAnalyticFrame {v ∈ c.Ω | eval (θ (c.pt v)) h ≠ 0} (fun v => embed2 θ c₀ (c.pt v)) (fun v => D.bracket2 (c.pt v)) (D.bracket2 D.y₀) 1 := by
  obtain ⟨c₀, k, h, H, hC0Prop, a, B, g1, g2, hComp10, hComp11, hSizeBound⟩ := hgZero2 D M κ θ 𝒯 m0 base_ad_cube_mul_vec b c y₁ hy
  refine ⟨c₀, k, h, g1, g2, hComp10, fun y u v => ?_, isOpen_iff_mem_nhds.2 fun v u => Eventually.and (c.op.1.mem_nhds u.1)
    ((analyticAt_aeval2 (γ := fun v => θ (c.pt v)) (fun i => hComp10 i v u.1) h).continuousAt.eventually_ne u.2), _, inferInstance, some,
    fun v => affineCoord2 θ c₀ h (c.pt v), H, hC0Prop, a, B, fun z u => ?_, fun v u => ?_⟩
  · have := hSizeBound _ (c.bij.2 y u).1
    rw [(c.bij.2 y u).2.1] at this
    exact (this v).1
  · obtain ⟨y, hYMem, y2, hYRest⟩ := hComp11 z fun f x => u f fun v m => x _ (c.bij.1 v m.1).1 m.2
    rw [← (c.bij.2 y hYMem).2.1] at y2 hYRest
    exact ⟨_, ⟨(c.bij.2 y hYMem).1, y2⟩, hYRest⟩
  obtain ⟨x0, x1, hScaledC0Bound, hCubicBound, hDeltaLe, hNPos⟩ := hSizeBound v u.1 u.2
  have r := fun i => (hComp10 i v u.1).div (hComp10 c₀ v u.1) x0
  exact ⟨⟨rfl, hCubicBound, hDeltaLe, (one_mul _).trans (mul_one _).symm⟩, fun o => o.rec ((analyticAt_aeval2 (γ := fun v => embed2 θ c₀ (c.pt v)) r h).inv
    (show eval _ h ≠ 0 by rw [eq_of_close, hom g1]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero x0)) u.2)) r, x1, hScaledC0Bound, hNPos⟩
theorem countable_rat_submodules {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Countable V] : Countable (Submodule ℚ V) :=
  Function.Surjective.countable (f := fun s : Finset V => Submodule.span ℚ (s : Set V)) fun U => IsNoetherian.noetherian U

theorem eventual_domain_and_chart_bounds (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (y : AuxiliaryConstructionInputs) (j : Gate) (heights_statement_holds : FormCharacterization) (atlas : MixedShimura2.AnalyticUniformization.FiniteChartCover2) (flow_dimension_from_factorization : PureShimura2.G.zariskiLimit) (trace_mul_neg : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (routing_lower_bound : SpecialLocalParametrization)
    (exists_singleton_norm_lower_bound : AnalyticCountableUnionCriterion) (quadratic_limit_of_bounded_defect : CoordinateComparisonAndActionGraphs) (al : SliceSubvarietyAndDimension) (w0 : FamilyCriterionAndCountableCover) (rel : ProductCorrespondenceClosedOverField) (as : CurveTranscendenceBound) : EventualDomainAndChartBounds := fun g =>
  EventuallyOnPositiveMultiples.mono (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (quadratic_limit_of_bounded_defect g) (level_locus_subvariety_and_dim a heights_statement_holds quadratic_limit_of_bounded_defect al g)) (EventuallyOnPositiveMultiples.conj2 (w0 g) (exists_polynomial_relations a y rel g))) (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (as g) (atlas g))
    (EventuallyOnPositiveMultiples.conj2 (a.b.frobBase g) (a.b.stabilizer2 g)))) fun M m0 ⟨⟨⟨quadratic_limit_of_bounded_defect, al⟩, w0, rel⟩, ⟨as, atlas⟩, ⟨c, hCProp, hWeightedBound⟩, mu⟩ r _ _ h3 B κ _ θ 𝒯 b V hV => by
  obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
  obtain ⟨⟨hLimit, hWeightedMonomial⟩, q, -⟩ := quadratic_limit_of_bounded_defect r _ 𝒟 h3 B κ θ 𝒯 b
  have hFixedPoints : ∀ p ∈ B.X r, ∀ z ∈ pairedLocus (MixedShimura2.modular_uniform_below_budget g ⊥, ⊥) p, z = p := fun p hp z v => by
    obtain ⟨v1, v2⟩ := (mem_vertical_locus_iff a heights_statement_holds 𝒟.symm hp).1 v
    obtain ⟨S, s1, s2⟩ := (((a.l.hMatrixInput g r).2.2 _ hp.1).2.2.2.2.2 _ 𝒟.symm).2.2.2.le v1
    exact Prod.ext (by rw [s2, show S = 0 by simpa [MixedShimura2.baseChangeSubmodule] using s1]; simp [MixedShimura2.idempotent_combination_mul]) v2
  have e : Closed2 (B.X r) (coordForm (stateAt 𝒟.θ θ)) = Closed2 (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) := funext fun W => propext
    (((q ⊤).1 W).trans (and_iff_left_of_imp fun c p u z v => (hFixedPoints p (MixedShimura2.N.subset_of_closed6 c u) z v).symm ▸ u))
  have e1 : Subvariety2 (B.X r) (coordForm (stateAt 𝒟.θ θ)) = Subvariety2 (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) := by unfold Siegel2.F.Subvariety2; rw [e]
  obtain ⟨hWidthBound, hGeodesicDist⟩ := w0 r _ 𝒟 h3 B κ θ 𝒯 b
  rw [Siegel2.F.hasSpecialClosure, e1] at hWidthBound
  rw [e, e1] at hGeodesicDist
  obtain ⟨G, -⟩ := assemble_chart_data a x j g r M M B 1
  have : ∀ l : B.L r, ∃ m, ∀ z, TorsionMatrixCompatibility l z → hFinMod l z = m := fun l => (em (∃ z, TorsionMatrixCompatibility l z)).elim
    (fun ⟨z, n⟩ => ⟨_, fun _ n' => depth_eq a heights_statement_holds n' n⟩) fun n => ⟨0, fun z u => (n ⟨z, u⟩).elim⟩
  choose mU hU using this
  have : Countable (Siegel2.MatrixFamily (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have := @countable_rat_submodules
  have : Countable (Siegel2.Lie (g + r)) := (LieSubalgebra.toSubmodule_injective).countable
  obtain ⟨-, -, 𝓗, hH, -, -, co, -⟩ := a.hMax2 g r
  refine finitely_many_optimal_families a.G.f.hAdjointPairs a.G.f.hAnticommutators a.G.f.hFieldInput a.G.f.hNSucc a.G.f.hScaleSum flow_dimension_from_factorization (pl := blockPeriod) (π := blockPeriod (0, B.D.y₀)) (ε := fromBlocks 1 0 0 0) (mU := mU)
    (uniformAuxiliaryCoordinateData := uniformAuxiliaryCoordinateData M ⊥) (TorsionMatrixCompatibility := TorsionMatrixCompatibility) (ws := pairedLocus) (relfinrank_bounds_of_orbit_card := levelOrbit M) (Ω := G.interp.X) (pt := G.point2) hWeightedMonomial
    (fun S => exists₂_congr fun l z => and_congr_right fun _ => and_iff_right (bottom_generated_lie_le a _)) hWidthBound hGeodesicDist
    (fun l z n => hU l z n ▸ al r _ 𝒟 h3 B κ θ 𝒯 b l z n) (rel r _ 𝒟 h3 B κ θ 𝒯 b)
    ⟨_, fun p hp => ⟨((l1 g r B).1 ⊥ 𝒟.symm p hp).2.1, ?_⟩⟩ (fun _ _ => mem_orbit_hull) (fun l p => (Set.countable_range
      fun t : Siegel2.SubFamily (g + r) × IntGL B.D.n => modularAction t.1 t.2 p).mono fun z u => ?_) G.op (fun _ => pointToModel_mem G)
    (fun i v u => (analyticAt_comp_precomp _ (((hH _).1 (co M i.1)).1 _ u.1)).mul (analyticAt_comp_precomp _ ((exists_homogeneous_frame x.hgZero2 m0 h3 b G.c FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.basePoint_mem).elim
      fun _ ⟨_, _, h⟩ => h.2.2.1 i.2 _ u.2))) (fun y₁ hy => ?_) (fun W W' c₀ l z hW hW' hBezout h0 n cast_val_of_dvd => ?_)
    (fun c₀ β Q n hβ hQ rk cl ne => ?_) hV
  · rintro _ ⟨γ, c1, δ, c2, z, finiteness_branch_of_auxiliary_results, rfl⟩
    obtain rfl := hFixedPoints p hp z finiteness_branch_of_auxiliary_results
    obtain ⟨_, -, -, m, -⟩ := (trace_mul_neg g r B).1 γ (MixedShimura2.fixes_low_of_mem_level_group a.l c1) δ (roundedWeight_le_scaled x.lv _ h3 c2)
    obtain ⟨s, s0, d1⟩ := (((a.b.hMLeB2 g r M c _ hWeightedBound).mem γ).1 c1).2 _ hp.1
    obtain ⟨s', s1, d2⟩ := (b.sep _ hp.2 _ (m z hp).1.2).2 ⟨δ, c2, rfl⟩
    exact ⟨(m z hp).1, s * s', mul_ne_zero s0 s1, funext fun i =>
      (congrArg₂ (· * ·) (congrFun d1 i.1) (congrFun d2 i.2)).trans (mul_mul_mul_comm _ _ _ _)⟩
  · obtain ⟨_, rfl, ⟨γ, -, δ, -, _, rfl, e⟩, -⟩ := exists_mutual_orbit_mem a (Set.singleton_subset_iff.2 (L.mem_domain_of_paired_point u.1.1.1 u.1.2.1)) u.2
    exact ⟨(γ, δ), e.symm⟩
  · obtain ⟨⟨c₁, _⟩, n₁⟩ := Function.ne_iff.1 (hWeightedMonomial.ne _ hy)
    replace n₁ := left_ne_zero_of_mul n₁
    obtain ⟨c₂, k, h, g1, g2, -, hComp10, hComp11⟩ := exists_homogeneous_frame x.hgZero2 m0 h3 b G.c hy.2
    obtain ⟨L, -, -, 𝒞, f, cast_val_of_dvd⟩ := atlas r c₁
    have hEvalEq : ∀ z : B.P r, eval (stateAt (MixedShimura2.co M) θ z) (.X (c₁, c₂) * rename (c₁, ·) h) =
        MixedShimura2.co M z.1 c₁ * θ z.2 c₂ * (MixedShimura2.co M z.1 c₁ ^ k * eval (θ z.2) h) := fun z => by
      rw [map_mul, eval_X, eval_rename, ← hom g1]; rfl
    refine ⟨(c₁, c₂), _, _, (isHomogeneous_X ℂ (c₁, c₂)).mul (g1.rename_isHomogeneous (f := (c₁, ·))), (hEvalEq _).trans_ne
      (mul_ne_zero (mul_ne_zero n₁ (hComp10 _ hy.2 g2)) (mul_ne_zero (pow_ne_zero _ n₁) g2)), fun z _ n => left_ne_zero_of_mul (hEvalEq z ▸ n), _,
      f.image fun Y => {v : FunctionalTranscendence.Point3 G.interp | v ∘ .inl ∈ Y.U.Ω ∧ v ∘ .inr ∈ {v ∈ G.c.Ω | eval (θ (G.c.pt v)) h ≠ 0}}, fun v u n => ?_,
      Set.forall_mem_image.2 fun Y _ => ⟨fun v u => ⟨⟨Y.mu.mem _ u.1, u.2.1⟩, mul_ne_zero (Y.rat _ u.1).1
        (hComp10 _ (G.c.bij.1 _ u.2.1).1 u.2.2)⟩, ?_⟩⟩
    · rw [hEvalEq] at n
      obtain ⟨Y, c1, c2⟩ := cast_val_of_dvd _ u.1 (left_ne_zero_of_mul (left_ne_zero_of_mul n))
      exact ⟨_, ⟨Y, c1, rfl⟩, c2, u.2, right_ne_zero_of_mul (right_ne_zero_of_mul n)⟩
    · exact (congrArg (HasAnalyticFrame _ · _ _ _) (funext fun v => funext fun k => div_mul_div_comm _ _ _ _)).mp ((frame_of_model a j Y).abelianProd hComp11)
  · obtain ⟨l', z', c1, c2, finiteness_branch_of_auxiliary_results, i, s, hSlotLabels, hWidthFactor, hPowerLower⟩ := exists_path a x j trace_mul_neg exists_singleton_norm_lower_bound hWeightedBound G m0 h3 b rfl hWeightedMonomial hW hW' hBezout h0 n cast_val_of_dvd
    rw [← hU l z n, ← c2]
    obtain ⟨q, η, R, d1, d2, d3⟩ := analytic_charts_of_domain_properties a x routing_lower_bound G c1
    have hSelfNhds := hPowerLower.self_of_nhds.1
    have hD3First := (d3 _ hSelfNhds.1 hSelfNhds.2.2).1
    exact ⟨q, i, s, η ∘ s, R ∘ s, fun p hp w u => finiteness_branch_of_auxiliary_results (d2 p hp w u.1.1), ⟨hSlotLabels, hD3First.1.comp hSlotLabels, fun p p' => (hD3First.2 p p').comp hSlotLabels⟩, hSelfNhds.1, hWidthFactor,
      hPowerLower.mono fun τ u => ⟨⟨u.1.2.1, (d3 _ u.1.1 u.1.2.2).2, d1 _⟩, u.2⟩⟩
  · have m := fun t u => pointToModel_mem G (cl t u).1.1
    have hDiffOn : Siegel2.IsHolomorphicAtIdentity fun t => lexKey (G.point2 (β t)) := differentiableOn_pi.1 fun t u =>
      (analyticAt_chart_coords G (cl t u).1.1).differentiableAt.comp_differentiableWithinAt t (differentiableOn_pi.2 hβ t u)
    obtain ⟨l, c1, c2, finiteness_branch_of_auxiliary_results⟩ := as h3 r B κ θ 𝒯 b (fun t => G.point2 (β t)) c₀ ⟨⟨fun i => hDiffOn (.inl i), fun t u => (m t u).1⟩,
      fun i => hDiffOn (.inr i), fun t u => (m t u).2, ne⟩ fun t u => (cl t u).1.2
    exact ⟨l, c1, c2, fun b' h => hU l _ c1 ▸ finiteness_branch_of_auxiliary_results n b' (transcendence_of_congruent_curve a x (fun t u => (m t u).2) hDiffOn hQ (fun t u => (cl t u).2) rk) h⟩
theorem auxiliary_statement_of_inputs (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (y : AuxiliaryConstructionInputs) (j : Gate) (heights_statement_holds : FormCharacterization) (atlas : MixedShimura2.AnalyticUniformization.FiniteChartCover2) : ChartBoundsAssembly :=
  fun flow_dimension_from_factorization trace_mul_neg l1 routing_lower_bound exists_singleton_norm_lower_bound quadratic_limit_of_bounded_defect al w0 rel _ as _ => eventual_domain_and_chart_bounds a x y j heights_statement_holds atlas flow_dimension_from_factorization trace_mul_neg l1 routing_lower_bound exists_singleton_norm_lower_bound quadratic_limit_of_bounded_defect al w0 rel as
end MixedShimura3.G
