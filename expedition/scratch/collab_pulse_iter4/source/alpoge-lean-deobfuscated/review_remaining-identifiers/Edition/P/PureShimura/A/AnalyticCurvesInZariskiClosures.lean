/- Reading edition
Studies analytic discs in the period domain, showing their Zariski closures are
irreducible with positive dimension and bounded transcendence, then assembles several
conditional height and finiteness statements.
-/

import P.SpecialPoints.Z.ZilberPinkSpecialClosureStatements
import P.PureShimura.A.AnalyticCurvesInClosedSubsets
import P.PureShimura.P.PowersAlgebraicNumbersAndAssemblies

set_option autoImplicit false
noncomputable section
open PureShimuraBounds2.F
namespace PureShimura2.PrimeFiltrationFamily.M
open Matrix Complex MvPolynomial
open Siegel2 (NonzeroScalarProportional EventuallyOnPositiveMultiples HasTranscendenceDegreeAtMost partitionEntropy ex)
open PureShimura2.L
theorem height_statement_of_inputs (lv : PureShimura2.F.CanonicalHeights2) (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (energyBounds : PureShimura2.F.SubvarietyBasicProperties) (map_arithmeticAction2 : PureShimura2.F.LieDomainTransportByIsomorphism) (alg : ThetaAlgebraicityFromTorsion) : SpecialClosureSpec := by
  rintro D M κ _ θ 𝒯 m0 hm2 b
  have hDomainEq : ∀ U y, D.IsAdmissibleExtension U y → domain2 D.L D.y₀ U = D.subspaceSlice U y := fun U y a => Set.ext fun v => and_congr_right fun _ =>
    ⟨fun h => sub_mem h a.2.2, fun h => by have := add_mem h a.2.2; rwa [sub_add_cancel] at this⟩
  have sp : ∀ S, isSpecialSet D M S ↔ ∃ U y, D.IsAdmissibleExtension U y ∧ S = orbitSet (D.level2 M) (D.subspaceSlice U y) := fun S =>
    ⟨fun ⟨U, s, ⟨y, hy⟩, e⟩ => ⟨U, y, ⟨hy.1, s, hy.2⟩, by rw [← hDomainEq U y ⟨hy.1, s, hy.2⟩]; exact e⟩,
      fun ⟨U, y, a, e⟩ => ⟨U, a.2.1, ⟨y, a.1, a.2.2⟩, by rw [hDomainEq U y a]; exact e⟩⟩
  refine ⟨sp, fun p hp => ?_⟩
  have am := (overflow_le_bucket_capacity D ⊥ p (bot_compatible hp)).2.2.2.2.1
  have le : ∀ U, D.IsAdmissibleExtension U p → D.subspaceSlice (D.partner p) p ⊆ D.subspaceSlice U p := fun U a v h => ⟨h.1, lie_image_span_mono (V := D.partner p) (sInf_le a.2) h.2⟩
  have mv : ∀ U y, D.IsAdmissibleExtension U y → p ∈ orbitSet (D.level2 M) (D.subspaceSlice U y) → ∃ γ ∈ D.level2 M, D.IsAdmissibleExtension (U.map (castMap2 γ).mulVecLin) p ∧
      act2 γ '' D.subspaceSlice U y = D.subspaceSlice (U.map (castMap2 γ).mulVecLin) p ∧ D.hFinMod (U.map (castMap2 γ).mulVecLin) p = D.hFinMod U y := by
    rintro U y a ⟨γ, hγ, v, hWitness, rfl⟩
    obtain ⟨o, e⟩ := (energyBounds D U y (compatible_of_admissible a)).1 v hWitness
    obtain ⟨c, d, f⟩ := translateWitt lv map_arithmeticAction2 (((lv D M).1 γ).1 hγ).1 o
    exact ⟨γ, hγ, ⟨hp, c.2.1, arithmetic_action_mem_mapped_span (by simpa using add_mem hWitness.2 a.2.2)⟩, by rw [← d, lie_domain_eq_of_admissible hWitness.2], f.trans e⟩
  have complexDimension2 := fun U y (a : D.IsAdmissibleExtension U y) => (alg D M κ θ 𝒯 m0 hm2 b U y (compatible_of_admissible a)).2
  have hpMem : p ∈ specialClosure D M p := subset_arithmetic_saturation _ _ (mem_own_lie_domain hp)
  refine ⟨⟨⟨(sp _).2 ⟨_, _, am, rfl⟩, hpMem⟩, fun S h => ?_⟩, complexDimension2 _ _ am, fun N => ⟨?_, ?_⟩⟩
  · obtain ⟨U, y, a, rfl⟩ := (sp S).1 h.1
    obtain ⟨γ, hγ, c, d, -⟩ := mv U y a h.2
    rintro _ ⟨δ, hδ, v, hWitness, rfl⟩
    obtain ⟨w, hw, rfl⟩ := d.symm.subset (le _ c hWitness)
    exact ⟨δ * γ, mul_mem hδ hγ, w, hw, (arithmeticAction_mul_apply _ _ _).symm⟩
  · rintro ⟨U, y, a, d, e⟩
    obtain ⟨γ, hγ, c, -, f⟩ := mv U y a (e ▸ hpMem)
    exact ⟨_, c, f.trans ((complexDimension2 U y a).symm.trans ((congrArg _ e.symm).trans (complexDimension2 _ _ am))),
      projection_level_map_aut (((lv D M).1 γ).1 hγ).1 d⟩
  · rintro ⟨U, a, e, d⟩
    exact ⟨U, p, a, d, congrArg (orbitSet (D.level2 M)) (((energyBounds D _ p (compatible_of_admissible am)).2.1 U (compatible_of_admissible a) (le U a)).2 e.le)⟩
end PureShimura2.PrimeFiltrationFamily.M
namespace PureShimura2.negStep.M
open Matrix Complex PureShimura2.Datum2 Metric Filter
open MvPolynomial (eval)
open Siegel2 (HasTranscendenceDegreeAtMost partitionEntropy NonzeroScalarProportional)
variable {D : Datum2} {M : ℕ} {κ : Type} {θ : Vec2 D.n ℝ → κ → ℂ} {y : ℂ → Vec2 D.n ℝ} [Fintype κ] {𝒯 : Finset (Finset κ)} {W : Set (Vec2 D.n ℝ)}
theorem logDetDefect (B : D.Base M θ 𝒯) (hy : D.LocalModelGrowth y) (P : MvPolynomial κ ℂ) :
    DifferentiableOn ℂ (fun t => eval (θ (y t)) P) (ball 0 1) := by
  simp only [MvPolynomial.eval_eq]
  refine .fun_sum fun m _ => .const_mul (.fun_finsetProd fun i _ => .fun_pow ?_ _) _
  obtain ⟨φ, a, b⟩ := (B.holomorphic i).1
  exact (a.comp (differentiableOn_pi.2 hy.1) fun t ht => ⟨_, hy.2.1 t ht, rfl⟩).congr fun t ht => b _ (hy.2.1 t ht)

theorem exists_rescaled_nonvanishing_coord (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (B : D.Base M θ 𝒯) (hy : D.LocalModelGrowth y) : ∃ (c₀ : κ) (r : ℂ),
    (∀ t ∈ ball (0 : ℂ) 1, r * t ∈ ball (0 : ℂ) 1 ∧ θ (y (r * t)) c₀ ≠ 0) ∧ D.LocalModelGrowth fun t => y (r * t) := by
  have exists_injective_family_of_distinct_fibers : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨c₀, c1⟩ := Function.ne_iff.1 (B.model.ne _ (hy.2.1 0 exists_injective_family_of_distinct_fibers))
  obtain ⟨r, hRPos, r1, r2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t ∈ ball (0 : ℂ) r, θ (y t) c₀ ≠ 0 := by
    have := logDetDefect B hy (.X c₀)
    simp only [MvPolynomial.eval_X] at this
    obtain ⟨ε, a, b⟩ := Metric.eventually_nhds_iff_ball.1
      ((this.differentiableAt (isOpen_ball.mem_nhds exists_injective_family_of_distinct_fibers)).continuousAt.eventually_ne c1)
    exact ⟨min ε 1, lt_min a one_pos, min_le_right _ _, fun t ht => b t (ball_subset_ball (min_le_left _ _) ht)⟩
  have im : (fun t : ℂ => r * t) '' ball 0 1 = ball 0 r := (smul_unitBall (ofReal_ne_zero.2 hRPos.ne')).trans (by
    rw [norm_real, Real.norm_of_nonneg hRPos.le])
  have m0 : ∀ t ∈ ball (0 : ℂ) 1, r * t ∈ ball (0 : ℂ) r := fun t ht => im.le ⟨t, ht, rfl⟩
  have m1 := fun t ht => ball_subset_ball r1 (m0 t ht)
  have hNormHeight2 := hNormHeight2 ch idealUnit hy hRPos r1
  rw [← im, Set.image_image] at hNormHeight2
  exact ⟨c₀, r, fun t ht => ⟨m1 t ht, r2 _ (m0 t ht)⟩, fun i => (hy.1 i).comp (differentiable_id.const_mul _).differentiableOn m1,
    fun t ht => hy.2.1 _ (m1 t ht), by_contra fun u =>
      hNormHeight2 ((Set.countable_singleton _).mono (Set.forall_mem_image.2 fun t ht => by_contra fun z => u ⟨t, ht, z⟩))⟩

theorem hull2 (k2 : Siegel2.F.OperatorAnticommutators) (B : D.Base M θ 𝒯) (hy : D.LocalModelGrowth y) : ∃ W, Siegel2.F.Subvariety2 D.X (Siegel2.F.coordForm θ) W ∧
    (∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) ∧ ∀ Z, Siegel2.F.Closed2 D.X (Siegel2.F.coordForm θ) Z → (∀ t ∈ ball (0 : ℂ) 1, y t ∈ Z) → W ⊆ Z := by
  have d1 := logDetDefect B hy
  have hImageSub : ∀ x ∈ y '' ball 0 1, x ∈ D.X := Set.forall_mem_image.2 hy.2.1
  have hWLe3 := (k2 _ _ _ _ _ B.model).1 _ hImageSub ⟨_, 0, mem_ball_self one_pos, rfl⟩ (by
    rintro _ ⟨_, P, -, -, rfl⟩ _ ⟨_, Q, -, -, rfl⟩ e
    exact (((d1 P).analyticOnNhd isOpen_ball).eq_zero_or_eq_zero_of_mul_eq_zero ((d1 Q).analyticOnNhd isOpen_ball)
      (fun t ht => e _ ⟨t, ht, rfl⟩) (convex_ball 0 1).isPreconnected).imp Set.forall_mem_image.2 Set.forall_mem_image.2)
  refine ⟨_, hWLe3, fun t a => ⟨hy.2.1 t a, fun f _ b => b _ ⟨t, a, rfl⟩⟩, ?_⟩
  rintro _ ⟨T, a, rfl⟩ b x c
  exact ⟨c.1, fun f e => c.2 f (a e) (Set.forall_mem_image.2 fun t ht => (b t ht).2 f e)⟩

theorem analytic_disc_dim_bound (k1_2 : Siegel2.F.AdjointPairs) (k2 : Siegel2.F.OperatorAnticommutators) (tensor2 : Siegel2.F.ModelDimensionFormula) (B : D.Base M θ 𝒯) (hWLe3 : Siegel2.F.Subvariety2 D.X (Siegel2.F.coordForm θ) W)
    {c₀ : κ} (h : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W ∧ θ (y t) c₀ ≠ 0) :
    HasTranscendenceDegreeAtMost (Siegel2.F.dim D.X (Siegel2.F.coordForm θ) W) fun t => Siegel2.F.embed2 θ c₀ (y t) := fun j => by
  have h0 : ∃ τ ∈ W, θ τ c₀ ≠ 0 := ⟨_, h 0 (mem_ball_self one_pos)⟩
  have complexDimension2 := (tensor2 _ _ _ _ _ B.model).2 W c₀ hWLe3 h0
  have pr := (((k2 _ _ _ _ _ B.model).2 c₀).1 W hWLe3 h0).1
  generalize Siegel2.F.dim D.X (Siegel2.F.coordForm θ) W = d at j complexDimension2
  by_contra e
  have : d + 1 ≤ Siegel2.F.transcendenceRank2 (Siegel2.F.hSegment θ c₀ W) := by
    refine ((k1_2 _ _ pr).1 _).2 ⟨j, fun R a => by_contra fun b => e ⟨R, b, fun t ht => ?_⟩⟩
    have c := MvPolynomial.mem_vanishingIdeal_iff.1 a _ ⟨_, h t ht, rfl⟩
    rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_eq_eval] at c
    exact c
  omega

theorem dim_pos_of_disk_in_subvariety (M0 : 0 < M) (hCubeMul : 3 ∣ M) (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (al : ThetaAlgebraicityFromTorsion) (tensor2 : Siegel2.F.ModelDimensionFormula) (n1 : Siegel2.F.hNPos4) (B : D.Base M θ 𝒯) (hy : D.LocalModelGrowth y)
    (hWLe3 : Siegel2.F.Subvariety2 D.X (Siegel2.F.coordForm θ) W) (hPowDiv2 : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) : 0 < Siegel2.F.dim D.X (Siegel2.F.coordForm θ) W := by
  have exists_injective_family_of_distinct_fibers : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have x0 := hy.2.1 0 exists_injective_family_of_distinct_fibers
  obtain ⟨no, -⟩ := tensor2 _ _ _ _ _ B.model
  have nb : D.TorsionMatrixCompatibility ⊥ (y 0) := by
    refine ⟨x0, fun _ _ _ e => ?_, fun x e => ?_⟩
    · rw [(Submodule.mem_bot ℚ).1 e, mulVec_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_reduce_bot (cast_mem_realSpan e), mulVec_zero]; exact zero_mem _
  obtain ⟨o, -⟩ := al D M κ θ 𝒯 M0 hCubeMul B ⊥ (y 0) nb
  have hOrbit : ∀ x ∈ orbitSet (D.level2 M) (D.subspaceSlice ⊥ (y 0)), ∃ γ ∈ D.level2 M, x = act2 γ (y 0) := by
    rintro x ⟨γ, a, z, b, c⟩
    exact ⟨γ, a, c.trans (congrArg (act2 γ) (sub_eq_zero.1 (eq_zero_of_mem_reduce_bot b.2)))⟩
  refine Nat.zero_lt_of_lt (((n1 _ _ _ no).2.2.2.2 _ o).2 W hWLe3
    ⟨fun x a => mem_of_closed_of_orthogonal hWLe3.1 (hPowDiv2 0 exists_injective_family_of_distinct_fibers) (subset_of_slice o.1 a) ((B.sep _ x0 _ (subset_of_slice o.1 a)).2 (hOrbit x a)),
      fun a => hNormHeight2 ch idealUnit hy one_pos le_rfl ?_⟩)
  have : Countable (SquareMatrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  refine (Set.countable_range fun γ : SquareMatrix D.n ℤ => γ.map (Int.cast : ℤ → ℝ) *ᵥ y 0).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨γ, -, c⟩ := hOrbit _ (a (hPowDiv2 t ht))
  exact ⟨γ.1, c.symm⟩

theorem disc_statement_of_inputs (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (hBlock5 : PureShimura2.F.BlockLieProducts) (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (al : ThetaAlgebraicityFromTorsion) (as : AnalyticUniformization) (k1_2 : Siegel2.F.AdjointPairs) (k2 : Siegel2.F.OperatorAnticommutators)
    (tensor2 : Siegel2.F.ModelDimensionFormula) (n1 : Siegel2.F.hNPos4) (t0 : SpecialClosureSpec) (t1 : PureShimura2.F.HeightSizeComparisons) : CurveInducesAtypicalStatement := by
  rintro D M κ _ θ 𝒯 M0 hCubeMul B V U N v y w hV hy hw rk w0 hWitness hU hm h
  replace t0 := t0 D M κ θ 𝒯 M0 hCubeMul B
  obtain ⟨c₀, y', w', e0, a1, c1, hw, rk, w0, h⟩ : ∃ (c₀ : κ) (y' : ℂ → Vec2 D.n ℝ) (w' : ℂ → SquareMatrix D.n ℂ), y 0 = y' 0 ∧
      D.LocalModelGrowth y' ∧ (∀ t ∈ ball (0 : ℂ) 1, θ (y' t) c₀ ≠ 0) ∧ Siegel2.IsHolomorphicAtIdentity (partitionEntropy w') ∧ HasTranscendenceDegreeAtMost 1 (partitionEntropy w') ∧
      w' 0 = v.map (Int.cast : ℤ → ℂ) ∧ ∀ t ∈ ball (0 : ℂ) 1, y' t ∈ V ∧ D.PreservesPeriodFlag (w' t) (y' t) := by
    obtain ⟨c₀, r, m, a1⟩ := exists_rescaled_nonvanishing_coord ch idealUnit B hy
    refine ⟨c₀, fun t => y (r * t), fun t => w (r * t), congrArg y (mul_zero r).symm, a1, fun t ht => (m t ht).2, fun i =>
      (hw i).comp (differentiable_id.const_mul r).differentiableOn fun t ht => (m t ht).1, fun j => ?_,
      (congrArg w (mul_zero r)).trans w0, fun t ht => h _ (m t ht).1⟩
    exact (rk j).imp fun P a => ⟨a.1, fun t ht => a.2 _ (m t ht).1⟩
  rw [e0] at hU hm ⊢
  clear e0 hy
  obtain ⟨U', u1, hUSub, hUProp⟩ := as D M κ θ 𝒯 M0 hCubeMul B _ c₀ a1 c1
  have hT1 := t1 D U U' N v y' w' a1 hw rk w0 hWitness hU u1 fun t ht => ⟨hUSub t ht, (h t ht).2⟩
  obtain ⟨W, hWLe3, hPowDiv2, hImageEq⟩ := hull2 k2 B a1
  have hTripleZero := hUProp _ _ hT1 (analytic_disc_dim_bound k1_2 k2 tensor2 B hWLe3 fun t ht => ⟨hPowDiv2 t ht, c1 t ht⟩)
  obtain ⟨s1, s2⟩ := (hBlock5 D U' _).2 u1
  rw [slice_eq overflow_le_bucket_capacity hU hm] at s2
  obtain ⟨hFirst, hSecond⟩ := al D M κ θ 𝒯 M0 hCubeMul B _ _ (torsionCompat_of_admissible s1)
  obtain ⟨no, -⟩ := tensor2 _ _ _ _ _ B.model
  refine ⟨W, hWLe3, hPowDiv2 0 (mem_ball_self one_pos), hImageEq V hV fun t ht => (h t ht).1, dim_pos_of_disk_in_subvariety M0 hCubeMul ch idealUnit al tensor2 n1 B a1 hWLe3 hPowDiv2,
    fun x hx => ?_⟩
  have hMem := hImageEq _ hFirst.1 (fun t ht =>
    ⟨1, one_mem _, _, ⟨(hUSub t ht).1, lie_image_span_mono le_sup_left (hUSub t ht).2⟩, (arithmeticAction_one_apply _).symm⟩) hx
  have hT0 := (t0.2 x (subset_of_slice hWLe3.1 hx)).1.2 ⟨(t0.1 _).2 ⟨_, _, s1, rfl⟩, hMem⟩
  have hN1 := (n1 _ _ _ no).2.2.2.1 _ _ hT0
  have hT0U := (t0.2 _ hU.1).2.1
  rw [hSecond] at hN1
  rw [hT0U]
  omega

end PureShimura2.negStep.M
theorem PureShimuraBounds2.F.perm_apply_eq_of_fixes_torsion {σ : ℂ ≃+* ℂ} {ζ x : ℂ} (h : σ ζ = ζ) (m : x ∈ IntermediateField.adjoin ℚ {ζ}) : σ x = x :=
  (IntermediateField.adjoin_le_iff (T := (RingHom.eqLocusField σ.toRingHom (.id ℂ)).toIntermediateField fun q => map_ratCast σ q)).2
    (Set.singleton_subset_iff.2 h) m
namespace PureShimura2.LinearGroup.CoordinateAgreement
open Matrix Module PureShimura2.L PureShimura2.Datum2
open Siegel2 (NonzeroScalarProportional)
theorem final_assembly_of_inputs (idealUnit : Siegel2.F.GaloisTransitivity) (hLower8 : Siegel2.F.ProductExpansionNormBounds) (lv : PureShimura2.F.CanonicalHeights2) (hBlock5 : PureShimura2.F.BlockLieProducts) (map_arithmeticAction2 : PureShimura2.F.LieDomainTransportByIsomorphism) (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity) (fd : PureShimura2.F.FiniteCompatibleSubspacesAtLevel)
    (t0 : SpecialClosureSpec) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (re : FundamentalDomainCoverExists) (al : ThetaAlgebraicityFromTorsion) (hTransport15 : GaloisTransportOfLieDomains) : SpecialStructureSpec := by
  intro S D M M0 hCubeMul ζ hz
  replace hTransport15 := hTransport15 S D
  generalize S.C D = C at hTransport15 hz ⊢
  obtain ⟨B, hζ⟩ := C.base M M0 hCubeMul
  replace t0 := t0 D M _ _ _ M0 hCubeMul B
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hSubX : ∀ U y, orbitSet (D.level2 M) (D.subspaceSlice U y) ⊆ D.X := by
    rintro U y _ ⟨γ, a, x, b, rfl⟩
    exact PrimeFiltrationFamily.arithmetic_action_mem_domain (((lv D M).1 γ).1 a).1 b.1
  have hGalois : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ M) = C.ζ M → ∀ p ∈ D.X, ∃ p', Siegel2.F.GaloisRelated D.X (C.θ M) σ p p' ∧ D.sd p' = D.sd p :=
    fun σ h p hp => by
      obtain ⟨p', u, m, c⟩ := (C.ex M σ M0 hCubeMul h).1 p hp
      exact ⟨p', (C.ex M σ M0 hCubeMul h).2 p p' u m c, (hTransport15 σ p p' u m).1⟩
  refine ⟨(t0.1 _).2 ⟨⊤, D.y₀, ⟨x0, fun _ _ _ _ => trivial, mem_realSpan_top⟩, Set.Subset.antisymm
    (fun x h => PrimeFiltrationFamily.subset_arithmetic_saturation _ _ ⟨h, mem_realSpan_top⟩) (hSubX _ _)⟩, fun W h => ?_, fun p h => (t0.2 p h).1,
    fun σ h p hp => (hGalois σ (perm_apply_eq_of_fixes_torsion h hz) p hp).imp fun p' e => ⟨e.1, by rw [(t0.2 p' e.1.2.1).2.1, (t0.2 p hp).2.1, e.2]⟩, fun N => ?_⟩
  · obtain ⟨U, y, a, rfl⟩ := (t0.1 W).1 h
    refine ⟨(al D M _ _ _ M0 hCubeMul B U y (compatible_of_admissible a)).1, (hLower8 _ _ D.X (C.θ M)).2 Siegel2.F.AlgNumbers _ {x ∈ D.subspaceSlice U y | D.IsSpecialPoint x}
      (fun x h => PrimeFiltrationFamily.subset_arithmetic_saturation _ _ h.1) (fun x h => ⟨B.model.ne x h.1.1, fun i j => mem_of_isAlgebraic2 ((idealUnit _ countable_algebraic_numbers2).2.1 _
        (((frameworkInput D).1.image fun z => C.θ M z j / C.θ M z i).mono ?_))⟩) fun f hf z => ?_⟩
    · rintro _ ⟨σ, s, rfl⟩
      obtain ⟨x', c, e⟩ := hGalois σ (s _ (mem_algebraicNumbers_iff.2 hζ)) x h.1.1
      exact ⟨x', ((frameworkInput D).2.1 x' c.2.1).2 (e.trans (((frameworkInput D).2.1 x h.1.1).1 h.2)),
        (ratio_eq_of_proportional2 c.2.2 j i).trans (map_div₀ σ _ _).symm⟩
    · have c : ContinuousOn f (D.subspaceSlice U y) := by
        obtain ⟨_, P, -, -, rfl⟩ := hf
        exact (MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 fun i =>
          ((ho D).2.1 _ (B.holomorphic i).1).1.mono fun x h => h.1)
      have z' : Set.EqOn f (fun _ => 0) (D.subspaceSlice U y) := Set.EqOn.of_subset_closure z c continuousOn_const (fun x h => h.1)
        fun x h => PrimeFiltrationFamily.lie_domain_eq_of_admissible h.2 ▸ (frameworkInput D).2.2 U x (((hBlock5 D U y).1 a).1 x h)
      intro p hp
      have hX := hSubX U y hp
      obtain ⟨γ, g, x, b, e⟩ := hp
      exact (negStep.mem_of_closed_of_orthogonal (D := D) ⟨{f}, Set.singleton_subset_iff.2 hf, rfl⟩ ⟨b.1, fun _ e => e ▸ z' b⟩ hX
        ((B.sep x b.1 p hX).2 ⟨γ, g, e⟩)).2 f rfl
  · obtain ⟨c, PP, c0, re⟩ := re D M M0
    refine ((PP.finite_toSet.biUnion fun P _ => fd D P c N c0).image fun U => orbitSet (D.level2 M) (D.subspaceSlice U 0)).subset ?_
    rintro _ ⟨-, U, y, a, d, rfl⟩
    obtain ⟨γ, g, P, hP, r⟩ := re y a.1
    have u := (((lv D M).1 γ).1 g).1
    obtain ⟨n, e, -⟩ := PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 u (compatible_of_admissible a)
    refine ⟨_, Set.mem_biUnion hP ⟨PrimeFiltrationFamily.projection_level_map_aut u d, _, r, n⟩, ?_⟩
    rw [PrimeFiltrationFamily.lie_domain_eq_of_admissible (x := act2 γ y) (y := 0) (by rw [sub_zero]; exact PrimeFiltrationFamily.arithmetic_action_mem_mapped_span a.2.2)] at e
    simp only [← e]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨δ, h, _, ⟨x, b, rfl⟩, rfl⟩
      exact ⟨δ * γ, mul_mem h g, x, b, (PrimeFiltrationFamily.arithmeticAction_mul_apply _ _ _).symm⟩
    · rintro _ ⟨δ, h, x, b, rfl⟩
      exact ⟨δ * γ⁻¹, mul_mem h (inv_mem g), _, ⟨x, b, rfl⟩, by rw [← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel_right]⟩
end PureShimura2.LinearGroup.CoordinateAgreement
