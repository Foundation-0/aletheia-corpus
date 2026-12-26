/- Reading edition
Uses an identity principle on connected covers to find nonvanishing among countably many
analytic functions, and shows Galois conjugates of generic points still yield specialized
points in the counting set.
-/

import P.MixedShimura.C.CountingCriterionCoordinateFacts
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.OrbitCountingAndSpecialization
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 intToComplex IsCharacteristicCover placeDividesInt Control IsHeightBounded3 complexify2 shiftedRenamedPoly netParams IsFiniteUpToGroup IsUpperRayLift upperRay IsSpanQuotient upper_companion isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint reindex_finSuccEquiv_apply mem_closure_of_nat_mul_mem)
variable {g r M m n : ℕ}
open Siegel2.uniformHeightOrSubspace.encodedChartWitness MvPolynomial

section
variable {G : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (ParameterFiberPair G d e)} {Γ : Subgroup (SubFamily G)}
theorem is_domain_of_connected (hC : AnalyticUniformization.IdentityPrincipleOnCover) (hUniformization8 : AnalyticUniformization.ActionCocycleIdentities) (hc : IsEquivariantSheetCover h S Γ) (hS : IsConnected S) : IsDomain (EntrywiseAnalyticAt S) := by
  obtain ⟨p₀, hp₀⟩ := hS.nonempty
  haveI : Nontrivial (EntrywiseAnalyticAt S) := (evalRingHom4 ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (EntrywiseAnalyticAt S) := ⟨fun {a b} hab => by
    obtain ⟨F, hF, hFSpec⟩ := a.2
    obtain ⟨G', hG, hGSpec⟩ := b.2
    refine or_iff_not_imp_left.2 fun ha => ext_of_eval_eq fun q => (hGSpec q).trans ?_
    obtain ⟨p, hp⟩ : ∃ p : S, F p ≠ 0 := by
      by_contra hn
      push Not at hn
      exact ha (ext_of_eval_eq fun p => (hFSpec p).trans (hn p))
    obtain ⟨r, hr, 𝓑, -, b1, b2⟩ := hc.loc p.1.1 (hc.mem _ p.2).1
    obtain ⟨γ, hγ, s, hs', e⟩ := b2 _ p.2 (mem_ball_self hr)
    have c0 : ContinuousAt s p.1.1 := ((b1 s hs').1 _ (mem_ball_self hr)).continuousAt
    have c1 : ContinuousAt (fun w => actFiber γ (s w)) p.1.1 :=
      (ContinuousAt.comp (g := act5 γ) (f := fun w => (s w).1)
        ((hUniformization8 G _).2 γ ((hc.mem _ ((b1 s hs').2 _ (mem_ball_self hr))).2 γ hγ)).1.continuousAt c0.fst).prodMk c0.snd
    have c2 : Tendsto (fun w => (w, actFiber γ (s w))) (𝓝 p.1.1) (𝓝 p.1) := by
      have := continuousAt_id.prodMk c1
      rwa [ContinuousAt, ← e] at this
    refine hC G d _ h S Γ hc hS.isPreconnected G' (fun p hp => (hG p hp).restrictScalars) ⟨_, _, c1, ?_⟩ q q.2
    filter_upwards [ball_mem_nhds _ hr, c2.eventually ((hF _ p.2).continuousAt.eventually_ne hp)] with w h1 h2
    have hm := hc.exists_stabilize_of_monotone γ hγ _ ((b1 s hs').2 w h1)
    have := congrArg (evalRingHom4 ⟨_, hm⟩) hab
    rw [map_mul, map_zero] at this
    exact ⟨hm, (hGSpec ⟨_, hm⟩).symm.trans ((mul_eq_zero.1 this).resolve_left fun h0 => h2 ((hFSpec ⟨_, hm⟩).symm.trans h0))⟩⟩
  exact NoZeroDivisors.to_isDomain _

theorem exists_zero_of_countable_cover (hC : AnalyticUniformization.IdentityPrincipleOnCover) (hc : IsEquivariantSheetCover h S Γ) (hS : IsConnected S) {ι : Type} [Countable ι] (F : ι → EntrywiseAnalyticAt S)
    (hF : ∀ p : S, ∃ i, evalRingHom4 p (F i) = 0) : ∃ i, F i = 0 := by
  obtain ⟨p, hp⟩ := hS.nonempty
  obtain ⟨r, hr, 𝓑, -, b1, b2⟩ := hc.loc p.1 (hc.mem _ hp).1
  obtain ⟨-, -, s, hs, -⟩ := b2 _ hp (mem_ball_self hr)
  obtain ⟨s1, s2⟩ := b1 s hs
  choose F' a1 a2 using fun i => (F i).2
  have sub : closedBall p.1 (r / 2) ⊆ ball p.1 r := closedBall_subset_ball (half_lt_self hr)
  have hDenseUnion := dense_iUnion_interior_of_closed (f := fun o : Option ι => o.elim (ball p.1 (r / 2))ᶜ fun i =>
      closedBall p.1 (r / 2) ∩ (fun w => F' i (w, s w)) ⁻¹' {0}) (by
    rintro (_ | i)
    · exact isOpen_ball.isClosed_compl
    · exact ContinuousOn.preimage_isClosed_of_isClosed (fun w hw => (ContinuousAt.comp (g := F' i)
        (f := fun w => (w, s w)) (a1 i _ (s2 w (sub hw))).continuousAt
        (continuousAt_id.prodMk (s1 w (sub hw)).continuousAt)).continuousWithinAt) isClosed_closedBall isClosed_singleton)
    (Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 (by
      by_cases hw : w ∈ ball p.1 (r / 2)
      · obtain ⟨i, hi⟩ := hF ⟨_, s2 w (sub (ball_subset_closedBall hw))⟩
        exact ⟨some i, ball_subset_closedBall hw, (a2 i _).symm.trans hi⟩
      · exact ⟨none, hw⟩))
  obtain ⟨w, h1, h2⟩ := hDenseUnion.exists_mem_open isOpen_ball (nonempty_ball.2 (half_pos hr) : (ball p.1 (r / 2)).Nonempty)
  obtain ⟨_ | i, h3⟩ := Set.mem_iUnion.1 h1
  · exact (interior_subset h3 h2).elim
  refine ⟨i, ext_of_eval_eq fun q => (a2 i q).trans (hC G d _ h S Γ hc hS.isPreconnected (F' i)
    (fun p hp => (a1 i p hp).restrictScalars) ⟨w, s, (s1 w (sub (ball_subset_closedBall h2))).continuousAt, ?_⟩ q q.2)⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 h3] with w' h4 using ⟨s2 w' (sub h4.1), h4.2⟩
end

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] {I : RefinementWitness g r M m} {c₀ : LayeredIndex g M} {T : Fin (n + 1) → 𝕃}
  {ξ : Fin m → 𝕃} {c Y : ℕ} {poly9 : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (SubFamily (augmentedCoordinates g r))}
  {ρ : Bool → Γ →* SubFamily (g + r)}
theorem exists_point_of_galois_conjugate (hMonomialLiftAux : AlgebraicLocusFromLocalCharts) (hP1 : F.hMulBound6) (hUniformization8 : AnalyticUniformization.ActionCocycleIdentities) (hAux49 : ProductCompatibilityStatement) (b1 : hBOne) (hA : ModularThetaTransformStatement) (lw : Lw g M)
    (hT : IsTranscendenceBasis ℚ T) (hξ : ∀ i, ξ i ∈ integralClosureSubring T) (cast_val_of_dvd : countingCurveCriterion I c₀ T ξ c Y poly9 𝒮 Γ ρ) (G : PairedEvaluationData g r 𝕃) {l e : ℕ}
    (hl : 0 < l) (hU : ∀ a, BoundedWittIndex l a → T 0 ^ e * G.U l a ∈ integralClosureSubring T ∧ T 0 ^ e * G.U' l a ∈ integralClosureSubring T)
    (root : ∀ k, G.j (G.ζ l k) = intToComplex (2 * l) k) (hSpecialize4 : ∀ p ∈ 𝒮, ∃ φ : integralClosureSubring T →+* ℂ, UniformResiduesBelowDepth G c₀ e l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) (s : 𝕃 ≃ₐ[baseKernel T] 𝕃) (hs : ∀ a, IsAlgebraic ℚ a → s a = a) :
    ∃ p ∈ 𝒮, UniformResiduesBelowDepth G c₀ e l T ξ (fun a => G.j (s a)) p := by
  classical
  have hM := pos_of_level_witness lw
  haveI : NeZero (32 * l ^ 2 * M ^ 2) := ⟨by positivity⟩
  let x : Fin m ⊕ Bool × {a : AuxVar2 (g + r) // BoundedWittIndex l a} → 𝕃 := Sum.elim ξ fun k => T 0 ^ e * cond k.1 (G.U' l k.2) (G.U l k.2)
  let f : ℂ → StepFiber (augmentedCoordinates g r) (Fin m) → Fin m ⊕ Bool × {a : AuxVar2 (g + r) // BoundedWittIndex l a} → ℂ := fun w q =>
    Sum.elim q.2 fun k => w ^ e * hom_isSaturated_mono l c₀ (principalSymmetricBlock k.1 q.1) k.2
  have hx : ∀ k, x k ∈ integralClosureSubring T := by
    rintro (i | ⟨_ | _, a⟩)
    exacts [hξ i, (hU a a.2).1, (hU a a.2).2]
  let cls : Γ → Bool → MatrixFamily (g + r) (ZMod (32 * l ^ 2 * M ^ 2)) := fun γ b => (ρ b γ).1.map Int.cast
  have hClassInvariant : ∀ γ δ : Γ, cls γ = cls δ → ∀ w, ∀ p ∈ 𝒮, f w (actFiber γ.1 p.2) = f w (actFiber δ.1 p.2) := by
    intro γ δ e' w p hp
    funext k
    rcases k with i | ⟨b, a⟩
    · simp only [f, Sum.elim_inl, actFiber]
    · have hq := cast_val_of_dvd.intCast_mulVec_eq.cast_val_of_dvd.exists_stabilize_of_monotone δ.1 δ.2 p hp
      have hp' := counting_criterion_coordinates cast_val_of_dvd b hq
      obtain ⟨-, -, _, h1⟩ := hA g r M lw c₀ (ρ b (γ * δ⁻¹)) (cast_val_of_dvd.st b _).1 (counting_rho_low_block_congr cast_val_of_dvd b _)
      have h2 := (h1 _ hp'.1 hp'.2.1 l hl).2 (by rw [map_mul, map_inv]; exact congr_mul_inv_of_mod_eq (congrFun e' b))
      have h3 := action_mul_apply hUniformization8 cast_val_of_dvd (γ * δ⁻¹) δ hp
      rw [inv_mul_cancel_right] at h3
      show w ^ e * hom_isSaturated_mono l c₀ (principalSymmetricBlock b (actFiber γ.1 p.2).1) a = w ^ e * hom_isSaturated_mono l c₀ (principalSymmetricBlock b (actFiber δ.1 p.2).1) a
      rw [h3, covariant_matrix_action_eq hUniformization8 hAux49 cast_val_of_dvd (γ * δ⁻¹) hq b, h2]
  have hEvalRename : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (complexify2 (shiftedRenamedPoly poly9))) =
      eval (netParams w) (complexify2 (shiftedRenamedPoly poly9)) := fun w => eval_rename _ _ _
  have hReindexInverse : ∀ w : Option (Fin n) → ℂ, netParams (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (eq_optionEquiv_iff.2 fun _ => rfl).symm
  let φ' : integralClosureSubring T →+* ℂ := (G.j.comp (s : 𝕃 →+* 𝕃)).comp (integralClosureSubring T).subtype
  have hValEq : ∀ a ∈ integralClosureSubring T, val φ' a = G.j (s a) := fun a ha => FrobeniusProjectiveFiltration.val_of_cleared_denominator φ' ha
  obtain ⟨q, hq, e'⟩ := specialization_mem hMonomialLiftAux hP1 x hx G.j (rename (finSuccEquiv n).symm (complexify2 (shiftedRenamedPoly poly9)))
    {a | ∃ q, (netParams a.1, q) ∈ 𝒮 ∧ a.2 = f (a.1 0) q}
    (by
      obtain ⟨p, hp⟩ := cast_val_of_dvd.intCast_mulVec_eq.conn.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f _ p.2), p.2, by rwa [hReindexInverse], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [hEvalRename]; exact (cast_val_of_dvd.intCast_mulVec_eq.cast_val_of_dvd.mem _ hq).1)
    (fun w0 h0 => by
      rw [hEvalRename] at h0
      obtain ⟨r', hr, 𝓑, hBasisSpec, hBasisAux, b2⟩ := cast_val_of_dvd.intCast_mulVec_eq.cast_val_of_dvd.loc _ h0
      refine ⟨r', hr, Set.image2 (fun c t w => f (w 0) (actFiber (Function.invFun cls c).1 (t (netParams w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ hBasisSpec, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (hBasisAux t ht).2 (netParams w) (reindex_mem_ball hr hw)
        have hm' := fun w hw => cast_val_of_dvd.intCast_mulVec_eq.cast_val_of_dvd.exists_stabilize_of_monotone _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (netParams (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (netParams w)) w :=
          ((hBasisAux t ht).1 _ (reindex_mem_ball hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => act5 (Function.invFun cls c).1 (t (netParams w)).1) w :=
          DifferentiableAt.comp (g := act5 (Function.invFun cls c).1) (f := fun w => (t (netParams w)).1) w
            ((hUniformization8 _ _).2 _ ((cast_val_of_dvd.intCast_mulVec_eq.cast_val_of_dvd.mem _ (hm w hw)).2 _ (Function.invFun cls c).2)).1.differentiableAt d1.fst
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d1.snd i
        · have d3 : DifferentiableAt ℂ (fun w => hom_isSaturated_mono l c₀ (principalSymmetricBlock b (act5 (Function.invFun cls c).1 (t (netParams w)).1)) a) w :=
            DifferentiableAt.comp (g := fun v => hom_isSaturated_mono l c₀ (principalSymmetricBlock b v) a)
              (f := fun w => act5 (Function.invFun cls c).1 (t (netParams w)).1) w
              (truncated_power_analytic b1 b (counting_criterion_coordinates cast_val_of_dvd b (hm' w hw)).1 (counting_criterion_coordinates cast_val_of_dvd b (hm' w hw)).2.1 l a).differentiableAt d2
          have hDiffAt : DifferentiableAt ℂ (fun w : Fin (n + 1) → ℂ => w 0 ^ e) w := by fun_prop
          simp only [f, Sum.elim_inr, actFiber]
          exact hDiffAt.fun_mul d3
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := b2 _ hq (reindex_mem_ball hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = actFiber γ (t (netParams a.1)) from e']
        exact hClassInvariant ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm _ (netParams a.1, t (netParams a.1)) ((hBasisAux t ht).2 _ (reindex_mem_ball hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, hLeMul3, -, u4⟩, hφ⟩ := hSpecialize4 _ hq
      have e0 : ∀ i, a.1 i = val φ (T i) := fun i => (eq_optionEquiv_iff.1 (rfl : netParams a.1 = netParams a.1) i).trans (eq_optionEquiv_iff.1 u1 i).symm
      refine ⟨φ, hφ, Prod.ext (funext e0) (e.trans (funext ?_))⟩
      rw [e0]
      rintro (i | ⟨_ | _, b⟩)
      exacts [hLeMul3 i, (u4 b b.2).1.symm, (u4 b b.2).2.symm])
    φ' (fun b hb => by rw [hValEq b (mem_closure_of_isAlgebraic hb), hs b hb])
    (by
      have e1 : (eval (netParams fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (intPolyEval T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [netParams, intPolyEval, hValEq _ (FrobeniusProjectiveFiltration.var_mem_rational_hull T i), FrobeniusProjectiveFiltration.alg_equiv_fixes_var]
      rw [hEvalRename]
      have hNeZero37 : poly9 ≠ 0 := fun hNeZero37 => cast_val_of_dvd.nd (by rw [hNeZero37]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) hNeZero37 ?_
      refine FrobeniusProjectiveFiltration.eval_hom_injective hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (X 0 * poly9)).symm.trans h0)
  have hz : ∀ k, IsAlgebraic ℚ (G.ζ l k) := fun k => (isAlgebraic_algHom_iff G.j.toRatAlgHom G.j.injective).1 (by
    show IsAlgebraic ℚ (G.j (G.ζ l k))
    rw [root]; exact isAlgebraic_root_value (by omega) k)
  have e0 := hValEq _ (FrobeniusProjectiveFiltration.var_mem_rational_hull T 0)
  refine ⟨_, hq, congrArg netParams (funext fun i => hValEq _ (FrobeniusProjectiveFiltration.var_mem_rational_hull T i)), fun i => ?_, fun k => ?_, fun a ha => ⟨?_, ?_⟩⟩
  · exact (congrFun e' (.inl i)).symm.trans (hValEq _ (hξ i))
  · show G.j (s (G.ζ l k)) = _
    rw [hs _ (hz k), root]
  · exact (hValEq _ (hU a ha).1).symm.trans ((congrFun e' (.inr (false, ⟨a, ha⟩))).trans (congrArg (· ^ e * _) e0))
  · exact (hValEq _ (hU a ha).2).symm.trans ((congrFun e' (.inr (true, ⟨a, ha⟩))).trans (congrArg (· ^ e * _) e0))
end

theorem specialization_galois_of_inputs (hC : AnalyticUniformization.IdentityPrincipleOnCover) (hUniformization8 : AnalyticUniformization.ActionCocycleIdentities) (hE : FrobeniusProjectiveFiltration.ResiduePowerLifting) (hMonomialLiftAux : AlgebraicLocusFromLocalCharts) (hP1 : F.hMulBound6) (hAux49 : ProductCompatibilityStatement) (b1 : hBOne) (hA : ModularThetaTransformStatement)
    (hi : TruncatedSpanValuationBound) : SpecializationGaloisStatement := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C' t S X₀ Z T ξ ev N c Y poly9 𝒮 Γ ρ D cast_val_of_dvd p₀ hp₀ hind
  classical
  haveI := is_domain_of_connected hC hUniformization8 cast_val_of_dvd.intCast_mulVec_eq.cast_val_of_dvd cast_val_of_dvd.intCast_mulVec_eq.conn
  have hT := D.mod.basis
  have hξ := coordinate_mem_integral_closure D
  obtain ⟨e₀, he₀⟩ := exists_exponent_integral_truncated hi lw D cast_val_of_dvd
  let W : Fin (n + 1) → EntrywiseAnalyticAt 𝒮 := fun i => analyticElement (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let evalHom : MvPolynomial (Fin (n + 1)) ℚ →+* EntrywiseAnalyticAt 𝒮 := eval₂Hom ((constantLift 𝒮).comp (algebraMap ℚ ℂ)) W
  have hComp : ∀ p : 𝒮, (evalRingHom4 p).comp evalHom = polyEval2 fun i => p.1.1 (finSuccEquiv n i) := fun p => ringHom_ext2 fun i => by
    rw [polyEval_X, RingHom.comp_apply, eval₂Hom_X']; rfl
  have int : ∀ b : EntrywiseAnalyticAt 𝒮, (∀ p : 𝒮, evalRingHom4 p b ∈ integralClosureSubring p.1.1) → evalHom.IsIntegralElem b := fun b hb => by
    have c1 : Countable (MvPolynomial (Fin (n + 1)) ℚ) := Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp))
    have c2 : Countable (Polynomial (MvPolynomial (Fin (n + 1)) ℚ)) := Cardinal.mk_le_aleph0_iff.1
      (Polynomial.cardinalMk_le_max.trans (by simp))
    obtain ⟨P, hP⟩ := exists_zero_of_countable_cover hC cast_val_of_dvd.intCast_mulVec_eq.cast_val_of_dvd cast_val_of_dvd.intCast_mulVec_eq.conn (ι := {P : Polynomial (MvPolynomial (Fin (n + 1)) ℚ) // P.Monic})
      (fun P => P.1.eval₂ evalHom b) fun p => by
        obtain ⟨P, h1, h2⟩ := mem_closure_iff_isIntegralElem.1 (FrobeniusProjectiveFiltration.mem_rational_hull_iff.2 fun O h1 h2 => FrobeniusProjectiveFiltration.mem_rational_hull_iff.1 (hb p) O
          (fun o => by simpa using h1 ((finSuccEquiv n).symm o)) h2 : evalRingHom4 p b ∈ integralClosureSubring fun i => p.1.1 (finSuccEquiv n i))
        exact ⟨⟨P, h1⟩, by rw [Polynomial.hom_eval₂, hComp, h2]⟩
    exact ⟨P.1, P.2, hP⟩
  have hIntegral : ∀ i, evalHom.IsIntegralElem (W i) := fun i => int _ fun p => FrobeniusProjectiveFiltration.var_mem_rational_hull p.1.1 _
  have iC : ∀ z, IsAlgebraic ℚ z → evalHom.IsIntegralElem (constantLift 𝒮 z) := fun z hz => int _ fun _ => mem_closure_of_isAlgebraic hz
  let xiFun : Fin m → EntrywiseAnalyticAt 𝒮 := fun i => analyticElement (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, evalHom.IsIntegralElem (xiFun i) := fun i => int _ fun p => (counting_point_properties D cast_val_of_dvd p.2).2.1 i
  let U : Bool → ℕ → AuxVar2 (g + r) → EntrywiseAnalyticAt 𝒮 := fun b L a => analyticElement (fun p => hom_isSaturated_mono L c₀ (principalSymmetricBlock b p.2.1) a) fun p hp =>
    AnalyticAt.comp (g := fun v => hom_isSaturated_mono L c₀ (principalSymmetricBlock b v) a) (f := fun p : TM g r n m => p.2.1)
      (truncated_power_analytic b1 b (counting_criterion_coordinates cast_val_of_dvd b hp).1 (counting_criterion_coordinates cast_val_of_dvd b hp).2.1 L a) (analyticAt_fst.comp analyticAt_snd)
  have hEvalProduct : ∀ b L a E (p : 𝒮), evalRingHom4 p (W 0 ^ E * U b L a) = p.1.1 (finSuccEquiv n 0) ^ E * hom_isSaturated_mono L c₀ (principalSymmetricBlock b p.1.2.1) a :=
    fun b L a E p => by rw [map_mul, map_pow]; rfl
  have iU : ∀ b (L k E : ℕ) (a : AuxVar2 (g + r)), 0 < L → ∑ i, |a (.inr (Fin.natAdd g i))| ≤ 4 * L * k → e₀ k ≤ E →
      evalHom.IsIntegralElem (W 0 ^ E * U b L a) := fun b L k E a h1 h2 h3 => int _ fun p => by
    rw [hEvalProduct, finSuccEquiv_zero]; exact he₀ p p.2 b L k E a h1 h2 (.inr h3)
  obtain ⟨embedding, φ₀, e1, e2⟩ := cast_val_of_dvd.periodPoints2 p₀ hp₀
  have hAlgIndep : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := exists_extension5 hT φ₀ (by rw [funext (eq_optionEquiv_iff.1 e1)]; exact hAlgIndep)
  have hjT : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (FrobeniusProjectiveFiltration.var_mem_rational_hull T i)).trans (eq_optionEquiv_iff.1 e1 i)
  have hjXi : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := integral_values_lift_and_extend hE hT.1 evalHom (evalRingHom4 ⟨p₀, hp₀⟩) j (by
    rw [hComp]; exact ringHom_ext2 fun i => by rw [polyEval_X, RingHom.comp_apply, polyEval_X, hjT])
  have w0 : p₀.1 (finSuccEquiv n 0) ≠ 0 := by rw [finSuccEquiv_zero]; exact counting_point_base_ne_zero cast_val_of_dvd hp₀
  have isFormula_exists_bounded_int_vector : ∀ (L : ℕ) k, ∃ z : 𝕃, 0 < L → z ∈ integralClosureSubring T ∧ j z = intToComplex (2 * L) k := fun L k => by
    by_cases hL : 0 < L
    · obtain ⟨z, hz⟩ := h1 _ (iC _ (isAlgebraic_root_value (by omega : 0 < 2 * L) k))
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => (hL h).elim⟩
  have isFormula_exists_vector : ∀ b (L : ℕ) a, ∃ z : 𝕃, 0 < L → j z = hom_isSaturated_mono L c₀ (principalSymmetricBlock b p₀.2.1) a := fun b L a => by
    by_cases hL : 0 < L
    · have nn : 0 ≤ ∑ i, |a (.inr (Fin.natAdd g i))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      obtain ⟨z, -, hz⟩ := h1 _ (iU b L (∑ i, |a (.inr (Fin.natAdd g i))|).toNat _ a hL (by
        rw [Int.toNat_of_nonneg nn]; exact le_mul_of_one_le_left nn (by omega)) le_rfl)
      exact ⟨z / T 0 ^ _, fun _ => by rw [map_div₀, hz, hEvalProduct, map_pow, hjT, mul_div_cancel_left₀ _ (pow_ne_zero _ w0)]⟩
    · exact ⟨0, fun h => (hL h).elim⟩
  choose chartMap4 hOneLeZ2 using isFormula_exists_bounded_int_vector
  choose V v1 using isFormula_exists_vector
  let G : PairedEvaluationData g r 𝕃 := ⟨chartMap4, V false, V true, j, principalSymmetricBlock false p₀.2.1, principalSymmetricBlock true p₀.2.1⟩
  refine ⟨G, e₀ r, ⟨by rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext hjXi]; exact embedding,
    fun L hL => ⟨fun k => (hOneLeZ2 L k hL.pos).2, fun a => ⟨v1 false L a hL.pos, v1 true L a hL.pos⟩⟩⟩, rfl, rfl,
    eq_optionEquiv_iff.2 hjT, fun L hL e he => ?_⟩
  have hjMul : ∀ b a, j (T 0 ^ e * V b L a) = evalRingHom4 ⟨p₀, hp₀⟩ (W 0 ^ e * U b L a) := fun b a => by
    rw [hEvalProduct, map_mul, map_pow, hjT, v1 b L a hL.pos]
  have hIU := fun b a (ha : BoundedWittIndex L a) => iU b L r e a hL.pos (sum_abs_upper_tail_le ha) he
  have hMemSubring : ∀ b a, BoundedWittIndex L a → T 0 ^ e * V b L a ∈ integralClosureSubring T := fun b a ha => by
    obtain ⟨z, hzMem, hjEq⟩ := h1 _ (hIU b a ha)
    rwa [← j.injective (hjEq.trans (hjMul b a).symm)]
  have h3 : ∀ p ∈ 𝒮, ∃ φ : integralClosureSubring T →+* ℂ, UniformResiduesBelowDepth G c₀ e L T ξ (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (evalRingHom4 ⟨p, hp⟩)
    have k : ∀ b a, BoundedWittIndex L a → val ψ (T 0 ^ e * V b L a) = val ψ (T 0) ^ e * hom_isSaturated_mono L c₀ (principalSymmetricBlock b p.2.1) a := fun b a ha => by
      rw [hψ _ (hIU b a ha) _ (hjMul b a), hEvalProduct, hψ _ (hIntegral 0) _ (hjT 0)]; rfl
    exact ⟨ψ, ⟨eq_optionEquiv_iff.2 fun i => hψ _ (hIntegral i) _ (hjT i), fun i => (hψ _ (iX i) _ (hjXi i)).symm,
      fun k => hψ _ (iC _ (isAlgebraic_root_value (by have := hL.pos; omega) k)) _ (hOneLeZ2 L k hL.pos).2,
      fun a ha => ⟨k false a ha, k true a ha⟩⟩, fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨fun p hp => (h3 p hp).imp fun _ h => h.1, fun p hp e' => ?_, exists_point_of_galois_conjugate hMonomialLiftAux hP1 hUniformization8 hAux49 b1 hA lw hT hξ cast_val_of_dvd G hL.pos
    (fun a ha => ⟨hMemSubring false a ha, hMemSubring true a ha⟩) (fun k => (hOneLeZ2 L k hL.pos).2) h3⟩
  obtain ⟨ψ, ⟨u1, hLeMul3, hU3, u4⟩, ha⟩ := h3 p hp
  obtain ⟨j', hj'⟩ := exists_extension5 hT ψ (by rw [funext (eq_optionEquiv_iff.1 u1), e']; exact hAlgIndep)
  obtain ⟨s, hs⟩ := exists_algEquiv_compose hT j j' fun i => by rw [hj' _ (FrobeniusProjectiveFiltration.var_mem_rational_hull T i), eq_optionEquiv_iff.1 u1 i, e', hjT]
  have k : ∀ a ∈ integralClosureSubring T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
  have hk0 := (k _ (FrobeniusProjectiveFiltration.var_mem_rational_hull T 0)).symm
  exact ⟨s, fun a h => j.injective ((k a (mem_closure_of_isAlgebraic h)).trans (ha a h)),
    eq_optionEquiv_iff.2 fun i => (k _ (FrobeniusProjectiveFiltration.var_mem_rational_hull T i)).trans (eq_optionEquiv_iff.1 u1 i), fun i => (hLeMul3 i).trans (k _ (hξ i)).symm,
    fun i => (k _ (hOneLeZ2 L i hL.pos).1).trans (hU3 i),
    fun a h => ⟨(k _ (hMemSubring false a h)).trans ((u4 a h).1.trans (congrArg (· ^ e * _) hk0)),
      (k _ (hMemSubring true a h)).trans ((u4 a h).2.trans (congrArg (· ^ e * _) hk0))⟩⟩
end MixedShimura2.Special2.OrbitCountingAndSpecialization
