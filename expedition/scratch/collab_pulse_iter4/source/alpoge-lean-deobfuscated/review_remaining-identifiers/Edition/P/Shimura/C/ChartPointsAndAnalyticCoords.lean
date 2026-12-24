/- Reading edition
Shows chart points land in the mixed space, every mixed point arises from a chart point,
coordinates are analytic, and theta ratios stay algebraic, feeding a local curve
construction.
-/

import P.Shimura.P.ProductCharts
import P.Shimura.M.ModularActionOrbitBasics
import P.PureShimura.A.AlgebraicDependenceAndAnalyticSections
import P.PureShimura.P.ProjectionLocusAlgebraicity
import P.PureShimura.H.HomogeneousPolynomialIntegralityTools
import P.MixedShimura.A.AdaptedSupportsAndMainAssemblies
import P.MixedShimura.E.ExponentialGrowthClosureAndAdmissibility
import P.MixedShimura.R.RatioCoordinateInvarianceAndChartAssembly
import P.MixedShimura.E.ExponentialGrowthBoundsAndAlgebraicRelations

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.G
open Matrix MvPolynomial Filter Topology Metric PureShimura2 MixedShimura3.A MixedDatum
open Siegel2.AnalyticUniformization (sym upperTriangularCoords isAlgebraicOver)
open MixedShimura2.AnalyticUniformization (nonvanishingLocus ratioCoords2)
open Siegel2.F (embed2 coordForm)

theorem algebraic_quotient_coord {E d κ : Type} {D : Set E} {a : E → d → ℂ} {θ : E → κ → ℂ} {c : κ} {𝒰 : Finset κ} (m : c ∈ 𝒰)
    (h : ∀ k, isAlgebraicOver D a (embed2 θ c · k)) (n : ∀ v ∈ D, ∏ k ∈ 𝒰, θ v k ≠ 0) (o) : isAlgebraicOver D a (ratioCoords2 θ c 𝒰 · o) := by
  have e : ∀ x, eval (embed2 θ c x) (∏ k ∈ 𝒰, .X k) = (∏ k ∈ 𝒰, θ x k) / θ x c ^ 𝒰.card := fun x => by simp [embed2, Finset.prod_div_distrib]
  obtain ⟨r1, -, -, r2, -⟩ := FunctionalTranscendence.theta_translate_norm_bounds2 _ _ D a
  rcases o with _ | k
  exacts [by simpa only [e, inv_div, ratioCoords2, Option.elim] using r2 _ (r1 _ _ (∏ k ∈ 𝒰, .X k) h) fun v u => (e v).trans_ne (div_ne_zero (n v u)
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.1 (n v u) c m))), h k]
variable {g r L M : ℕ} {B : MixedDatum g} (G : UniformizingFamily B r L M)
theorem pointToModel_mem {v} (h : v ∈ G.interp.X) : G.point2 v ∈ B.X r := ⟨h.1, (G.c.bij.1 _ h.2).1⟩
theorem exists_chart_point_of_mem {z} (h : z ∈ B.X r) : ∃ v ∈ G.interp.X, G.point2 v = z :=
  have e := Siegel2.AnalyticUniformization.sym_unsym_of_transpose_eq h.1.1
  ⟨Sum.elim (upperTriangularCoords z.1) (G.c.cd z.2), ⟨(congrArg (· ∈ MixedShimura2.siegelBlockMatrices g r) e).mpr h.1, (G.c.bij.2 _ h.2).1⟩, Prod.ext e (G.c.bij.2 _ h.2).2.1⟩
theorem analyticAt_chart_coords {v} (h : v ∈ G.interp.X) : AnalyticAt ℂ (fun v => lexKey (G.point2 v)) v :=
  analyticAt_sum_elim (.pi fun p => Siegel2.AnalyticUniformization.analyticAt_sym_apply (analyticAt_comp_right _ v) p.1 p.2) (analyticAt_comp_precomp (f := fun v => B.D.co B.D.y₀ (G.c.pt v)) _
    (((LinearMap.toContinuousLinearMap G.c.B.mulVecLin).analyticAt _).congr
      (mem_of_superset (G.c.op.1.mem_nhds h.2) fun _ u => (G.c.co u).symm)))
instance {m : Type} [Finite m] : Countable (Matrix m m ℤ) := inferInstanceAs (Countable (m → m → ℤ))
instance {n : ℕ} : Countable (IntGL n) := Units.val_injective.countable

theorem exists_path (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (j : Gate) (trace_mul_neg : frameTransportUnderBasisChange) (exists_singleton_norm_lower_bound : AnalyticCountableUnionCriterion) {c growthExp} (hRelation3 : MixedShimura2.Good g M c growthExp) (G : UniformizingFamily B r M M) {κ : Type} [Fintype κ]
    {θ : Vec2 B.D.n ℝ → κ → ℂ} {𝒯 blockFamily2} (hM : 0 < M) (h3 : 3 ∣ M) (hB : B.D.Base M θ 𝒯) {Θ} (hEvalAeval : Θ = stateAt (MixedShimura2.co M) θ) (hModel18 : Siegel2.F.ImportedModel (B.X r) Θ blockFamily2)
    {W W' c₀ l y} (hW : Siegel2.F.Subvariety2 (B.X r) (coordForm Θ) W) (hW' : Siegel2.F.Closed2 (B.X r) (coordForm Θ) W') (exists_bezout_on_zero_locus : ¬ W ⊆ W')
    (h0 : ∀ x ∈ B.X r, x ∉ W' → Θ x c₀ ≠ 0) (left_combined_of_linear_input : TorsionMatrixCompatibility l y) (cast_val_of_dvd : W ⊆ levelOrbit M (pairedLocus l y)) : ∃ l' y', TorsionMatrixCompatibility l' y' ∧ hFinMod l' y' = hFinMod l y ∧
      pairedLocus l' y' ⊆ levelOrbit M (pairedLocus l y) ∧ ∃ (i : Fin (Siegel2.F.dim (B.X r) (coordForm Θ) W) → _) (s : (Fin (Siegel2.F.dim (B.X r) (coordForm Θ) W) → ℂ) → FunctionalTranscendence.Point3 G.interp),
      AnalyticAt ℂ s 0 ∧ G.point2 (s 0) ∉ W' ∧ ∀ᶠ τ in 𝓝 0, (s τ ∈ G.interp.X ∧ G.point2 (s τ) ∈ W ∩ pairedLocus l' y') ∧
        ∀ k, embed2 Θ c₀ (G.point2 (s τ)) (i k) = embed2 Θ c₀ (G.point2 (s 0)) (i k) + τ k := by
  obtain ⟨yOut, hy1, ny⟩ := Set.not_subset.1 exists_bezout_on_zero_locus
  obtain ⟨𝓕, f1, f2⟩ := hW.1
  have x1 := (f2.le hy1).1
  have n0 := mul_ne_zero_iff.1 (hEvalAeval ▸ h0 yOut x1 ny :)
  obtain ⟨sWitness, s0, s1⟩ := MixedShimura2.AnalyticUniformization.exists_support_of_adapted ((a.b.hMLeB2 g r M c _ hRelation3).off _ x1.1)
  obtain ⟨T, hT, hTSupport, s2, hIterates, hFrame⟩ := FunctionalTranscendence.exists_chart_containing3 hB.model x1.2 n0.2
  obtain ⟨U₁, ⟨hU1Open, hU1Sub, hx₁⟩, mu, z₁⟩ := (MixedShimura2.AnalyticUniformization.ground_chart_assembly a.G.f.hLTwo a.l.hOptimalInput a.l.hSymmetricInput a.l.hMFourth a.l.hMatrixInput j.action_identities_hold a.b.hMLeB2 a.b.hDepth8 MixedShimura2.AnalyticUniformization.P.nonvanishing_locus_preconnected
    MixedShimura2.AnalyticUniformization.theta_ratio_closure a.hMax2 g r M c _ hRelation3).2 _ s0 _ ((s1 _).2 n0.1)
  obtain ⟨a₂, ρ₂, hWeightCtrl, hAdmSeq, hImageSet, h₁, h₂⟩ := exists_action_data G.c M
  obtain ⟨U₂, hU2Open, hUTwoAux, hx₂, -, cn, z₂, -⟩ := x.ub B.D G.c M a₂ ρ₂ hWeightCtrl hAdmSeq h₁ h₂ hImageSet κ θ 𝒯 hM hB T hT hTSupport s2 _ hIterates
  have hMemProd : ∀ z, z ∈ nonvanishingLocus (B.X r) Θ (sWitness ×ˢ hTSupport) ↔ z.1 ∈ nonvanishingLocus (MixedShimura2.siegelBlockMatrices g r) (MixedShimura2.co M) sWitness ∧ z.2 ∈ nonvanishingLocus B.D.X θ hTSupport := fun z => by
    simp only [nonvanishingLocus, Set.mem_setOf_eq, Finset.prod_ne_zero_iff, hEvalAeval, stateAt, Finset.mem_product, mul_ne_zero_iff]
    exact ⟨fun h => ⟨⟨h.1.1, fun k u => (h.2 (k, _) ⟨u, hIterates⟩).1⟩, h.1.2, fun k u => (h.2 (_, k) ⟨(s1 _).2 n0.1, u⟩).2⟩,
      fun h => ⟨⟨h.1.1, h.2.1⟩, fun k u => ⟨h.1.2 _ u.1, h.2.2 _ u.2⟩⟩⟩
  obtain ⟨V, hVMem, hx, P₀, -, hP⟩ : ∃ V : FunctionalTranscendence.Uniform2 G.interp _, (∀ v, v ∈ V.Ω ↔ v ∈ G.interp.X ∧ G.point2 v ∈ nonvanishingLocus (B.X r) Θ (sWitness ×ˢ hTSupport)) ∧
      (∀ v, V.x v = Sum.elim (ratioCoords2 (MixedShimura2.co M) c₀.1 sWitness (G.point2 v).1) (ratioCoords2 θ c₀.2 hTSupport (G.point2 v).2)) ∧ ∃ P, FunctionalTranscendence.IsDefiningPrime V P := by
    obtain ⟨v, m, rfl⟩ := exists_chart_point_of_mem G x1
    have m1 := hU1Sub.ge (show v ∘ .inl ∈ _ from ⟨x1.1, Finset.prod_ne_zero_iff.2 fun k => (s1 k).1⟩)
    have hInU2 := hUTwoAux.ge (show v ∘ .inr ∈ _ from ⟨m.2, hFrame⟩)
    exact ⟨toGeometricPoint3 mu hU1Open hImageSet hU2Open, fun v => ⟨fun h => ⟨⟨mu.mem _ h.1, (hUTwoAux.le h.2).1⟩, (hMemProd _).2 ⟨hU1Sub.le h.1, (hUTwoAux.le h.2).2⟩⟩,
      fun h => ⟨hU1Sub.ge ((hMemProd _).1 h.2).1, hUTwoAux.ge ⟨h.1.2, ((hMemProd _).1 h.2).2⟩⟩⟩, fun v => congrArg₂ Sum.elim (congrFun hx₁ _) (congrFun hx₂ _),
      (z₁ ⟨_, m1⟩).elim fun _ p => (z₂ ⟨_, hInU2⟩).elim fun _ q => exists_defining_prime_product mu hU1Open hImageSet hU2Open p q cn ⟨v, m1, hInU2⟩⟩
  clear hU1Open hU1Sub hx₁ mu z₁ hU2Open hUTwoAux hx₂ cn z₂ U₁ U₂ hImageSet h₁ h₂
  have e1 : ∀ v, embed2 Θ c₀ (G.point2 v) = fun k => V.x v (.inl (some k.1)) * V.x v (.inr (some k.2)) := fun v => funext fun k => by
    rw [hx, hEvalAeval]; exact (div_mul_div_comm _ _ _ _).symm
  let V' : FunctionalTranscendence.Uniform2 G.interp (_ ⊕ _) := ⟨V.Γ, V.Ω, fun v => Sum.elim (V.x v) (embed2 Θ c₀ (G.point2 v)), V.isOpen, V.boundary_condition_of_approx, fun γ c v m =>
    ⟨(V.exists_stabilize_of_monotone γ c v m).1, by simp only [e1, (V.exists_stabilize_of_monotone γ c v m).2]⟩, fun v m => analyticAt_sum_elim (V.hAnalytic2 v m) (by
      simp only [e1]; exact AnalyticAt.pi fun k => (analyticAt_pi_iff.1 (V.hAnalytic2 v m) _).mul (analyticAt_pi_iff.1 (V.hAnalytic2 v m) _)),
    fun v m => (V.theta_tangent_eq_zero_of_proportional v m).elim fun f h => ⟨.inl ∘ f, h⟩, fun K c => (V.proper _ (c.image (rhoLinear .inl).continuous)).imp fun _ a =>
      ⟨a.1, a.2.1, fun v m k => a.2.2 v m ⟨_, k, rfl⟩⟩⟩
  have m0 : c₀ ∈ sWitness ×ˢ hTSupport := Finset.mem_product.2 ⟨(s1 _).2 n0.1, hIterates⟩
  have nz : ∀ v ∈ V.Ω, Θ (G.point2 v) c₀ ≠ 0 := fun v m => Finset.prod_ne_zero_iff.1 ((hVMem v).1 m).2.2 _ m0
  have hZeroLocusMem : ∀ v ∈ V.Ω, V'.x v ∈ zeroLocus ℂ (vanishingIdeal ℂ (V'.x '' {v ∈ V.Ω | G.point2 v ∈ W})) → G.point2 v ∈ W := fun v m h =>
    f2.ge ⟨((hVMem v).1 m).2.1, fun f u => by
      obtain ⟨k, F, b, -, rfl⟩ := f1 u
      have e : ∀ v, aeval (V'.x v) (rename .inr F) = (Θ (G.point2 v) c₀)⁻¹ ^ k * eval (Θ (G.point2 v)) F := fun v =>
        (PureShimura2.G.eval_rename2 _ _ F).trans ((congrArg (eval · F) (PureShimura2.G.eq_of_close _ _ _)).trans (PureShimura2.G.hom b _ _))
      exact (mul_eq_zero.1 ((e v).symm.trans (h _ (Set.forall_mem_image.2 fun v' m' => (e v').trans
        (mul_eq_zero_of_right _ ((f2.le m'.2).2 _ u)))))).resolve_left (pow_ne_zero _ (inv_ne_zero (nz v m)))⟩
  have hZeroLocusSub : zeroLocus ℂ (vanishingIdeal ℂ (V'.x '' {v ∈ V.Ω | G.point2 v ∈ W})) ⊆ V'.x '' V.Ω := fun z h => by
    obtain ⟨v, m, e⟩ := hP.le (show z ∘ .inl ∈ _ from fun p u => (aeval_rename _ _ _).symm.trans (h _
      (Set.forall_mem_image.2 fun v' m' => (aeval_rename _ _ _).trans (hP.ge ⟨_, m'.1, rfl⟩ p u))))
    refine ⟨v, m, funext fun o => o.rec (congrFun e) fun k => ?_⟩
    simpa [V', e1, e, sub_eq_zero] using h (.X (.inl (.inl (some k.1))) * .X (.inl (.inr (some k.2))) - .X (.inr k))
      (Set.forall_mem_image.2 fun _ _ => by simp [V', e1])
  obtain ⟨i, t1, t2, R, hRDeg, hR⟩ := FunctionalTranscendence.exists_coordinate_projection_on_chart a.G.f.hAdjointPairs a.G.f.hAnticommutators a.G.f.hFieldInput FunctionalTranscendence.binary_field_input2 hModel18 hW hW' m0
    ⟨hy1, (hMemProd _).2 ⟨⟨x1.1, Finset.prod_ne_zero_iff.2 fun k => (s1 k).1⟩, hFrame⟩⟩ ny
  generalize Siegel2.F.dim (B.X r) (coordForm Θ) W = d at i t1 t2 R hRDeg hR ⊢
  have hCoordInterp : ∀ o, isAlgebraicOver {v ∈ V.Ω | G.point2 v ∈ W} (fun v => embed2 Θ c₀ (G.point2 v) ∘ i) (V'.x · o) := by
    have t := fun k φ (e : ∀ v ∈ V.Ω, embed2 Θ c₀ (G.point2 v) k = φ v) => (show isAlgebraicOver {v ∈ V.Ω | G.point2 v ∈ W} (fun v => embed2 Θ c₀ (G.point2 v) ∘ i) φ from
      (t2 (some k)).imp fun _ h => ⟨h.1, fun v m => e v m.1 ▸ h.2 _ ⟨m.2, ((hVMem v).1 m.1).2⟩⟩)
    simp only [V', hx]
    subst hEvalAeval
    rintro ((o | o) | k)
    exacts [algebraic_quotient_coord (θ := fun v => MixedShimura2.co M (G.point2 v).1) ((s1 _).2 n0.1) (fun k => t (k, c₀.2) _ fun v m =>
      mul_div_mul_right _ _ (right_ne_zero_of_mul (nz v m))) (fun v m => ((hMemProd _).1 ((hVMem v).1 m.1).2).1.2) o,
      algebraic_quotient_coord (θ := fun v => θ (G.point2 v).2) hIterates (fun k => t (c₀.1, k) _ fun v m => mul_div_mul_left _ _ (left_ne_zero_of_mul (nz v m)))
        (fun v m => ((hMemProd _).1 ((hVMem v).1 m.1).2).2.2) o, t k _ fun _ _ => rfl]
  obtain ⟨approxData, σ, b⟩ := FunctionalTranscendence.exists_analytic_section_of_projection FunctionalTranscendence.common_relation_divisibility FunctionalTranscendence.paired_row_product2 FunctionalTranscendence.integral_scaling_height V' hZeroLocusSub (.inr ∘ i) (fun R h => t1 R fun z u => by
    obtain ⟨v, m, rfl⟩ := exists_chart_point_of_mem G u.2.1
    exact h (V'.x v) fun p q => q _ ⟨v, ⟨(hVMem v).2 ⟨m, u.2⟩, u.1⟩, rfl⟩) fun o => (hCoordInterp o).imp fun _ h => ⟨h.1, fun z u => by
      obtain ⟨v, m, rfl⟩ := hZeroLocusSub u
      exact h.2 v ⟨m, hZeroLocusMem v m u⟩⟩
  obtain ⟨ρ, hRhoPos, b⟩ := Metric.eventually_nhds_iff_ball.1 b
  have hBallMem := fun w u => (hVMem _).1 (b w u).2.1
  have hBallProp := fun w u => hZeroLocusMem _ (b w u).2.1 (b w u).2.2.1
  have tr := fun p : MixedShimura2.degree_closure_realization g r M × B.D.level2 M => ((trace_mul_neg g r B).1 p.1 (MixedShimura2.fixes_low_of_mem_level_group a.l p.1.2) p.2 (roundedWeight_le_scaled x.lv _ h3 p.2.2)).elim
    fun _ h => (h.2.2.2 l).imp fun _ h => h.2.2.2 y left_combined_of_linear_input
  obtain ⟨_, ⟨p, rfl⟩, c⟩ := exists_singleton_norm_lower_bound g r B _ (ball approxData ρ) (fun w => G.point2 (σ w)) (Set.range fun p : MixedShimura2.degree_closure_realization g r M × B.D.level2 M =>
    modularAction p.1.1 p.2.1 '' pairedLocus l y) isOpen_ball ((convex_ball _ _).isConnected ⟨_, mem_ball_self hRhoPos⟩)
    (fun w u => (analyticAt_chart_coords G (hBallMem w u).1).comp (b w u).1) (Set.image_subset_iff.2 fun w u => (hBallMem w u).2.1) (Set.countable_range _)
    (Set.forall_mem_range.2 fun p => (tr p).imp fun _ h => ⟨_, h.1, h.2.2.1⟩) ⟨approxData, mem_ball_self hRhoPos, mem_of_superset (ball_mem_nhds _ hRhoPos)
      fun w u => (cast_val_of_dvd (hBallProp w u)).elim fun γ ⟨c1, δ, c2, z, finiteness_branch_of_auxiliary_results, hEq⟩ => ⟨_, ⟨(⟨γ, c1⟩, ⟨δ, c2⟩), rfl⟩, z, finiteness_branch_of_auxiliary_results, hEq.symm⟩⟩
  obtain ⟨l', c1, -, c2, finiteness_branch_of_auxiliary_results, -⟩ := tr p
  obtain ⟨w, hwBall, hwMem⟩ := _root_.mem_closure_iff.1 (PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.mem_closure_eval_ne_zero hRDeg approxData) _ isOpen_ball (mem_ball_self hRhoPos)
  refine ⟨l', _, c1, finiteness_branch_of_auxiliary_results, c2.ge.trans (Set.image_subset_iff.2 fun z u => ⟨_, p.1.2, _, p.2.2, z, u, rfl⟩), i, fun τ => σ (w + τ),
    AnalyticAt.comp_of_eq (f := (w + ·)) (b w hwBall).1 (analyticAt_const.add analyticAt_id) (add_zero w), ?_⟩
  simp only [add_zero]
  exact ⟨fun k => hwMem ((congrArg (eval · R) (b w hwBall).2.2.2.symm).trans (hR _ ⟨hBallProp w hwBall, (hBallMem w hwBall).2⟩ k)),
    (((continuous_const.add continuous_id).tendsto' _ _ (add_zero w)).eventually (isOpen_ball.mem_nhds hwBall)).mono fun τ u =>
      ⟨⟨(hBallMem _ u).1, hBallProp _ u, c2.le (c ⟨_, u, rfl⟩)⟩, fun k => (congrFun (b _ u).2.2.2 k).trans
        (congrArg (· + τ k) (congrFun (b w hwBall).2.2.2 k).symm)⟩⟩
end MixedShimura3.G
