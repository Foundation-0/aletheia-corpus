/- Reading edition
Sets up uniformization data for weakly special loci, including stabilizer subgroups,
invariance of the domain under the arithmetic action, and analytic lifts. These yield
uniformizing structures for level-M stabilizers of special loci.
-/

import P.Shimura.E.ExponentialGrowthAlgebras
import P.Shimura.T.TranslationBoundLocalCharts
import P.Shimura.M.ModularActionOrbitBasics
import P.PureShimura.T.ThetaCoordinateDominanceBounds

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.LocalUniformization
open Matrix Complex PureShimura2 Filter Topology MixedDatum MixedShimura3.L
open Siegel2 (CoordinateFamily NonzeroScalarProportional)
open Siegel2.AnalyticUniformization (sym upperTriangularCoords symLinear sym_unsym_of_transpose_eq unsym_sym)
variable {g r M : ℕ} {B : MixedDatum g} {x z : B.P r} {l : B.L r} {γ : Siegel2.SubFamily (g + r)} {δ : IntGL B.D.n}

structure AnalyticUniformizationInputs : Prop where
  (hSum8 : Siegel2.AnalyticUniformization.ActionCocycleIdentities) (hLower8 : Siegel2.AnalyticUniformization.SchwarzPickUpperHalfPlane) (analyticLift : MixedShimura2.AnalyticUniformization.LiftGrowthBound) (hom_isSaturated_mono : MixedShimura2.AnalyticUniformization.ThetaChartExistence) (discBound : MixedShimura2.AnalyticUniformization.BoundedGrowthProperty) (hAdmissible42 : MixedShimura2.AnalyticUniformization.AdmissibleAlgebraExistence)
variable (M) in
structure LocalUniformizationData (W : Set (B.P r)) (G : FunctionalTranscendence.ActionDatum) (Φ : FunctionalTranscendence.Point3 G → B.P r) (π : FunctionalTranscendence.SubFamily G →* Siegel2.SubFamily (g + r) × IntGL B.D.n) : Prop where
  convex_on : Convex ℝ G.X
  im : Φ '' G.X = W ∧ W ⊆ B.X r
  mem_range_iff2 : ∀ h, h ∈ π.range ↔ (h.1 ∈ MixedShimura2.degree_closure_realization g r M ∧ h.2 ∈ B.D.level2 M) ∧ ∀ z ∈ B.X r, z ∈ W ↔ modularAction h.1 h.2 z ∈ W
  hAnalytic2 : ∀ v ∈ G.X, AnalyticAt ℂ (fun v => lexKey (Φ v)) v ∧ Function.Injective (fderiv ℂ (fun v => lexKey (Φ v)) v) ∧
    ∀ h, Φ (FunctionalTranscendence.act5 h v) = modularAction (π h).1 (π h).2 (Φ v)
  boundedCoannihilator : ∀ K ⊆ B.X r, IsCompact K → ∃ K' ⊆ G.X ∩ Φ ⁻¹' levelOrbit M K, IsCompact K' ∧ ∀ v ∈ G.X, ∀ γ ∈ MixedShimura2.degree_closure_realization g r M, ∀ δ ∈ B.D.level2 M,
    modularAction γ δ (Φ v) ∈ K → ∃ h, FunctionalTranscendence.act5 h v ∈ K'
theorem mem_domain_of_mem_leaf (h : z ∈ pairedLocus l x) : z ∈ B.X r := mem_domain_of_paired_point h.1.1 h.2.1
theorem continuousOn_coords (y : LieAndAnalyticInputs) : ContinuousOn lexKey (B.X r) := continuousOn_pi.2 (Sum.rec
  (fun i => (continuous_fst.matrix_elem i.1 i.2).continuousOn)
  fun i => continuousOn_pi.1 ((y.estimateData B.D).1.comp continuousOn_snd fun _ m => m.2) i)
theorem split (c : FunctionalTranscendence.ThetaCoordinateChange B.D) : ∃ (L₁ : _ →L[ℂ] Siegel2.AnalyticUniformization.Point3 (g + r)) (L₂ : _ →L[ℂ] Fin c.N → ℂ) (R : _ × _ →L[ℂ] _),
    ∀ z ∈ B.X r, L₁ (lexKey z) = upperTriangularCoords z.1 ∧ L₂ (lexKey z) = c.cd z.2 ∧ R (upperTriangularCoords z.1, c.cd z.2) = lexKey z := by
  obtain ⟨L, h⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  refine ⟨LinearMap.toContinuousLinearMap (LinearMap.funLeft ℂ ℂ fun p => Sum.inl p.1),
    LinearMap.toContinuousLinearMap (L ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr), LinearMap.toContinuousLinearMap (LinearMap.pi (Sum.elim
      (fun p : MixedShimura2.EuclideanPlane (g + r) => entryLinearMap ℂ ℂ p.1 p.2 ∘ₗ symLinear ∘ₗ .fst ℂ _ _) fun i => .proj i ∘ₗ c.B.mulVecLin ∘ₗ .snd ℂ _ _)),
    fun z m => ⟨rfl, (congrArg L (c.bij.2 _ m.2).2.2).symm.trans (LinearMap.congr_fun h _), funext (Sum.rec
      (fun p => congrFun (congrFun (sym_unsym_of_transpose_eq m.1.1) p.1) p.2) (congrFun (c.bij.2 _ m.2).2.2))⟩⟩
variable (a : OptimalSubvarietyInputs)
include a
theorem det_den_ne_zero_of_fixes_low_vectors (h : MixedShimura2.FixesLowVectors γ) {T : CoordinateFamily (g + r)} (m : T ∈ MixedShimura2.siegelBlockMatrices g r) : (Siegel2.den γ.1 T).det ≠ 0 := by
  obtain ⟨-, γ₀, -, -, e, -⟩ := (a.l.hOptimalInput g r).2.2.1 γ h
  rw [(a.l.hSymmetricInput g r).2.2.1 γ h, ← e]
  exact (((a.G.f.hLTwo g).2.1 γ₀).2 _ m.2).1
variable (y : LieAndAnalyticInputs)
include y
theorem action_mem_domain3 (h : γ ∈ MixedShimura2.degree_closure_realization g r M) (h' : δ ∈ B.D.level2 M) (m : z ∈ B.X r) : modularAction γ δ z ∈ B.X r :=
  ⟨MixedShimura2.arithmeticAction_mem_of_terms a.G a.l (MixedShimura2.fixes_low_of_mem_level_group a.l h) m.1, (((y.lv _ M).1 δ).1 h').1.2.le ⟨_, m.2, rfl⟩⟩
omit y in
theorem mem_image_action_iff (h : γ ∈ MixedShimura2.degree_closure_realization g r M) (m : z ∈ B.X r) : z ∈ modularAction γ δ '' pairedLocus l x ↔ modularAction γ⁻¹ δ⁻¹ z ∈ pairedLocus l x :=
  ⟨fun ⟨_, u, e⟩ => by rwa [← e, action_inv_cancel4 a (MixedShimura2.fixes_low_of_mem_level_group a.l h) _ (mem_domain_of_mem_leaf u)],
    fun u => ⟨_, u, by simpa only [inv_inv] using action_inv_cancel4 a (MixedShimura2.fixes_low_of_mem_level_group a.l (inv_mem h)) δ⁻¹ m⟩⟩
theorem exists_analytic_action_lift (j : Siegel2.AnalyticUniformization.ActionCocycleIdentities) (h : γ ∈ MixedShimura2.degree_closure_realization g r M) (h' : δ ∈ B.D.level2 M) : ∃ ψ : _ → MixedShimura2.EuclideanPlane (g + r) ⊕ Fin B.D.n → ℂ,
    ∀ z ∈ B.X r, AnalyticAt ℂ ψ (lexKey z) ∧ ψ (lexKey z) = lexKey (modularAction γ δ z) := by
  obtain ⟨c, -⟩ := y.chartBound_scale B.D
  obtain ⟨L₁, L₂, R, s⟩ := split (r := r) c
  refine ⟨fun u => R (Siegel2.AnalyticUniformization.act5 γ (L₁ u), c.cd (act2 δ (c.pt (L₂ u)))), fun z m => ⟨(R.analyticAt _).comp (.prod
    (((j _ _).2 γ ((sym_unsym_of_transpose_eq m.1.1).symm ▸ det_den_ne_zero_of_fixes_low_vectors a (MixedShimura2.fixes_low_of_mem_level_group a.l h) m.1)).1.comp_of_eq (L₁.analyticAt _) (s z m).1)
    ((c.holomorphic δ (((y.lv _ M).1 δ).1 h').1 _ (c.bij.2 _ m.2).1).comp_of_eq (L₂.analyticAt _) (s z m).2.1)), ?_⟩⟩
  simp only [(s z m).1, (s z m).2.1, (c.bij.2 _ m.2).2.1, Siegel2.AnalyticUniformization.act5, sym_unsym_of_transpose_eq m.1.1]
  exact (s _ (action_mem_domain3 a y h h' m)).2.2
variable (M) in
def diagonal_equalizer_stable (W : Set (B.P r)) : Subgroup (Siegel2.SubFamily (g + r) × IntGL B.D.n) where
  carrier := {h | (h.1 ∈ MixedShimura2.degree_closure_realization g r M ∧ h.2 ∈ B.D.level2 M) ∧ ∀ z ∈ B.X r, z ∈ W ↔ modularAction h.1 h.2 z ∈ W}
  one_mem' := ⟨⟨one_mem _, one_mem _⟩, fun z _ => (action_one2 z).symm.subst (motive := fun u => z ∈ W ↔ u ∈ W) .rfl⟩
  mul_mem' := fun u v => ⟨⟨mul_mem u.1.1 v.1.1, mul_mem u.1.2 v.1.2⟩, fun z m => ((v.2 z m).trans (u.2 _ (action_mem_domain3 a y v.1.1 v.1.2 m))).trans
    (by rw [← actOn_mul a (MixedShimura2.fixes_low_of_mem_level_group a.l v.1.1) (MixedShimura2.fixes_low_of_mem_level_group a.l u.1.1) _ _ m]; rfl)⟩
  inv_mem' := fun u => ⟨⟨inv_mem u.1.1, inv_mem u.1.2⟩, fun z m => ((u.2 _ (action_mem_domain3 a y (inv_mem u.1.1) (inv_mem u.1.2) m)).trans
    (by rw [← actOn_mul a (MixedShimura2.fixes_low_of_mem_level_group a.l (inv_mem u.1.1)) (MixedShimura2.fixes_low_of_mem_level_group a.l u.1.1) _ _ m, mul_inv_cancel, mul_inv_cancel, action_one2])).symm⟩
theorem interp (d : FormCharacterization) (t : frameTransportUnderBasisChange) (lc : LocalFinitenessOfTranslates) (j : Siegel2.AnalyticUniformization.ActionCocycleIdentities) (M0 : 0 < M) (hCubeMul : 3 ∣ M) (n : TorsionMatrixCompatibility l x) :
    ∃ G Φ π, LocalUniformizationData M (pairedLocus l x) G Φ π := by
  obtain ⟨m, ch, V₀, V, φ, -, A, -, s⟩ := exists_local_chart_with_linear_slices a y d (mem_domain_of_paired_point n.1.1 n.2.1)
  obtain ⟨W, w, k, e⟩ := s l n
  obtain ⟨Ω, Φ, hOmegaSpec, hPhiSpec, hPhiRegular, hPhiInjective, hPhiImageEq, hChartRelation, hChartBound, b, hbSpec⟩ := A.chart2 w k
  rw [← e] at hPhiImageEq
  obtain ⟨ψ, p⟩ := A.exists_representing_function
  obtain ⟨L, hL⟩ := (Fintype.linearCombination ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun u e => hChartBound 0 hPhiRegular
    (((has_deriv_at_analytic_comp_zero (hChartRelation 0 hPhiRegular) (joinedRays 0 u) (by simp)).unique ((hasDerivAt_const 0 (lexKey x)).congr_of_eventuallyEq (.of_forall fun q =>
      congrArg lexKey ((hbSpec _ x A.mem).2 (A.zero.trans (show Fintype.linearCombination ℂ b _ = 0 by simp [e]).symm)).2))).trans
        (map_zero _).symm))
  have hPhiMem : ∀ v ∈ Ω, Φ v ∈ pairedLocus l x := fun v m => hPhiImageEq.le ⟨v, m, rfl⟩
  have hLeftInverseOn : ∀ v ∈ Ω, L (ψ (lexKey (Φ v))) = v := fun v m => by
    rw [(p _ (mem_domain_of_mem_leaf (hPhiMem v m))).2, (hbSpec v _ (mem_domain_of_mem_leaf (hPhiMem v m))).1 ⟨m, rfl⟩]; exact LinearMap.congr_fun hL v
  have hInverseMemAndEq : ∀ z ∈ pairedLocus l x, L (ψ (lexKey z)) ∈ Ω ∧ Φ (L (ψ (lexKey z))) = z := fun z m => by
    obtain ⟨v, m', rfl⟩ := hPhiImageEq.ge m
    rw [hLeftInverseOn v m']; exact ⟨m', rfl⟩
  have hChartPointSpec := fun (h : diagonal_equalizer_stable M a y (pairedLocus l x)) v m => hInverseMemAndEq _ ((h.2.2 _ (mem_domain_of_mem_leaf (hPhiMem v m))).1 (hPhiMem v m))
  have hAnalytic2 : ∀ γ ∈ MixedShimura2.degree_closure_realization g r M, ∀ δ ∈ B.D.level2 M, ∃ ρ : _ → Fin (hFinMod l x) → ℂ, ∀ z ∈ B.X r, AnalyticAt ℂ ρ (lexKey z) ∧
      ρ (lexKey z) = L (ψ (lexKey (modularAction γ δ z))) := fun γ u δ v =>
    let ⟨ρ, h⟩ := exists_analytic_action_lift a y j u v
    ⟨fun q => L (ψ (ρ q)), fun z m => ⟨((LinearMap.toContinuousLinearMap L).analyticAt _).comp
      ((p _ (action_mem_domain3 a y u v m)).1.comp_of_eq (h z m).1 (h z m).2), congrArg (L ∘ ψ) (h z m).2⟩⟩
  let G : FunctionalTranscendence.ActionDatum := ⟨_, Empty, diagonal_equalizer_stable M a y (pairedLocus l x), Ω, fun h v => L (ψ (lexKey (modularAction h.1.1 h.1.2 (Φ v)))), 1, 1, 1, 1, hOmegaSpec, fun v m =>
    ⟨(congrArg (L ∘ ψ ∘ lexKey) (action_one2 _)).trans (hLeftInverseOn v m), fun h => ⟨(hChartPointSpec h v m).1,
      let ⟨ρ, k⟩ := hAnalytic2 _ h.2.1.1 _ h.2.1.2
      ((k _ (mem_domain_of_mem_leaf (hPhiMem v m))).1.comp (f := fun v => lexKey (Φ v)) (hChartRelation v m)).congr ((hOmegaSpec.eventually_mem m).mono fun v m =>
        (k _ (mem_domain_of_mem_leaf (hPhiMem v m))).2), fun h' => by
      rw [(hChartPointSpec h v m).2, ← actOn_mul a (MixedShimura2.fixes_low_of_mem_level_group a.l h.2.1.1) (MixedShimura2.fixes_low_of_mem_level_group a.l h'.2.1.1) _ _ (mem_domain_of_mem_leaf (hPhiMem v m))]; rfl⟩⟩,
    one_mul _, one_mul _⟩
  refine ⟨G, Φ, Subgroup.subtype _, hPhiSpec, ⟨hPhiImageEq, fun _ => mem_domain_of_mem_leaf⟩, Subgroup.ext_iff.1 (Subgroup.range_subtype _), fun v m => ⟨hChartRelation v m, hChartBound v m, fun h =>
    (congrArg Φ (FunctionalTranscendence.act_of_mem (g := G) h m)).trans (hChartPointSpec h v m).2⟩, fun K s k => ?_⟩
  have f := (lc g r B M l x M0 n K s k).1
  choose! β u δ v e using fun Z (h : Z ∈ {Z | (∃ γ ∈ MixedShimura2.degree_closure_realization g r M, ∃ δ ∈ B.D.level2 M, Z = modularAction γ δ '' pairedLocus l x) ∧ (Z ∩ K).Nonempty}) => h.1
  have hMemIff := fun Z h z m => (Set.ext_iff.1 (e Z h) z).trans (mem_image_action_iff a (u Z h) m)
  refine ⟨⋃ Z ∈ _, (fun z => L (ψ (lexKey (modularAction (β Z)⁻¹ (δ Z)⁻¹ z)))) '' (Z ∩ K), Set.iUnion₂_subset fun Z h => Set.image_subset_iff.2
    fun z m => ?_, f.isCompact_biUnion fun Z h => IsCompact.image_of_continuousOn ?_ ?_, fun w m γ' u' δ' v' q => ?_⟩
  · have := hInverseMemAndEq _ ((hMemIff Z h z (s m.2)).1 m.1)
    exact ⟨this.1, _, inv_mem (u Z h), _, inv_mem (v Z h), z, m.2, this.2⟩
  · obtain ⟨η, -, -, -, t⟩ := (t g r B).1 _ (MixedShimura2.fixes_low_of_mem_level_group a.l (u Z h)) _ (roundedWeight_le_scaled y.lv _ hCubeMul (v Z h))
    obtain ⟨l', -, -, -, t⟩ := t l
    rw [e Z h, (t x n).2.2.1]
    exact k.of_isClosed_subset (lc g r B M l' _ M0 (t x n).1 K s k).2 Set.inter_subset_right
  · obtain ⟨ρ, k⟩ := hAnalytic2 _ (inv_mem (u Z h)) _ (inv_mem (v Z h))
    exact ContinuousOn.congr (f := fun z => ρ (lexKey z)) (fun z m => (k z (s m.2)).1.continuousAt.comp_continuousWithinAt
      ((continuousOn_coords y z (s m.2)).mono fun _ m => s m.2)) fun z m => (k z (s m.2)).2.symm
  · have h : modularAction γ' δ' '' pairedLocus l x ∈ {Z | (∃ γ ∈ MixedShimura2.degree_closure_realization g r M, ∃ δ ∈ B.D.level2 M, Z = modularAction γ δ '' pairedLocus l x) ∧ (Z ∩ K).Nonempty} :=
      ⟨⟨γ', u', δ', v', rfl⟩, _, ⟨_, hPhiMem w m, rfl⟩, q⟩
    have mu := fun z m => actOn_mul a (MixedShimura2.fixes_low_of_mem_level_group a.l u') (MixedShimura2.fixes_low_of_mem_level_group a.l (inv_mem (u _ h))) δ' (δ (modularAction γ' δ' '' pairedLocus l x))⁻¹ (x := z) m
    refine ⟨⟨(_, _), ⟨mul_mem (inv_mem (u _ h)) u', mul_mem (inv_mem (v _ h)) v'⟩, fun z m => ?_⟩,
      Set.mem_biUnion h ⟨_, ⟨⟨_, hPhiMem w m, rfl⟩, q⟩, by rw [FunctionalTranscendence.act_of_mem (g := G) _ m]; simp only [G, mu _ (mem_domain_of_mem_leaf (hPhiMem w m))]⟩⟩
    rw [mu z m, ← hMemIff _ h _ (action_mem_domain3 a y u' v' m), mem_image_action_iff a u' (action_mem_domain3 a y u' v' m), action_inv_cancel4 a (MixedShimura2.fixes_low_of_mem_level_group a.l u') _ m]
end MixedShimura3.LocalUniformization
