/- Reading edition
Studies products of theta coordinate maps on powers of a domain. It shows proportionality
of products splits into orbit relations and that special sets correspond to definable sets
in a larger product datum.
-/

import P.SpecialSubvarieties.P.PullbackOfClosedSetsAlongMaps
import P.SpecialSubvarieties.P.ProductEmbeddingProperties
import P.MixedShimura.P.ProductsStayInSiegelDomain
import P.PureShimura.A.AlgebraicDefiningIdealFacts

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.T
open MvPolynomial Filter Topology Set Function PureShimura2 PureShimura2.LinearGroup.isChartPlace MixedShimura3 MixedShimura3.MixedDatum MixedShimura3.T MixedShimura3.M PureShimuraBounds2.U
open Siegel2 (NonzeroScalarProportional CoordinateFamily)
open Siegel2.F (Closed2 coordForm IsZeroLocusCorrespondence embed2)
open MixedShimura2 (co siegelBlockMatrices FixesLowVectors ThetaFamilyStructure)
open MixedShimura3.LevelStructure4 (projectively_equivalent_symm projectively_equivalent_trans proportional_of_chart_eq ne_zero_of_proportional_right)

variable {g r j M M' : ℕ} {B : MixedDatum g} {B' : MixedDatum (g * j)} {e : Fin j × Fin B.D.n ≃ Fin B'.D.n} {κ κ' : Type} [Fintype κ] [Fintype κ']
  {θ : Vec2 B.D.n ℝ → κ → ℂ} {θ' : Vec2 B'.D.n ℝ → κ' → ℂ}
abbrev PointBox (B : MixedDatum g) (r j : ℕ) : Set (Fin j → B.P r) := univ.pi fun _ => B.X r
variable (M θ) in
abbrev tensorCoordinate2 (p : Fin j → B.P r) (c : Fin j → MixedShimura2.PreservesUpper g r M × κ) : ℂ := ∏ i, stateAt (co M) θ (p i) (c i)
theorem factor_proportional_of_product2 {A ι : Type} {φ : A → ι → ℂ} {p q : Fin j → A} {c : Fin j → ι} (n : ∏ i, φ (q i) (c i) ≠ 0)
    (h : NonzeroScalarProportional (fun c : Fin j → ι => ∏ i, φ (p i) (c i)) fun c => ∏ i, φ (q i) (c i)) (i) : NonzeroScalarProportional (φ (p i)) (φ (q i)) :=
  have n' := ne_zero_of_proportional_right h n
  proportional_of_chart_eq (Finset.prod_ne_zero_iff.1 n' i (Finset.mem_univ i)) (Finset.prod_ne_zero_iff.1 n i (Finset.mem_univ i)) (funext fun t =>
    (tensorPow_ratio_update n' i t).symm.trans ((MixedShimura2.C.ratio_eq_of_proportional h c _).symm.trans (tensorPow_ratio_update n i t)))
theorem continuous_productMap2 : Continuous (shiftedVertexProduct (r := r) e) := by
  have u : Continuous fun (p : Fin j → B.P r) i => (p i).1 := continuous_pi fun i => (continuous_apply i).fst
  have v : Continuous fun p : Fin j → B.P r => PureShimuraBounds2.U.shiftedVertexProduct e fun i => (p i).2 :=
    continuous_pi fun t => (continuous_apply (e.symm t).2).comp (continuous_apply (e.symm t).1).snd
  exact ((continuous_productEmbed j).comp u).prodMk v
variable (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (scale2 : PureShimuraBounds2.U.PowerOfTwoConstraints e) (L : RationalPeriodMap B r M θ) (L' : RationalPeriodMap B' (r * j) M' θ') {p q : Fin j → B.P r}
include L in
theorem exists_importedModel_pow : ∃ 𝒯, Siegel2.F.ImportedModel (PointBox B r j) (tensorCoordinate2 M θ) 𝒯 :=
  PeriodDomainPowers.exists_imported_model_tensor_power L.mod.choose_spec (Y := PointBox B r j) (π := id) (fun _ u i => u i trivial) fun p u => ⟨p, fun i _ => u i, rfl⟩
include L in
theorem product_proportional_iff_orbit (u : p ∈ PointBox B r j) (v : q ∈ PointBox B r j) : NonzeroScalarProportional (tensorCoordinate2 M θ p) (tensorCoordinate2 M θ q) ↔ ∀ i, q i ∈ levelOrbit M {p i} := by
  refine ⟨fun h i => ?_, fun h => PeriodDomainPowers.proportional_prod (u := fun i => stateAt (co M) θ (p i)) (v := fun i => stateAt (co M) θ (q i)) fun i =>
    (L.sep _ (u i trivial) _ (v i trivial)).2 (h i)⟩
  obtain ⟨c, n⟩ := ne_iff.1 ((exists_importedModel_pow L).choose_spec.ne q v)
  exact (L.sep _ (u i trivial) _ (v i trivial)).1 (factor_proportional_of_product2 n h i)
include a
include scale2 in
theorem mem_hom_iff_intertwines : MapsTo (shiftedVertexProduct e) (PointBox B r j) (B'.X (r * j)) :=
  fun _ u => ⟨MixedShimura2.periodMatrix3.iterProduct_mem_domain j _ fun i => (u i trivial).1, (scale2.2.1 _).2 fun i => (u i trivial).2⟩
include x
theorem logDeriv2 {p q : B.P r} (u : p ∈ B.X r) : q ∈ levelOrbit M {p} → q ∈ B.X r := by
  rintro ⟨γ, v, δ, w, _, rfl, rfl⟩
  exact modularAction_mem a x (MixedShimura2.fixes_low_of_mem_level_group a.l v) w u
include L in
theorem e2 (W) : down2 e M W = saturation5 (PointBox B r j) (tensorCoordinate2 M θ) (shiftedVertexProduct e) W :=
  Set.ext fun q => ⟨fun ⟨p, u, v⟩ => have o : q ∈ PointBox B r j := fun i _ => logDeriv2 a x (u i).1 (u i).2
      ⟨o, p, fun i _ => (u i).1, (product_proportional_iff_orbit L (fun i _ => (u i).1) o).2 fun i => (u i).2, v⟩,
    fun ⟨o, p, u, v, w⟩ => ⟨p, fun i => ⟨u i trivial, (product_proportional_iff_orbit L u o).1 v i⟩, w⟩⟩
include L in
theorem boundedCoannihilator (u : p ∈ PointBox B r j) {c} (n : tensorCoordinate2 M θ p c ≠ 0) : ∃ K ⊆ PointBox B r j, IsCompact K ∧ ∀ᶠ u in 𝓝 (embed2 (tensorCoordinate2 M θ) c p),
    ∀ z ∈ PointBox B r j, tensorCoordinate2 M θ z c ≠ 0 → embed2 (tensorCoordinate2 M θ) c z = u → ∃ q ∈ K, NonzeroScalarProportional (tensorCoordinate2 M θ q) (tensorCoordinate2 M θ z) := by
  obtain ⟨m0, base_ad_cube_mul_vec, ⟨_, _, hProp⟩, _, b⟩ := L.level2
  have hAux := a.b.hMLeB2 g r M _ _ hProp
  choose K k1_2 k2 hLower8 using fun i => MixedShimura3.LevelStructure4.boundedCoannihilator x hAux b m0 base_ad_cube_mul_vec (u i trivial) (Finset.prod_ne_zero_iff.1 n i (Finset.mem_univ i))
  refine ⟨univ.pi K, pi_mono fun i _ => k1_2 i, isCompact_univ_pi k2, (eventually_all.2 fun i =>
    ((continuous_pi fun t => continuous_apply (update c i t)).tendsto' _ _ (funext (tensorPow_ratio_update n i))).eventually (hLower8 i)).mono ?_⟩
  rintro _ y z v w rfl
  choose q cartanForm_map_one _ complement_mul_add using fun i => exists_mutual_orbit_mem a (k1_2 i) (y i _ (v i trivial) (Finset.prod_ne_zero_iff.1 w i (Finset.mem_univ i))
    (funext (tensorPow_ratio_update w i)).symm)
  exact ⟨q, fun i _ => cartanForm_map_one i, (product_proportional_iff_orbit L (fun i _ => k1_2 i (cartanForm_map_one i)) v).2 complement_mul_add⟩
include scale2 L'
theorem upMap_image_shiftedVertexProduct {Z} (s : Z ⊆ PointBox B r j) : levelOrbit M' (shiftedVertexProduct e '' Z) = up (B'.X _) (stateAt (co M') θ') (shiftedVertexProduct e) Z :=
  Set.ext fun w => ⟨fun ⟨γ, u, δ, v, _, ⟨p, m, y⟩, z⟩ => have o : w ∈ levelOrbit M' {shiftedVertexProduct e p} := ⟨γ, u, δ, v, _, y.symm, z⟩
      have t := mem_hom_iff_intertwines a scale2 (s m)
      ⟨logDeriv2 a x t o, p, m, (L'.sep _ t _ (logDeriv2 a x t o)).2 o⟩,
    fun ⟨u, p, m, v⟩ => orbit_hull_mono (singleton_subset_iff.2 (mem_image_of_mem _ m)) ((L'.sep _ (mem_hom_iff_intertwines a scale2 (s m)) _ u).1 v)⟩
theorem valClosure (l1 : SpecialSubvarietyAxioms) (scaledBoxBudget : BlockDiagonalCompat) : Closed2 (B'.X _) (coordForm (stateAt (co M') θ')) (up (B'.X _) (stateAt (co M') θ') (shiftedVertexProduct e) (PointBox B r j)) := by
  obtain ⟨-, hProp2, ⟨k, hk⟩, -⟩ := scaledBoxBudget g r j B B' e scale2
  refine closed_iff2.2 ⟨fun _ u => u.1, fun w u n => by_contra fun z => ?_⟩
  obtain ⟨_, -, p, m, -⟩ : (up (B'.X _) (stateAt (co M') θ') (shiftedVertexProduct e) (PointBox B r j)).Nonempty := by_contra fun y =>
    z ⟨0, 1, isHomogeneous_one _ _, fun q v => (y ⟨q, v⟩).elim, (map_one _).trans_ne one_ne_zero⟩
  obtain ⟨o, v⟩ := ((l1 _ _ B').2 k _).1 ((hk _).2 ⟨mem_hom_iff_intertwines a scale2 m, p, rfl⟩)
  have := (L'.alg k _ o).1.1
  rw [show pairedLocus k (shiftedVertexProduct e p) = shiftedVertexProduct e '' PointBox B r j from Set.ext fun t => ((v t).trans (hk t)).trans
    ⟨fun ⟨s, q, y⟩ => ⟨q, fun i _ => (hProp2 q).1 (y ▸ s) i, y⟩, fun ⟨q, s, y⟩ => ⟨y ▸ mem_hom_iff_intertwines a scale2 s, q, y⟩⟩, upMap_image_shiftedVertexProduct a x scale2 L' subset_rfl] at this
  exact z ((closed_iff2.1 this).2 w u n)
include L
theorem exists_homogeneous_eval_tensor (coordWeight : M ∣ M') (u : p ∈ PointBox B r j) : ∃ (m : ℕ) (μ : (Fin j → B.P r) → ℂ), μ p ≠ 0 ∧ ∀ i, ∃ Q : MvPolynomial _ ℂ,
    Q.IsHomogeneous m ∧ ∀ q ∈ PointBox B r j, eval (stateAt (co M') θ' (shiftedVertexProduct e q)) Q = μ q * tensorCoordinate2 M θ q i := by
  have wronskianProductTerm := MixedShimura2.periodMatrix3.product_structure_proof a.b.hB1
  obtain ⟨-, base_ad_cube_mul_vec, -, _, b⟩ := L.level2
  obtain ⟨m0', -, ⟨_, _, hLevelMem2⟩, _, b'⟩ := L'.level2
  obtain ⟨ι, hι⟩ := (wronskianProductTerm g r j M).2 M' m0' coordWeight
  choose μ n q hq using exists_coord_scaling a wronskianProductTerm m0' (dvd_trans (by norm_num) hLevelMem2.grading_rep.2.1) j (fun i => (p i).1) fun i => (u i trivial).1
  choose c₀ n₀ using fun i => ne_iff.1 (b.model.ne _ (u i trivial).2)
  obtain ⟨⟨i₁, i₂⟩, n₁⟩ := ne_iff.1 (L'.mod.choose_spec.ne _ (mem_hom_iff_intertwines a scale2 u))
  obtain ⟨l, -, hFull⟩ := b.full
  obtain ⟨_ | l', relativeMass, hSmulAux⟩ := b'.full
  · exact absurd relativeMass (lt_irrefl _)
  refine ⟨j + l, fun t => θ' (shiftedVertexProduct e t).2 i₂ ^ j * co M' (shiftedVertexProduct e t).1 i₁ ^ l * ∏ i, μ i (fun i => (t i).1) * θ (t i).2 (c₀ i) ^ l',
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (right_ne_zero_of_mul n₁)) (pow_ne_zero _ (left_ne_zero_of_mul n₁)))
      (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (n i) (pow_ne_zero _ (n₀ i))), fun c => ?_⟩
  obtain ⟨F, f1, f2⟩ := (shiftedVertexProduct_multiplicative x base_ad_cube_mul_vec j _ e scale2).1 _ (fun i y => θ y (c₀ i) ^ l' * θ y (c i).2) fun i => (hFull (l' + 1) _).2
    ⟨_, (isHomogeneous_X_pow (c₀ i) l').mul (isHomogeneous_X ℂ (c i).2), fun _ _ => by simp⟩
  obtain ⟨R, r1, r2⟩ := (hSmulAux l F).1 ⟨f1.1, fun γ v => mul_comm l _ ▸ f1.2 γ (roundedWeight_le_scaled x.lv _ coordWeight v)⟩
  obtain ⟨G, g1, g2⟩ := exists_homogeneous_product_eval_sum {()} (fun _ => ∏ i, .X (q i (ι (c i).1))) (fun _ => R) (m := j) (fun _ _ => ⟨by
    simpa using IsHomogeneous.prod Finset.univ (fun i => .X (q i (ι (c i).1))) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _, r1⟩) i₁ i₂
  refine ⟨G, g1, fun t v => (g2 _ _).trans ((congrArg _ ?_).trans (mul_assoc _ _ _).symm)⟩
  rw [Finset.sum_singleton, map_prod, ← r2 _ (mem_hom_iff_intertwines a scale2 v).2, show F (shiftedVertexProduct e t).2 = _ from f2 fun i => (t i).2, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [eval_X, show co M' (shiftedVertexProduct e t).1 _ = _ from hq i _ (fun i => (t i).1) fun i => (v i trivial).1, ← hι, MixedDatum.stateAt]; ring
theorem fin {W} (c : Closed2 (B'.X _) (coordForm (stateAt (co M') θ')) W) : ∃ 𝒞 : Set (Set (B'.P (r * j))), 𝒞.Finite ∧
    (∀ Y ∈ 𝒞, Closed2 (B'.X _) (coordForm (stateAt (co M') θ')) Y ∧ Siegel2.F.dim (B'.X _) (coordForm (stateAt (co M') θ')) Y = Siegel2.F.dim (B'.X _) (coordForm (stateAt (co M') θ')) W) ∧
      ∀ q ∈ PointBox B r j, q ∈ saturation5 (PointBox B r j) (tensorCoordinate2 M θ) (shiftedVertexProduct e) W ↔ shiftedVertexProduct e q ∈ ⋃₀ 𝒞 := by
  have wronskianProductTerm := MixedShimura2.periodMatrix3.product_structure_proof a.b.hB1
  have base_ad_cube_mul_vec := L.level2.2.1
  obtain ⟨m0', -, ⟨_, _, hLevelMem2⟩, _, b'⟩ := L'.level2
  have mb' := a.b.hMLeB2 _ (r * j) M' _ _ hLevelMem2
  have s := (closed_iff2.1 c).1
  refine ⟨{Y | (∃ γ, FixesLowVectors γ ∧ ∃ δ ∈ B'.D.level2 1, Y = modularAction γ δ '' W) ∧ ∀ q ∈ PointBox B r j, shiftedVertexProduct e q ∈ Y → q ∈ saturation5 (PointBox B r j) (tensorCoordinate2 M θ) (shiftedVertexProduct e) W},
    (finite_modularAction_images a m0' x mb' b' c).subset fun _ u => u.1, ?_, fun q u => ⟨fun ⟨_, p, v, w, m⟩ => ?_, fun ⟨Y, y, m⟩ => y.2 q u m⟩⟩
  · rintro _ ⟨⟨γ, u, δ, v, rfl⟩, -⟩
    obtain ⟨t1, -, -, -, t2⟩ := (a.G.f.hFixedTR _ _ _ _ (modularAction_graph_closed a x mb' b' u v)).2 W c
    rw [show modularAction γ δ '' W = Siegel2.F.relImage (fun p z => p ∈ B'.X _ ∧ z = modularAction γ δ p) W from Set.ext fun z => exists_congr fun p =>
      and_congr_right fun m => ⟨fun y => ⟨s m, y.symm⟩, fun y => y.2.symm⟩]
    exact ⟨t1, congrArg sSup t2⟩
  · choose γ g1 δ d1 y theta_mem_projective_cone y2 using (product_proportional_iff_orbit L v u).1 w
    have g2 := fun i => MixedShimura2.fixes_low_of_mem_level_group a.l (g1 i)
    obtain ⟨β, hScaledLe, hTagCapacity⟩ := exists_product_lowFixing a wronskianProductTerm j γ g2
    obtain ⟨η, h1, h2⟩ := (shiftedVertexProduct_multiplicative x base_ad_cube_mul_vec j _ e scale2).2 δ d1
    have norm_rat_matrix_action_le_sq : ∀ t ∈ PointBox B r j, modularAction β η (shiftedVertexProduct e t) = shiftedVertexProduct e fun i => modularAction (γ i) (δ i) (t i) := fun t o =>
      Prod.ext (hTagCapacity _ fun i => (o i trivial).1) (h2 fun i => (t i).2)
    refine ⟨_, ⟨⟨β, hScaledLe, η, roundedWeight_le_scaled x.lv _ (one_dvd _) h1, rfl⟩, fun t o ⟨z, hTrace, hTopGram⟩ => ?_⟩, _, m,
      (norm_rat_matrix_action_le_sq p v).trans (congrArg _ (funext fun i => by rw [y2 i, theta_mem_projective_cone i]; rfl))⟩
    have o' : (fun i => modularAction (γ i)⁻¹ (δ i)⁻¹ (t i)) ∈ PointBox B r j := fun i _ => modularAction_mem a x (MixedShimura2.fixes_low_inv a.l (g2 i)) (inv_mem (d1 i)) (o i trivial)
    refine ⟨o, _, o', projectively_equivalent_symm ((product_proportional_iff_orbit L o o').2 fun i => ⟨_, inv_mem (g1 i), _, inv_mem (d1 i), _, rfl, rfl⟩), ?_⟩
    rw [← action_inv_cancel4 a hScaledLe η (mem_hom_iff_intertwines a scale2 o'), norm_rat_matrix_action_le_sq _ o', show (fun i => modularAction (γ i) (δ i) _) = t from funext fun i => by
      simpa only [inv_inv] using action_inv_cancel4 a (MixedShimura2.fixes_low_inv a.l (g2 i)) (δ i)⁻¹ (o i trivial), ← hTopGram, action_inv_cancel4 a hScaledLe η (s hTrace)]
    exact hTrace
theorem intCast_mulVec_eq (l1 : SpecialSubvarietyAxioms) (scaledBoxBudget : BlockDiagonalCompat) (coordWeight : M ∣ M') : ApproximableFamily (PointBox B r j) (B'.X _) (tensorCoordinate2 M θ) (stateAt (co M') θ') (shiftedVertexProduct e) :=
  ⟨exists_importedModel_pow L, L'.mod, mem_hom_iff_intertwines a scale2, valClosure a x scale2 L' l1 scaledBoxBudget, fun _ => exists_homogeneous_eval_tensor a x scale2 L L' coordWeight, fun _ => fin a x scale2 L L',
    ⟨fun c => continuousOn_finsetProd _ fun i _ => (MixedShimura3.LevelStructure4.continuousOn_stateAt a x L.level2.2.2.2.choose_spec (c i)).comp
      (continuous_apply i).continuousOn fun _ u => u i trivial,
    fun c => (MixedShimura3.LevelStructure4.continuousOn_stateAt a x L'.level2.2.2.2.choose_spec c).comp continuous_productMap2.continuousOn (mem_hom_iff_intertwines a scale2)⟩, fun _ u _ => boundedCoannihilator a x L u⟩
omit scale2 L L'
theorem product_embedding_compat (l1 : SpecialSubvarietyAxioms) (scaledBoxBudget : BlockDiagonalCompat) : ProductClosedTransfer := by
  intro g r j B B' e scale2 M M' κ κ' _ _ θ θ' coordWeight L L'
  have h := intCast_mulVec_eq a x scale2 L L' l1 scaledBoxBudget coordWeight
  have down2 : PrimePowerOrbitLocalSpec := fun _ _ _ _ => Z.A.zeroLocus_subset_closure_nonvanishing
  refine ⟨fun Z c => ?_, fun W s o => ?_⟩
  · rw [upMap_image_shiftedVertexProduct a x scale2 L' (closed_iff2.1 c).1]
    exact h.closed_image_up c
  · rw [upMap_image_shiftedVertexProduct a x scale2 L' subset_rfl] at s
    rw [e2 a x L]
    exact ⟨h.subvariety_pullback a.G down2 o s, h.dim_pullback_eq a.G down2 o s⟩
end ShimuraComponentBounds.T
