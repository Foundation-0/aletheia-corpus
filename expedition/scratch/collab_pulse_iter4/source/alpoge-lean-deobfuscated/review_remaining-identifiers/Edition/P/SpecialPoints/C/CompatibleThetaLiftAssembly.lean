/- Reading edition
Proves bounded projective coordinates for monomials, small point transport, height
domination for scaled and translated families, and homogeneous coefficient preservation,
then combines these to assemble compatible lifts from normalized theta data.
-/

import P.SpecialPoints.S.SmallPointActionBoundedness
import P.SpecialPoints.P.ProjectiveClosureAndFixedPointCriteria
import P.SpecialPoints.I.IntegralityAndGrowthEstimates

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.HeightBound3
open PureShimura2 PureShimuraBounds2.K Matrix MvPolynomial Filter Topology
open Siegel2 (NonzeroScalarProportional)
open scaleFactor5 (HasBoundedDuplicationModel LocalAlgebraicChart ExpansionTermIndex translateFamily)
open scaleFactor5.ModularDescentOfCorrespondences (jetCorrespondence_congr jetCorrespondence_smul slash_eq_of_congruence)
open scaleFactor5.K (intSlash_eq_realSlash_cast slash_slash_eq_slash_mul slash_one_apply isGood_realMatrix_of_rational realAut_of_intAut)
variable {D : Datum2} {K : LocalAlgebraicChart D} {c : HasBoundedDuplicationModel D} {F : ℕ → ℕ} {k a r s w d M R B Z : ℕ} {u u' θ : Vec2 D.n ℝ → Fin r → ℂ} {β β' : SquareMatrix D.n ℚ}

theorem mem_roots_map_of_eval_eq_zero (p : 0 < a) (t : ℂ) : ∀ᶠ z in 𝓝 t, z ^ a = t ^ a → z = t := by
  have f : ({z | z ^ a = t ^ a} \ {t}).Finite :=
    (Polynomial.nthRoots a (t ^ a)).finite_toSet.subset fun z h => (Polynomial.mem_nthRoots p).2 h.1
  filter_upwards [f.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl] with z h e
  exact by_contra fun n => h ⟨e, n⟩
theorem binaryEncode (p : 0 < a) (x : Fin r → ℂ) : ‖x‖ ^ a ≤ ‖fun I : Fin a → Fin r => ∏ l, x (I l)‖ := by
  cases isEmpty_or_nonempty (Fin r)
  · rw [Subsingleton.elim x 0, norm_zero, zero_pow p.ne']; exact norm_nonneg _
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖x i‖
  refine (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) a).trans
    (le_of_eq_of_le ?_ (norm_le_pi_norm _ fun _ => i))
  simp
theorem weight_I2 (z : 2 ≤ Z) : flagWeightsSatisfy Z Complex.I :=
  ⟨.X ^ 2 + .C 1, (Polynomial.monic_X_pow_add_C _ two_ne_zero).ne_zero, Polynomial.natDegree_X_pow_add_C.trans_le z, fun i => by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, abs_le]; split_ifs <;> omega, by simp⟩
theorem bounded_proj_coords_monomials (z : ScaleAtLeast65536 Z) (l : a ≤ Z) {x : Fin r → ℂ} (h : HasBoundedProjectiveCoords Z x) : HasBoundedProjectiveCoords (A 1 Z) fun I : Fin a → Fin r => ∏ l, x (I l) := by
  obtain ⟨n, t, t0, h⟩ := h
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  refine ⟨fun e => Finset.prod_ne_zero_iff.2 (fun _ _ => n) (congrFun e fun _ => i), t ^ a, pow_ne_zero _ t0, fun I => ?_⟩
  have := AlgebraicHeight.bounded_prod3 (s := Finset.univ) (f := fun l => t * x (I l)) (by simpa using l) fun l _ => h _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact weight_mono4 this (AlgebraicHeight.iterate_le_A_one_of_large z)
theorem conj_proportional {x : Fin r → ℂ} {σ : ℂ ≃+* ℂ} (f : IsTrivialOn Z σ) (h : HasBoundedProjectiveCoords Z x) : NonzeroScalarProportional (σ ∘ x) x :=
  let ⟨t, t0, h⟩ := h.2
  ⟨σ t / t, div_ne_zero ((map_ne_zero σ).2 t0) t0, funext fun i => show x i = σ t / t * σ (x i) by
    rw [div_mul_eq_mul_div, ← map_mul, f _ (h i), mul_div_cancel_left₀ _ t0]⟩
theorem hbStep {σ : ℂ ≃+* ℂ} (z : ScaleAtLeast65536 Z) (l : r ≤ Z) (f : IsTrivialOn Z σ) (h : coeffBound2 Z fun p => ∃ y ∈ D.X, NonzeroScalarProportional (u y) p) : PreservesProjectiveImage σ u := fun y m =>
  have e := fun τ f => (everyAtom.exists_int_lift_of_reduction _ Z _ z ((Fintype.card_fin r).trans_le l) h).2.2 τ f _ ⟨y, m, 1, one_ne_zero, (one_smul _ _).symm⟩
  ⟨(e σ f).imp fun x ⟨a, t, t0, b⟩ => ⟨a, t⁻¹, inv_ne_zero t0, by rw [b, inv_smul_smul₀ t0]⟩,
    (e σ.symm fun v a => σ.symm_apply_eq.2 (f v a).symm).imp fun x ⟨a, t, t0, b⟩ => ⟨a, σ t, (map_ne_zero σ).2 t0,
      funext fun i => (σ.symm_apply_eq.1 (congrFun b i)).trans (map_mul σ _ _)⟩⟩
theorem den (h : ReducedFourVertexData Z β) (i j) : (β i j).den ∣ Z.factorial :=
  Nat.dvd_factorial (β i j).den_pos ((everyAtom.algebraic_height_properties Z _ (EqualityExpansion.height_bound_map (Rat.castHom ℂ) (h i j))).2.2.2.2.2.2 _ rfl).1
theorem small_point_map_of_rational (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (map_arithmeticAction2 : PureShimura2.F.LieDomainTransportByIsomorphism) (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity) {y} (z : ScaleAtLeast65536 Z) (n : D.n ≤ Z) (h : D.EquivariantBasisChanges D β) (q : ReducedFourVertexData Z β) (c : fiberTranslationCentralizer D Z y) :
    fiberTranslationCentralizer D (A 1 Z) (realMatrix β *ᵥ y) := by
  obtain ⟨-, -, a, b, -⟩ := map_arithmeticAction2 D D _ _ y h (L.compatible_of_admissible (overflow_le_bucket_capacity D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.mem_realSpan_top⟩).2.2.2.2.1)
  exact ⟨((frameworkInput D).2.1 _ (h.2.2.2 y c.1.1)).2 ((congrArg (D.hFinMod · _) b).trans (a.trans (((frameworkInput D).2.1 y c.1.1).1 c.1))),
    Morphism3.modularAction z n (fun x => EqualityExpansion.height_bound_map (Rat.castHom ℝ) (q x.1 x.2.1)) c.2⟩
theorem height_dominated_of_expansion (m : 3 ∣ M) (b : ExpansionTermIndex M k θ) : Db D k θ := ⟨b.2.1, fun j f h =>
  let ⟨_, p, e⟩ := b.2.2.2.2 j f (ModelValuationsAndHeights.K.homogeneous_of_dvd_level h m)
  (Morphism3.hb p).imp fun _ h y hy => (congrArg _ (e y hy)).trans_le (h _)⟩
theorem height_dominated_scaled_monomial (p : 0 < a) (h : Db D k u) : Db D (k * a * 1) (hVertical D a u) := ⟨mul_pos (mul_pos h.1 p) one_pos, fun j f m => by
  rw [mul_one, mul_assoc] at m
  obtain ⟨C, e⟩ := h.2 _ f m
  refine ⟨|C|, fun y hy => (e y hy).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (binaryEncode p _) j⟩
theorem translate_family_apply (y) : translateFamily D β k θ y = fun i => (D.idx5 ((realMatrix β).map Complex.ofReal) y ^ k)⁻¹ * θ (realMatrix β *ᵥ y) i :=
  funext fun _ => div_eq_inv_mul _ _
theorem totalVariationDistance (g : MonotoneWithAckermannLowerBound F) (t : FiniteFamilyFormExpansion F^[3]) (q : BoundedFormData F D R) (b : R ≤ B) (l : logT M B) {η : Vec2 D.n ℝ → Fin s → ℂ} (e : w = k * a)
    (z : w + s + 1 + r ^ a ≤ B) (bs : ExpansionTermIndex M w η) (v : Val F D B η) (coordForm : ∀ i, D.IsAutomorphicForm M k (u · i)) (complexDimension2 : Db D k u) (v' : Val F^[2] D B u) :
    HasScaledHomogeneousExpansion D (flagWeightsSatisfy (F^[27] B)) 1 η (hVertical D a u) := by
  subst e
  have f : F ≤ F^[3] := ground_iterate_mono_index g (j := 1) (by omega)
  refine (t D R (q.mono f le_rfl) B b M _ _ η 1 _ _ l (by simpa using z) (faithful_of_theta_system bs) (v.mono f le_rfl) (fun I => ?_)
    (height_dominated_scaled_monomial (Nat.pos_of_mul_pos_left bs.2.1) complexDimension2) fun B' b' y c => ?_).mono fun x h =>
      weight_mono4 h (congrFun (Function.iterate_mul F 3 9) B).ge
  · have := ModelValuationsAndHeights.K.homogeneous_prod2 Finset.univ (F := fun l y => u y (I l)) (a := fun _ => k) fun l _ => coordForm _
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm, ← mul_one (k * a)] at this
  have o : B ≤ F^[2] B' := le_trans b' (ground_iterate_mono_index g (j := 0) (by omega) B')
  exact (bounded_proj_coords_monomials (le_trans q.sd.1 (b.trans o)) (le_trans ((Nat.le_mul_of_pos_left a complexDimension2.1).trans (by omega)) o) (v' B' b' y c)).mono
    ((Morphism3.FirstAuxIndex g le_rfl).trans_eq (Function.iterate_succ_apply' F 2 B').symm)

section
variable (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (K) (h : D.EquivariantBasisChanges D β) (h' : D.EquivariantBasisChanges D β') (i : β * β' = 1) (a₁ : ∀ i j, (β i j).den ∣ d)
  (a₂ : ∀ i j, (β' i j).den ∣ d)
include cn hc ce K h h' i a₁ a₂
open PureShimura2.L PureShimura2.LinearGroup.SubmoduleModel in
theorem homogeneous_coeff_of_slash {f} (m : D.IsAutomorphicForm M k f) : D.IsAutomorphicForm (M * (d * d)) k (scaleFactor5.certificateBoxes D (realMatrix β) k f) := by
  refine ⟨scaleFactor5.K.slash_mem_growthFunctions cn hc ce K.toThetaCoordinateChange (isGood_realMatrix_of_rational h) m.1, fun γ g y hy => ?_⟩
  obtain ⟨δ, g', e⟩ := IndexBound.powAct h.2.2.1 ((Set.image_subset_iff.2 h.2.2.2).antisymm fun y m => ⟨_, h'.2.2.2 y m,
    show realMatrix β *ᵥ realMatrix β' *ᵥ y = y by rw [mulVec_mulVec, ← ratMatrixToReal_mul, i, realMatrix_one, one_mulVec]⟩) i (mul_eq_one_comm.1 i) a₁ a₂ g
  have : EntrywiseAnalyticAt.certificateBoxes D γ k (scaleFactor5.certificateBoxes D (realMatrix β) k f) y = scaleFactor5.certificateBoxes D (realMatrix β) k f y := by
    rw [intSlash_eq_realSlash_cast, slash_slash_eq_slash_mul cn _ (realAut_of_intAut cn g) hy, ← e, ← slash_slash_eq_slash_mul cn _ (isGood_realMatrix_of_rational h) hy, ← intSlash_eq_realSlash_cast]
    exact congrArg (· / _) (slash_eq_of_congruence cn m g' (h.2.2.2 y hy))
  exact ((div_eq_iff (pow_ne_zero k (EntrywiseAnalyticAt.P.finite_coord_valuations_below_one cn (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence g) hy).1)).1 this).trans (mul_comm _ _)
open PureShimura2.L PureShimura2.LinearGroup.SubmoduleModel in
theorem height_dominated_translate (lv : PureShimura2.F.CanonicalHeights2) (dg : HeightDominationExtension) (p : 0 < d) (m : Db D k θ) : Db D k (translateFamily D β k θ) := ⟨m.1, fun j f coordForm => by
  have i' := mul_eq_one_comm.1 i
  refine ((dg D k _ θ m).2 _ _ j _ (SubdataAndModularForms.J.grading_rep lv (by positivity)) (SubdataAndModularForms.J.mem_coeff_space_inf_level (homogeneous_coeff_of_slash K cn hc ce h' h i' a₂ a₁ coordForm))).imp fun C e y hy => ?_
  have e₁ : f y = scaleFactor5.certificateBoxes D (realMatrix β) (k * j) (scaleFactor5.certificateBoxes D (realMatrix β') (k * j) f) y := by
    rw [slash_slash_eq_slash_mul cn _ (isGood_realMatrix_of_rational h) hy, ← ratMatrixToReal_mul, i', realMatrix_one, slash_one_apply cn hy]
  refine le_of_eq_of_le (congrArg _ (e₁.trans (div_eq_inv_mul _ _))) ?_
  rw [show translateFamily D β k θ y = (D.idx5 ((realMatrix β).map Complex.ofReal) y ^ k)⁻¹ • θ (realMatrix β *ᵥ y) from translate_family_apply y, norm_smul, mul_pow, norm_mul, pow_mul, ← inv_pow, norm_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (e _ (h.2.2.2 y hy)) (by positivity)⟩
end

variable (hBlockEnd : scaleFactor5.ConjugationDataLaws)
include hBlockEnd
theorem eval_homogeneous_rel {t : ℂ} (h : K.IsComponentwiseRelated c k u (t • u)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous 1) (f : P.map (c.σ : ℂ →+* ℂ) = P) :
    K.J c k (fun y => eval (u y) P) (t • fun y => eval (u y) P) := by
  have := (hBlockEnd D K c).2.2.2.2.1 _ _ _ _ _ P h p
  rw [mul_one, f] at this
  exact jetCorrespondence_congr hBlockEnd this (fun _ _ => rfl) fun x _ => (Morphism3.hom p t (u x)).trans (by rw [pow_one]; rfl)
theorem exists_root_of_pow_eq (it : scaleFactor5.ChartAnalyticityLaws) {τ : ℂ} (p : 0 < a) (t0 : τ ≠ 0) (h : K.IsComponentwiseRelated c k u u') (n : u c.y' ≠ 0) (ho : ∀ i, D.IsHolomorphicAtIdentity (u · i))
    (v : K.IsComponentwiseRelated c (k * a) (hVertical D a u) (τ • hVertical D a u)) : ∃ t : ℂ, t ≠ 0 ∧ K.IsComponentwiseRelated c k u (t • u) := by
  obtain ⟨o, n⟩ := Function.ne_iff.1 n
  have m := c.ok.2.1
  have J := (hBlockEnd D K c).2.2.2.1
  have e : ∀ I, ∀ᶠ x in 𝓝[D.X] c.y', hVertical D a u' x I = τ * hVertical D a u x I := fun I => by
    have := (hBlockEnd D K c).2.2.2.2.1 _ k a u u' (∏ l, X (I l)) h (by
      simpa using IsHomogeneous.prod Finset.univ (fun l => X (I l)) (fun _ => 1) fun l _ => isHomogeneous_X ℂ _)
    simp only [map_prod, map_X, eval_X] at this
    exact ((J _ _ _ this).2.2.2.1 _).1 (v I)
  have hIterAux := ((it D _).2.1 _ m ((it D _).1.1 (ho o) _ m)).1
  have nz := Tendsto.eventually_ne hIterAux n
  have e0 : ∀ᶠ x in 𝓝[D.X] c.y', (u' x o / u x o) ^ a = τ := (e fun _ => o).mp (nz.mono fun x z w => by
    simp only [hVertical, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at w
    rw [div_pow, w, mul_div_cancel_right₀ _ (pow_ne_zero _ z)])
  have e1 := e0.self_of_nhdsWithin m
  have q : ∀ᶠ x in 𝓝[D.X] c.y', (u' x o / u x o) ^ a = (u' c.y' o / u c.y' o) ^ a → u' x o / u x o = u' c.y' o / u c.y' o :=
    Tendsto.eventually (((it D _).2.1 _ m (J _ _ _ (h o)).2.1).1.div hIterAux n) (mem_roots_map_of_eval_eq_zero p _)
  generalize u' c.y' o / u c.y' o = t at e1 q
  have t1 : t ≠ 0 := fun z => t0 (by rw [← e1, z, zero_pow p.ne'])
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one.2 p
  refine ⟨t, t1, fun i => ((J _ _ _ (h i)).2.2.2.1 _).2 ?_⟩
  filter_upwards [e (Fin.cons i fun _ => o), e0, nz, q] with x w w0 z q
  simp only [hVertical, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    (div_eq_iff z).1 (q (w0.trans e1.symm))] at w
  exact mul_right_cancel₀ (pow_ne_zero b (mul_ne_zero t1 z)) (w.trans (by rw [← e1]; show _ = t * u x i * _; ring))

theorem compatible_lifts_assembly (lv : PureShimura2.F.CanonicalHeights2) (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (map_arithmeticAction2 : PureShimura2.F.LieDomainTransportByIsomorphism) (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (haStep : EntrywiseAnalyticAt.automorphicFormsClosure) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility)
    (finiteIndex : HasLocalProductExpansion.ComponentBoundsTransfer) (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (el : scaleFactor5.SpecialPointStructure2) (it : scaleFactor5.ChartAnalyticityLaws) (logDetDefect : scaleFactor5.BoundedGenericLift2) (pf : scaleFactor5.ValuationLowerBound2) (one : CompatibleLiftAtFixedPoint) (dg : HeightDominationExtension) (bounded_contracting_stabilizers : BoundedContractingStabilizers (A 20))
    (g : MonotoneWithAckermannLowerBound F) (hIterate6 : FiniteFamilyFormExpansion F^[3]) (ac : BoundedThetaActionMatrices F) (co : ProjectiveThetaImageInvariance F) : CompatibleLiftsFromNormalizedTheta F := fun D R Q H K Y hY B hB N L σ f => by
  obtain ⟨s, e, hIterateAdd⟩ : ∃ s : Sc, (∀ j, s.affineLineGrading j = F^[j] B) ∧ ∀ i j, F^[i] (s.affineLineGrading j) = s.affineLineGrading (i + j) :=
    ⟨scaleOfGrowthBound g (le_trans Q.sd.1 hB), fun _ => rfl, fun i j => (Function.iterate_add_apply F i j B).symm⟩
  replace f : ∀ j ≤ 99 * 99, IsTrivialOn (s.affineLineGrading j) σ := fun j l z h =>
    f z (weight_mono4 h ((s.up l).trans_eq ((e _).trans (congrFun (Function.iterate_mul F 99 99) B))))
  have b : ∀ j, B ≤ s.affineLineGrading j := fun j => (e 0).ge.trans s.up
  have b' : ∀ j, R ≤ s.affineLineGrading j := fun j => le_trans hB (b j)
  have f2 : F ≤ F^[2] := ground_iterate_mono_index g (j := 1) (by omega)
  obtain ⟨c, cm⟩ : ∃ c, fiberTranslationCentralizer D (s.affineLineGrading 1) c := by_contra fun n => one_ne_zero (Q.growthBound_scale B hB (D.level2 3) 0 (Nat.zero_le _) (fun _ => 1)
    ⟨le_rfl, by simp, (Subgroup.relIndex_self _).trans_le (L.1.trans_le L.2.2)⟩ (SubdataAndModularForms.J.mem_coefficientSpace_iff2.2 ⟨(EntrywiseAnalyticAt.P.relMatrix D).one_mem, fun _ _ _ _ =>
      ((mul_one _).trans (pow_zero _)).symm⟩) (fun y h => (n ⟨y, h.mono (e 1).ge⟩).elim) _ EntrywiseAnalyticAt.P.base_point_mem_domain)
  obtain ⟨α, a1, a2, hAlphaSpec⟩ := bounded_contracting_stabilizers D _ c (isBoundedDatum_mono3 Q.sd (b' 1)) cm
  replace a1 := rational_matrix_bound_mono a1 ((aLeM g (n := 3) (by omega) _).trans_eq (hIterateAdd 3 1))
  replace a2 := rational_matrix_bound_mono a2 ((aLeM g (n := 3) (by omega) _).trans_eq (hIterateAdd 3 1))
  have h := hAlphaSpec.1.1
  have h' := ((el D).2.1 α hAlphaSpec.1).1.1
  have i : α * α⁻¹ = 1 := mul_nonsing_inv α (Ne.isUnit fun z => (isGood_realMatrix_of_rational h).1.1.ne_zero
    (((Rat.castHom ℝ).map_det α).symm.trans ((congrArg _ z).trans (map_zero _))))
  have : levelPowerOperator s N 0 := ⟨L.2.2.trans (b 0)⟩
  have L' : logT (N * ((s.affineLineGrading (3 + 1)).factorial * (s.affineLineGrading (3 + 1)).factorial)) (s.affineLineGrading 7) :=
    ⟨mul_pos L.1 (by positivity), L.2.1.mul_right _, le_affineLineGrading_of_le s _ _⟩
  obtain ⟨w, r, η, wd, sz, ⟨bs, -⟩, v⟩ := H _ (b' 7) _ _ L' (s.affineLineGrading 1).factorial_pos (le_affineLineGrading_of_le s _ _)
  replace sz := sz.trans_eq (hIterateAdd 1 7)
  have hValTransfer : ∀ {k a t} {u : _ → Fin t → ℂ}, w = k * a → t ≤ F B → (∀ i, D.IsAutomorphicForm _ k (u · i)) → Db D k u → Val F^[2] D (s.affineLineGrading 11) u →
      HasScaledHomogeneousExpansion D (fun z => σ z = z) 1 η (hVertical D a u) := fun {k a t u} hSizeEq5 l coordForm complexDimension2 v' =>
    have : levelPowerOperator s (w + r) 8 := ⟨sz⟩
    have : levelPowerOperator s t 1 := ⟨l.trans (e 1).ge⟩
    have : levelPowerOperator s a 8 := ⟨((Nat.le_mul_of_pos_left a complexDimension2.1).trans hSizeEq5.ge).trans (le_of_add_le_left sz)⟩
    (totalVariationDistance g hIterate6 Q (b' 11) (level_bound_mono2 L' s.up) hSizeEq5 (le_affineLineGrading_of_le s _ _) bs (v.mono le_rfl s.up) coordForm complexDimension2 v').mono fun z h =>
      f _ (by omega) z (weight_mono4 h (hIterateAdd 27 11).le)
  have lm : ∀ M, 3 ∣ M → M ∣ N → logT M B := fun M m n => ⟨Nat.pos_of_dvd_of_pos n L.1, m, (Nat.le_of_dvd L.1 n).trans L.2.2⟩
  have pm : ∀ M, 3 ∣ M → M ∣ N → ∃ a, w = Y.w M * a ∧ HasScaledHomogeneousExpansion D (fun z => σ z = z) 1 η (hVertical D a (Y.η M)) := fun M m n =>
    have y := hY B hB M (lm M m n)
    have z := (Y.bs M (lm M m n).1 m).2
    ((Nat.dvd_factorial z.2.1 ((le_of_add_le_left y.1).trans (e 1).ge)).trans wd).imp fun a hSizeEq5 => ⟨hSizeEq5, hValTransfer hSizeEq5 (le_of_add_le_right y.1)
      (fun i => ModelValuationsAndHeights.K.homogeneous_of_dvd_level (z.2.2.1 i) (n.mul_right _)) (height_dominated_of_expansion m z) (y.2.mono f2 (b 11))⟩
  have hBaseSpec := (Y.bs 3 three_pos dvd_rfl).2
  have hScaleChain := hY B hB 3 (lm 3 dvd_rfl L.2.1)
  obtain ⟨ε, hEpsilonSpec, -⟩ := hIdempotentExists D
  obtain ⟨a, rfl, hFactorSpec⟩ := pm 3 dvd_rfl L.2.1
  have T := one D K _ _ _ hBaseSpec σ ε α _ a r η c cm.1.1 hAlphaSpec hEpsilonSpec L'.1 L'.2.1 bs (f 0 (by omega) _ (weight_I2 (le_trans (by decide) (s.exists_model_with_given_periods 0))))
    (fun i => f 1 (by omega) _ (EqualityExpansion.height_bound_map Complex.ofRealHom (cm.2 (i, ()))))
    (conj_proportional (f _ (by omega)) ((v _ le_rfl c (cm.mono s.up)).mono (hIterateAdd 1 7).le))
    (hbStep (s.exists_model_with_given_periods _) ((le_of_add_le_right sz).trans s.up) (f _ (by omega))
      (complex_invariant_mono (co D R Q _ (b' _) _ _ _ η (level_bound_mono2 L' s.up) sz bs (v.mono le_rfl s.up)) (hIterateAdd 9 _).le)) hFactorSpec
    (hValTransfer rfl (le_of_add_le_right hScaleChain.1) (fun j => homogeneous_coeff_of_slash K cn hc ce h h' i (den a1) (den a2) (ModelValuationsAndHeights.K.homogeneous_of_dvd_level (hBaseSpec.2.2.1 j) L.2.1))
      (height_dominated_translate K cn hc ce h h' i (den a1) (den a2) lv dg (Nat.factorial_pos _) (height_dominated_of_expansion dvd_rfl hBaseSpec)) fun B' o y c => by
        rw [translate_family_apply]
        exact Morphism3.bounded_projective_coords_smul (hScaleChain.2 _ (((b 11).trans o).trans (le_apply_of_ground_relation g _)) _ ((small_point_map_of_rational overflow_le_bucket_capacity map_arithmeticAction2 frameworkInput (le_trans (s.exists_model_with_given_periods 11) o)
          (Q.sd.2.1.1.trans ((b' 11).trans o)) h (rational_matrix_bound_mono a1 (le_trans s.up o)) c).mono (Morphism3.FirstAuxIndex g le_rfl)))
          (inv_ne_zero (pow_ne_zero _ (scaleFactor5.K.spliceComm cn (isGood_realMatrix_of_rational h) c.1.1).1)))
  suffices hTaggedOfSigma : ∀ d : HasBoundedDuplicationModel D, d.σ = σ → _ → TaggedIndex K Y N d from fun y m => (T y m).imp (.imp fun d u => ⟨u.1, u.2.1, hTaggedOfSigma d u.1 u.2.2⟩)
    (.imp fun d u => ⟨u.1, u.2.1, hTaggedOfSigma d u.1 u.2.2⟩)
  rintro d rfl ⟨hData, t, t0, j⟩
  refine ⟨hData, fun M m n => ?_⟩
  obtain ⟨a', hSizeEq5, t₀, P, n0, hP⟩ := pm M m n
  obtain ⟨⟨j', hIndexSpec⟩, z⟩ := Y.bs M (lm M m n).1 m
  have y := hY B hB M (lm M m n)
  have rk : ∀ i, scaleFactor5.TaggedMatrixRank D (Y.w 3 * j') (Y.η M · i) := fun i => hIndexSpec ▸ (scaleFactor5.ModularDescentOfCorrespondences.growthRate cn haStep finiteIndex (lm M m n).1 (z.2.2.1 i) (one_mem _)).2
  choose u' hu using fun i => (logDetDefect D K _ _ _ d.ok.1 ((pf D K _ _ _ hBaseSpec _ d.ok.1 j').1 _ (rk i))).1 d rfl
  rw [← hIndexSpec] at hu
  rw [hSizeEq5] at j
  refine (exists_root_of_pow_eq hBlockEnd it (a := a') (τ := d.σ t₀ * t / t₀) (u' := fun y i => u' i y) (Nat.pos_of_mul_pos_left (bs.2.1.trans_eq hSizeEq5))
    (div_ne_zero (mul_ne_zero ((map_ne_zero _).2 n0) t0) n0) hu ((dg D _ _ _ (height_dominated_of_expansion m z)).1 _ d.ok.2.1) (fun i => (z.2.2.1 i).1.1)
    fun I => jetCorrespondence_congr hBlockEnd (jetCorrespondence_smul hBlockEnd (eval_homogeneous_rel hBlockEnd j (hP I).1 (MvPolynomial.ext _ _ fun μ => (coeff_map _ _ _).trans ((hP I).2.1 μ))) t₀)
      (fun x m => ((hP I).2.2 x m).symm) fun x m => ?_).imp fun t' hWitness => ⟨hWitness.1, fun γ hγ i => ?_⟩
  · show d.σ t₀ * (t * eval (η x) (P I)) = d.σ t₀ * t / t₀ * hVertical D a' (Y.η M) x I
    rw [(hP I).2.2 x m]; field_simp
  obtain ⟨G, g1, g2⟩ := ac D R Q _ (b' 1) M _ _ _ (level_bound_mono2 (lm M m n) (b 1)) (y.1.trans (e 1).ge) (faithful_of_theta_system z) (y.2.mono le_rfl (b 1)) γ hγ
  have ev : ∀ x ∈ D.X, eval (Y.η M x) (∑ l, C (G i l) * X l) = EntrywiseAnalyticAt.certificateBoxes D γ (Y.w M) (Y.η M · i) x := fun x m => by
    rw [g2 x m]; simp [mulVec, dotProduct]
  refine jetCorrespondence_congr hBlockEnd (eval_homogeneous_rel hBlockEnd hWitness.2 (IsHomogeneous.sum _ _ _ fun l _ => (isHomogeneous_X ℂ l).C_mul _) ?_) ev fun x m => congrArg (t' * ·) (ev x m)
  simp only [map_sum, map_mul, map_C, map_X]
  exact Finset.sum_congr rfl fun l _ => congrArg (C · * _) (f _ (by omega) _ (weight_mono4 (g1 i l) (hIterateAdd 9 1).le))

end PureShimuraBounds2.ThetaCoordinateBounds.HeightBound3
