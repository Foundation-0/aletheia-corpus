/- Reading edition
Defines bounded rational families and matrix presentations, proving monotonicity in the
bound, closure under products and differences, and that bounded rational matrices have
denominators dividing a factorial.
-/

import P.SpecialPoints.B.BoundedProjectiveCoordinatesOperations
import P.PureShimura.C.CongruenceIndexAndProjectiveAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.ProjectiveImageBounds
open PureShimura2 PureShimuraBounds2.K PureShimuraBounds2.AlgebraicHeight Matrix PureShimura2.ModelValuationsAndHeights.K PureShimura2.ModularFunctionBounds.GradedRelations PureShimura2.ModularFunctionBounds.GaloisTransferData
open Siegel2 (NonzeroScalarProportional)
open W (reindexRat realSquareMatrix CoordinateRankEmbedding hasBoundedDenominator domainComplexDimension)
variable {D : Datum2} {t α : SquareMatrix D.n ℚ} {y : Vec2 D.n ℝ} {B B' N M k k' : ℕ} {f g : Vec2 D.n ℝ → ℂ}
def CoordinateFamily (t : SquareMatrix D.n ℚ) (B : ℕ) (y : Vec2 D.n ℝ) : Prop := ∃ l, SubdataAndModularForms.HasCompatibleGaloisLift D B t l ∧ reindexRat l y = y ∧ W.SubFamily D B y
def IsNonvanishingForm (M k : ℕ) (f : Vec2 D.n ℝ → ℂ) : Prop := D.IsAutomorphicForm M k f ∧ ∃ y ∈ D.X, f y ≠ 0
theorem CoordinateFamily.mono (h : CoordinateFamily t B y) (l : B ≤ B') : CoordinateFamily t B' y := h.imp fun _ u => ⟨mono28 u.1 l, u.2.1, mono27 u.2.2 l⟩
theorem CoordinateFamily.mem_hom_iff_intertwines (h : CoordinateFamily t B y) : y ∈ D.X := h.elim fun _ u => u.2.2.1.1
theorem CoordinateFamily.modularAction (gp : SubdataAndModularForms.QuadraticFieldExtensionBound) (a : D.EquivariantBasisChanges D α) (m : realSquareMatrix α ∈ W.FrameworkConditions D) (d : hasBoundedDenominator N α) (d' : hasBoundedDenominator N α⁻¹) (h : CoordinateFamily t B y) (l : N * B ≤ B')
    (l' : B * N ^ 2 * N ≤ B') : CoordinateFamily t B' (reindexRat α y) := by
  obtain ⟨u, ⟨β, ⟨hScaledN, hTagCap, hFirstCard⟩, e⟩, e', s⟩ := h
  have i := mul_eq_one_comm.1 (mul_inv_cancel2 a)
  exact ⟨α * u * α⁻¹, ⟨α * β, ⟨basisChange_mul a hScaledN, (congrArg (· ∈ W.FrameworkConditions D) (L.ratMatrixToReal_mul α β)).mpr (((gp D).2.2.1 _ m).2.2 _ hTagCap),
    denomBound_mono (denomBound_mul d hFirstCard) l⟩, by rw [mul_assoc, ← mul_assoc α⁻¹, i, one_mul, mul_assoc, e, mul_assoc]⟩,
    by rw [← reindexRat_mul, mul_assoc, i, mul_one, reindexRat_mul, e'], mono27 (subFamily_transport a d d' s) l'⟩
theorem IsNonvanishingForm.mul (monoElt : ModelValuationsAndHeights.ModelChartReductionBridge) (h : IsNonvanishingForm M k f) (h' : IsNonvanishingForm M k' g) : IsNonvanishingForm M (k + k') fun y => f y * g y := ⟨homogeneous_mul h.1 h'.1, by_contra fun n =>
  (eq_zero_of_eventually_zero_convex monoElt h.1.1.1 h'.1.1.1 fun y m => by_contra fun z => n ⟨y, m, z⟩).elim (fun u => h.2.elim fun y m => m.2 (u y m.1))
    fun u => h'.2.elim fun y m => m.2 (u y m.1)⟩
theorem modularForms_sub (h : D.IsAutomorphicForm M k f) (h' : D.IsAutomorphicForm M k g) : D.IsAutomorphicForm M k fun y => f y - g y :=
  ⟨(EntrywiseAnalyticAt.P.relMatrix D).sub_mem h.1 h'.1, fun γ hγ y hy => by simp only [h.2 γ hγ y hy, h'.2 γ hγ y hy]; ring⟩
theorem rank_embedding_mono {w r : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} (E : CoordinateRankEmbedding D M w z B) (l : B ≤ B') : CoordinateRankEmbedding D M w z B' :=
  ⟨⟨E.pos.1, E.pos.2.1, E.pos.2.2.1, E.pos.2.2.2.1, E.pos.2.2.2.2.trans l⟩, E.coordForm, E.sep, E.theta_tangent_eq_zero_of_proportional, E.int, fun M' k n f a b c =>
    (E.dim M' k n f a b c).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l)), E.boundedCoannihilator, E.exists_uniform_bound8, E.modular_form_division_statement⟩
theorem factorial_denominator_bound (h : ReducedFourVertexData B α) : hasBoundedDenominator B.factorial α := ⟨_, B.factorial_pos, le_rfl, fun i j =>
  Nat.dvd_factorial (α i j).den_pos ((everyAtom.algebraic_height_properties B _ (EqualityExpansion.height_bound_map (Rat.castHom ℂ) (h i j))).2.2.2.2.2.2 _ rfl).1⟩
theorem exists_iterate_scale {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 B) : ∃ s : Sc, (∀ j, s.affineLineGrading j = F^[j] B) ∧ (∀ j, F (s.affineLineGrading j) = s.affineLineGrading (j + 1)) ∧
    ∀ i j k, k ≤ 9 * i → A k (s.affineLineGrading j) ≤ s.affineLineGrading (i + j) := ⟨scaleOfGrowthBound g b, fun _ => rfl, fun j => ((scaleOfGrowthBound g b).succ_of_scale_by_q j).symm, fun i j _ h =>
  (aLeM g h _).trans_eq (Function.iterate_add_apply F i j B).symm⟩

theorem projectiveImage_main : SamplingToRankEmbeddingReduction := fun monoElt gp iso scalarFamily hLemmaA bounded_projective_closure_reduction hLemmaB projective_image_core_assembly bounded_contracting_stabilizers F g D R Q ⟨t, Z⟩ B hB M L => by
  have lv : ∀ {M b}, 0 < M → 3 ∣ M → M ^ D.n ^ 2 ≤ b → SubdataAndModularForms.GradingRep D (D.level2 M) b := fun p d i => ⟨(grading_rep p d).1, (grading_rep p d).2.1, (grading_rep p d).2.2.trans i⟩
  have hVanishing : ∀ b, B ≤ b → ∀ {M k k' f V}, 0 < M → 3 ∣ M → M ^ D.n ^ 2 ≤ b → k + k' ≤ b → D.IsAutomorphicForm M k f → IsNonvanishingForm M k' V →
      (∀ y, CoordinateFamily t (F b) y ∧ V y ≠ 0 → f y = 0) → ∀ y ∈ D.X, f y = 0 := fun b hb M k k' f V p d i hSumLe a v h =>
    (eq_zero_of_eventually_zero_convex monoElt a.1.1 v.1.1.1 ((Z b (le_trans hB hb)).1 _ _ hSumLe _ (lv p d i) (mem_coefficientSpace_iff2.2 (homogeneous_mul a v.1)) fun l y m e s =>
      mul_eq_zero.2 (or_iff_not_imp_right.2 fun n => h y ⟨⟨l, m, e, s⟩, n⟩))).resolve_right fun n => v.2.elim fun y m => m.2 (n y m.1)
  obtain ⟨w, em, hEmb⟩ := (Z B hB).2 M L
  obtain ⟨s₀, e₀, hSZeroSpec, -⟩ := exists_iterate_scale g (le_trans Q.sd.1 hB)
  have b₀ : ∀ j, B ≤ s₀.affineLineGrading j := fun j => (e₀ 0).ge.trans s₀.up
  obtain ⟨r, z, u, v, li, sp, k, n, p⟩ := hEmb (F (s₀.affineLineGrading 3)) ((b₀ _).trans_eq (hSZeroSpec 3).symm)
  have E := em r z li sp
  refine ⟨w, r, z, rank_embedding_mono E (((e₀ 1).ge.trans s₀.up).trans_eq (e₀ 99)), fun B' hB' y cm => ?_⟩
  obtain ⟨s, e, hsSpec, hsMono⟩ := exists_iterate_scale g (le_trans Q.sd.1 (le_trans hB hB'))
  have hLevelMono : ∀ j, s₀.affineLineGrading j ≤ s.affineLineGrading j := fun j => (e₀ j).trans_le ((g.mono.iterate j hB').trans_eq (e j).symm)
  have b : ∀ j, B ≤ s.affineLineGrading j := fun j => (b₀ j).trans (hLevelMono j)
  have hRLe : R ≤ B' := le_trans hB hB'
  obtain ⟨α, a1, a2, N⟩ := bounded_contracting_stabilizers D B' y ⟨le_trans Q.sd.1 hRLe, ⟨Q.sd.2.1.1.trans hRLe, fun i j k => (Q.sd.2.1.2 i j k).trans (Nat.cast_le.2 hRLe)⟩,
    fun i => alg_bound_mono (Q.sd.2.2 i) hRLe⟩ cm
  have : levelPowerOperator s (A 20 B') 3 := ⟨(aLeM g (n := 3) (by omega) B').trans_eq (e 3).symm⟩
  obtain ⟨q, j, q0, ql, hjSpec, hs⟩ := hLemmaB D α _ N.1.1 (factorial_denominator_bound a1) (factorial_denominator_bound a2)
  have mv : ∀ {x}, CoordinateFamily t (F (s.affineLineGrading 17)) x → CoordinateFamily t (s.affineLineGrading 21) x ∧ CoordinateFamily t (s.affineLineGrading 21) (reindexRat α x) := fun h => by
    rw [hsSpec] at h
    exact ⟨h.mono s.up, h.modularAction gp N.1.1 N.2.1 (factorial_denominator_bound a1) (factorial_denominator_bound a2) (le_affineLineGrading_of_le s _ _) (le_affineLineGrading_of_le s _ _)⟩
  have : levelPowerOperator s q 5 := ⟨ql.trans (le_affineLineGrading_of_le s _ _)⟩
  have n₀ : levelPowerOperator s₀ D.n 0 := ⟨Q.sd.2.1.1.trans (le_trans hB (b₀ 0))⟩
  have m₀ : levelPowerOperator s₀ M 0 := ⟨L.2.2.trans (b₀ 0)⟩
  have : levelPowerOperator s D.n 0 := ⟨n₀.le.trans (hLevelMono 0)⟩
  have : levelPowerOperator s (domainComplexDimension D) 0 := ⟨dimension_le.trans (le_affineLineGrading_of_le s _ _)⟩
  have : levelPowerOperator s M 0 := ⟨m₀.le.trans (hLevelMono 0)⟩
  have L₁ : logT (M * q) (s.affineLineGrading 6) := ⟨mul_pos L.1 q0, L.2.1.mul_right q, le_affineLineGrading_of_le s _ _⟩
  obtain ⟨w₁, em₁, exists_graded_data⟩ := (Z _ (le_trans hB (b 6))).2 _ L₁
  obtain ⟨r₁, z₁, u₁, v₁, hGradingSpec, hPairSpec2, k₁, n₁, p₁⟩ := exists_graded_data (s.affineLineGrading 21) s.up
  obtain ⟨r', z', u', v', hrSpec, hzSpec, k', n', p'⟩ := hEmb (s.affineLineGrading 21) (b 21)
  have E₁ := em₁ _ _ hGradingSpec hPairSpec2
  have E' := em _ _ hrSpec hzSpec
  replace n : IsNonvanishingForm M u v := ⟨mem_coefficientSpace_iff2.1 n.1, n.2⟩
  replace n' : IsNonvanishingForm M u' v' := ⟨mem_coefficientSpace_iff2.1 n'.1, n'.2⟩
  replace n₁ : IsNonvanishingForm (M * q) u₁ v₁ := ⟨mem_coefficientSpace_iff2.1 n₁.1, n₁.2⟩
  replace p : ∀ x, CoordinateFamily t (F (s₀.affineLineGrading 3)) x → v x ≠ 0 → HasBoundedProjectiveCoords (s.affineLineGrading 22) (z x) := fun x ⟨l, c⟩ h =>
    boundedCoords_mono (p l x c.1 c.2.1 c.2.2 h) (by rw [hSZeroSpec, hSZeroSpec]; exact (hLevelMono _).trans s.up)
  replace p' : ∀ x, CoordinateFamily t (s.affineLineGrading 21) x → v' x ≠ 0 → HasBoundedProjectiveCoords (s.affineLineGrading 22) (z' x) := fun x ⟨l, c⟩ h => boundedCoords_mono (p' l x c.1 c.2.1 c.2.2 h) (hsSpec 21).le
  replace p₁ : ∀ x, CoordinateFamily t (s.affineLineGrading 21) x → v₁ x ≠ 0 → HasBoundedProjectiveCoords (s.affineLineGrading 22) (z₁ x) := fun x ⟨l, c⟩ h => boundedCoords_mono (p₁ l x c.1 c.2.1 c.2.2 h) (hsSpec 21).le
  clear em em₁ hEmb exists_graded_data Z hGradingSpec hPairSpec2 li
  have f₀ : ∀ {x}, x ≤ F B → levelPowerOperator s₀ x 1 ∧ levelPowerOperator s x 1 := fun h => ⟨⟨h.trans (e₀ 1).ge⟩, ⟨(h.trans (e₀ 1).ge).trans (hLevelMono 1)⟩⟩
  obtain ⟨⟨_, _⟩, ⟨-, _⟩, ⟨-, _⟩, ⟨_, -⟩, _, _⟩ := And.intro (f₀ (le_of_add_le_left E.pos.2.2.2.2)) (And.intro (f₀ (le_of_add_le_right
    E.pos.2.2.2.2)) (And.intro (f₀ (le_of_add_le_right E'.pos.2.2.2.2)) (And.intro (f₀ k) (f₀ k'))))
  have : levelPowerOperator s w₁ 7 := ⟨(le_of_add_le_left E₁.pos.2.2.2.2).trans (hsSpec 6).le⟩
  have : levelPowerOperator s r₁ 7 := ⟨(le_of_add_le_right E₁.pos.2.2.2.2).trans (hsSpec 6).le⟩
  have : levelPowerOperator s u₁ 7 := ⟨k₁.trans (hsSpec 6).le⟩
  have hReindexMem : ∀ x ∈ D.X, reindexRat α x ∈ D.X := N.1.1.2.2.2
  have hy : y ∈ D.X := cm.1.1
  have hAssoc : ∀ x ∈ D.X, NonzeroScalarProportional (z' (reindexRat α x)) (j x ^ w • z' (reindexRat α x)) := fun x hx => ⟨_, pow_ne_zero _ (hjSpec x hx), rfl⟩
  obtain ⟨hFy, fx⟩ := projective_image_core_assembly D M w r' z' (fun x => j x ^ w • z' (reindexRat α x)) _ _ _ _ z₁ _ α y hy E' E₁ N (dvd_mul_right _ _) ⟨fun i => (hs M w _ (E'.coordForm i)).1, fun k f h => by
    obtain ⟨G, g1, g2⟩ := (hs _ _ f h).2
    obtain ⟨C, hC⟩ := (projectorPairDet_of_dvd E' (mul_pos L₁.1 q0) ((dvd_mul_right _ _).mul_right _)).2 k G g1
    refine ⟨C, fun x hx => ?_⟩
    rw [g2 x hx, norm_mul, norm_smul, mul_pow, norm_pow, norm_pow, ← pow_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC _ (hReindexMem x hx)) (by positivity)⟩ hAssoc
  obtain ⟨nz, ind, -⟩ := hLemmaA D _ _ _ _ L₁.1 L₁.2.1 (Nat.add_pos_left E₁.pos.2.2.2.1 _) hFy
  have V : IsNonvanishingForm (M * q) (u₁ + (u' + u')) fun x => v₁ x * (v' x * (j x ^ u' * v' (reindexRat α x))) :=
    n₁.mul monoElt (IsNonvanishingForm.mul monoElt ⟨homogeneous_of_dvd_level n'.1 (dvd_mul_right _ _), n'.2⟩ ⟨(hs M u' _ n'.1).1, n'.2.elim fun x m =>
      have c : reindexRat α⁻¹ x ∈ D.X := (basisChange_inv N.1.1).2.2.2 x m.1
      ⟨_, c, mul_ne_zero (pow_ne_zero _ (hjSpec _ c)) (by
        rw [← reindexRat_mul, mul_inv_cancel2 N.1.1, show reindexRat 1 x = x from (congrArg (· *ᵥ x) PureShimura2.L.realMatrix_one).trans (one_mulVec x)]; exact m.2)⟩⟩)
  have hApply := bounded_projective_closure_reduction D (D.level2 (M * q)) _ _ _ (s.affineLineGrading 9) (s.affineLineGrading 14) (s.affineLineGrading 23) {x | CoordinateFamily t (F (s.affineLineGrading 17)) x ∧ v₁ x * (v' x * (j x ^ u' * v' (reindexRat α x))) ≠ 0}
    (fun _ h => h.1.mem_hom_iff_intertwines) (s.exists_model_with_given_periods _) (le_affineLineGrading_of_le s _ _) s.up (le_affineLineGrading_of_le s _ _) (fun i => mem_coefficientSpace_iff2.2 (hFy.1 i))
    (fun k n f c d => (Q.dim (s.affineLineGrading 8) (le_trans hB (b 8)) _ k n f (lv L₁.1 L₁.2.1 (le_affineLineGrading_of_le s _ _)) c d).trans_eq (by rw [hsSpec])) ind
    (fun x h => have c := right_ne_zero_of_mul h.2
      boundedCoords_mono (boundedCoords_signMatrix (s.exists_model_with_given_periods 22) (nz x h.1.mem_hom_iff_intertwines) (p₁ x (mv h.1).1 (left_ne_zero_of_mul h.2)) (p' x (mv h.1).1 (left_ne_zero_of_mul c))
        (boundedCoords_of_proportional (p' _ (mv h.1).2 (right_ne_zero_of_mul (right_ne_zero_of_mul c))) (hAssoc x h.1.mem_hom_iff_intertwines))) (hsMono 1 22 1 (by omega)))
    fun i hi f c h => have : levelPowerOperator s i 14 := ⟨hi⟩
      hVanishing (s.affineLineGrading 17) (b 17) L₁.1 L₁.2.1 (le_affineLineGrading_of_le s _ _) (le_affineLineGrading_of_le s _ _) (mem_coefficientSpace_iff2.1 c) V h
  have ay : HasBoundedProjectiveCoords (s.affineLineGrading 26) (z' y) := boundedCoords_mono (boundedCoords_of_local_rigidity (s.exists_model_with_given_periods 24) (le_affineLineGrading_of_le s _ _) (le_affineLineGrading_of_le s _ _) iso (P.predicate_bound_mono hApply (hsMono 1 23 1 (by omega))) (coord_ne_zero_of_mem E₁ hy) (coord_ne_zero_of_mem E' hy)
    fun c₁ c hc q => ⟨vanishing_of_proportional_point hy (signMatrix_proportional hc q (point2 (hOrderAux (hAssoc y hy)) (N.2.2.1.symm ▸ q))), fx c₁ c hc q⟩) (hsMono 2 24 16 (by omega))
  clear hApply fx hFy V nz ind
  choose L₀ hL using fun i => hzSpec.2 _ (E.coordForm i)
  replace hL : ∀ x ∈ D.X, z x = of L₀ *ᵥ z' x := fun x hx => funext fun i => hL i x hx
  obtain ⟨T, t1, t2, hT⟩ := exists_bounded_linear_relation (S := {x | CoordinateFamily t (F (s₀.affineLineGrading 3)) x ∧ v x * v' x ≠ 0}) (s.exists_model_with_given_periods 22) (le_affineLineGrading_of_le s _ _) (le_affineLineGrading_of_le s _ _)
    (fun x h => ⟨p x h.1 (left_ne_zero_of_mul h.2), p' x (h.1.mono (by rw [hSZeroSpec]; exact (hLevelMono _).trans s.up)) (right_ne_zero_of_mul h.2)⟩)
    (fun h => coord_ne_zero_of_mem E hy (by rw [hL y hy, h, zero_mulVec])) fun x h => hL x h.1.mem_hom_iff_intertwines
  have hTComp : ∀ i, D.IsAutomorphicForm M w fun x => (T *ᵥ z' x) i := fun i => homogeneous_sum2 Finset.univ fun l _ => homogeneous_const_mul (T i l) (E'.coordForm l)
  obtain ⟨τ, hτ⟩ := scalarFamily D _ _ w r (fun x => T *ᵥ z' x) z (grading_rep L.1 L.2.1) (fun i => ⟨mem_coefficientSpace_iff2.2 (hTComp i), mem_coefficientSpace_iff2.2 (E.coordForm i)⟩)
    ⟨E.pos.2.2.2.1, fun i f h => ModularFunctionBounds.logDisc.exists_const_bound_of_integral (E.int 3 i f three_pos h)⟩ fun x hx i l => sub_eq_zero.1
      (hVanishing (s₀.affineLineGrading 3) (b₀ 3) L.1 L.2.1 (le_affineLineGrading_of_le s₀ _ _) (le_affineLineGrading_of_le s₀ _ _) (modularForms_sub (homogeneous_mul (hTComp i) (E.coordForm l)) (homogeneous_mul (hTComp l) (E.coordForm i))) (n.mul monoElt n')
        (fun x h => sub_eq_zero.2 (hT x h i l)) x hx)
  have pa : NonzeroScalarProportional (z y) (T *ᵥ z' y) := ⟨τ, fun h => t1 (Matrix.ext fun i => Fintype.linearIndependent_iff.1 hrSpec (T i) (funext fun x => by
    have := congrFun (hτ x x.2) i
    rw [h, zero_smul] at this
    exact (Finset.sum_apply _ _ _).trans this)), hτ y hy⟩
  exact boundedCoords_mono (boundedCoords_of_proportional (boundedCoords_mulVec (s.exists_model_with_given_periods 26) (le_affineLineGrading_of_le s _ _) (fun i => alg_bound_mono (t2 i) ((hsMono 1 22 4 (by omega)).trans s.up)) ay (dominanceTransferBound pa (coord_ne_zero_of_mem E hy))) (hOrderAux pa))
    (((hsMono 1 26 1 (by omega)).trans s.up).trans_eq (e 99))

end PureShimuraBounds2.ThetaCoordinateBounds.ProjectiveImageBounds
