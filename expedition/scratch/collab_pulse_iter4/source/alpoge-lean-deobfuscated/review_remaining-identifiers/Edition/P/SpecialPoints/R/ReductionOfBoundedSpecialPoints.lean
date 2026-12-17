/- Reading edition
Combines reduction to a bounded congruence translate with stability under rational changes
of basis to establish the period endomorphism generation implication.
-/

import P.SpecialPoints.A.ArithmeticBoundsForIntegralDescent
import P.PureShimura.G.GradedAutomorphicFunctionAlgebra
import P.PureShimura.L.LieDomainTransportUnderIsomorphism
import P.PureShimura.K.KillingProjectionsAndAnalyticLines
import P.PureShimura.L.LatticeActionImages
import P.PureShimura.C.CentralizerKillingOrthogonality
import P.PureShimura.S.SpecialPointDensityCriterion
import P.PureShimura.C.CayleyParametrizationOfDomain
import P.PureShimura.A.ArithmeticActionsOnLieDomains

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Ackermann2
open PureShimura2 PureShimura2.Datum2 Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.ModularFunctionBounds.GradedRelations Setup6
open W (SubFamily reindexRat hasBoundedDenominator)

variable {D : Datum2}

theorem congruence_action_mem_domain {γ : IntGL D.n} (h : γ ∈ D.level2 3) {y : Vec2 D.n ℝ} (m : y ∈ D.X) : act2 γ y ∈ D.X :=
  reindex_eq_action γ y ▸ (isAutomorphism_of_congruence h).2.2.2 y m
theorem derivation_bot_of_equivariant_map {α : SquareMatrix D.n ℚ} (a : D.EquivariantBasisChanges D α) {U : RationalSubspace D.n} (h : D.shiftDerivation U = ⊥) :
    D.shiftDerivation (U.map α.mulVecLin) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨x, m, rfl⟩, _, ⟨x', m', rfl⟩, rfl⟩
  have e : ad D.L ℚ x *ᵥ x' = 0 := (Submodule.mem_bot ℚ).1 (h ▸ Submodule.subset_span ⟨x, m, x', m', rfl⟩)
  change ad D.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x') ∈ (⊥ : RationalSubspace D.n)
  rw [mulVec_mulVec, ← a.2.2.1 x, ← mulVec_mulVec, e, mulVec_zero]
  exact Submodule.zero_mem _
theorem congruence_action_preserves_point {γ : IntGL D.n} (h : γ ∈ D.level2 3) {x : Vec2 D.n ℝ} (c : D.IsSpecialPoint x) : D.IsSpecialPoint (act2 γ x) := by
  have a := isAutomorphism_of_congruence h
  obtain ⟨-, -, -, m, -⟩ := lie_domain_transport_by_isomorphism2 D D (queryKey γ) _ x a (compatible_of_admissible (admissible_minimal_subspace c.1))
  refine ⟨congruence_action_mem_domain h c.1, ?_⟩
  rw [← reindex_eq_action]
  change D.shiftDerivation (D.partner (realMatrix (queryKey γ) *ᵥ x)) = ⊥
  rw [m]
  exact derivation_bot_of_equivariant_map a c.2
theorem bracket_eq_zero_of_mem_point_space {y : Vec2 D.n ℝ} (c : D.IsSpecialPoint y) {U : RationalSubspace D.n} (a : D.IsAdmissibleExtension U y)
    (hU : ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.partner y) : ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' = 0 := by
  have le : D.partner y ≤ U := sInf_le ⟨a.2.1, a.2.2⟩
  have hYMem : y ∈ project2 (D.partner y) := (admissible_minimal_subspace c.1).2.2
  have exists_fourth_roots : ∀ b ∈ D.partner y, ∀ b' ∈ D.partner y, ad D.L ℚ b *ᵥ b' = 0 := fun b m b' m' =>
    (Submodule.mem_bot ℚ).1 (c.2 ▸ Submodule.subset_span ⟨b, m, b', m', rfl⟩)
  have z : ∀ b ∈ D.partner y, b ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ b = 0 → b = 0 := fun b m e =>
    PureShimura2.LinearGroup.DomainOrbitGeometry.eq_zero_of_cast_eq_zero (PureShimura2.LinearGroup.DomainOrbitGeometry.eq_zero_of_ad_kernel_nonneg c.1 (ad_eq_zero_of_shift_bot c.2 y hYMem _ (cast_mem_realSpan m)) (by
      rw [PureShimura2.LinearGroup.bounded_generated_field_properties, PrimeFiltrationFamily.killing_pairing_rat_cast_real, e, Rat.cast_zero]))
  have s1 : ∀ b ∈ D.partner y, ∀ x ∈ U, ad D.L ℚ b *ᵥ x = 0 := fun b m x hx => by
    have hUB := hU b (le m) x hx
    refine z _ hUB ?_
    rw [killing_ad_mulVec_left, exists_fourth_roots b m _ hUB, mulVec_zero, dotProduct_zero, neg_zero]
  intro x hx x' hx'
  have hUX := hU x hx x' hx'
  refine z _ hUX ?_
  rw [killing_ad_mulVec_left, ad_mul_vec_antisymm, s1 _ hUX x hx, neg_zero, mulVec_zero, dotProduct_zero, neg_zero]
theorem bounded_special_point_map {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) {R : ℕ} {y : Vec2 D.n ℝ} (s : isBoundedDatum D R) (sp : SubFamily D R y) {α : SquareMatrix D.n ℚ}
    (a : D.EquivariantBasisChanges D α) (q : ReducedFourVertexData R α) (q' : ReducedFourVertexData R α⁻¹) : SubFamily D (hxPolar F R) (reindexRat α y) := by
  have hFactorial : ∀ β : SquareMatrix D.n ℚ, ReducedFourVertexData R β → hasBoundedDenominator R.factorial β := fun β h =>
    ⟨R.factorial, Nat.factorial_pos R, le_rfl, fun i j => Nat.dvd_factorial (β i j).den_pos (den_and_abs_num_le_of_height_bound (h i j)).1⟩
  refine ModularFunctionBounds.GaloisTransferData.mono27 (ModularFunctionBounds.GaloisTransferData.subFamily_transport a (hFactorial α q) (hFactorial _ q') sp) ?_
  have hS := s.1
  have f1 : R.factorial ≤ A 1 R := toPoint2 hS le_rfl
  have f2 : R.factorial ^ 2 ≤ A 2 R := scale2 hS f1 (constantLift hS (by decide))
  have hBoundThree : R * R.factorial ^ 2 ≤ A 3 R := segmentProfile hS (standardProductBasis le_rfl) (up f2)
  have hBoundFour : R * R.factorial ^ 2 * R.factorial ≤ A 4 R := segmentProfile hS hBoundThree (up f1)
  have e : F R ≤ hxPolar F R := nat_le_iterate_of_bound g (j := 0) (by decide)
  exact (up hBoundFour (by decide : 4 ≤ 9)).trans ((g.le R).trans e)
theorem exists_bounded_congruence_translate {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (red : PureShimuraBounds2.AdaptedPolynomialBasis F) (hSignSq : LatticeExpressionJoinBound.tripleNormLimit F) (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity) {R : ℕ} {y : Vec2 D.n ℝ}
    (s : isBoundedDatum D R) (sp : SubFamily D R y) : ∃ γ ∈ D.level2 3, ThetaCoordinateBounds.fiberTranslationCentralizer D (hxPolar F R) (act2 γ y) := by
  obtain ⟨hY, zero_domain_bound, N, hN, U, hA, hU, den⟩ := sp
  have hYX : y ∈ D.X := hY.1
  have c : D.IsSpecialPoint y := ((frameworkInput D).2.1 y hYX).2 zero_domain_bound
  have exists_fourth_roots := bracket_eq_zero_of_mem_point_space c hA hU
  obtain ⟨γ, hγ, hGamma⟩ := (red D R s).1 y hYX
  have hGammaProp := isAut_unipotent_real hγ
  obtain ⟨witness10, -, -⟩ := PrimeFiltrationFamily.translateWitt canonical_heights_holds3 lie_domain_transport_by_isomorphism2 hGammaProp (compatible_of_admissible hA)
  have den' := PrimeFiltrationFamily.projection_level_map_aut hGammaProp den
  choose v hWitness using fun i => den'.2 (Pi.single i 1)
  have pr : D.IsCellProjection (U.map (castMap2 γ).mulVecLin) N (of v)ᵀ :=
    isCellProjection_of_integral_vectors den'.1 v fun i => ⟨(hWitness i).1, fun x m => by simpa only [cast_single_eq_single] using (hWitness i).2 x m⟩
  have hRed := (red D (F R) (bounded_datum_mono4 s (le_apply_of_ground_relation g R))).2.1 _ (act2 γ y) N (of v)ᵀ hGamma witness10 pr
  have K1 : 1 ≤ F (F R) * R ^ 2 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
    (Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (by decide) ((s.1.trans (le_apply_of_ground_relation g R)).trans (le_apply_of_ground_relation g _))))
    (pow_ne_zero 2 (Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (by decide) s.1))))
  have vb : ∀ i j, |(of v)ᵀ i j| ≤ ((F (F R) * R ^ 2 : ℕ) : ℤ) := fun i j => (hRed i j).trans (by
    push_cast; gcongr)
  have hSpan : U.map (castMap2 γ).mulVecLin ≤ Submodule.span ℚ {w ∈ U.map (castMap2 γ).mulVecLin | LatticeExpressionJoinBound.IsIrreducibleClosed (F (F R) * R ^ 2) w} := by
    intro x m
    have hNNe : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 den.1.ne'
    refine (Submodule.smul_mem_iff _ hNNe).1 ?_
    have col : ∀ j, matrixCentralizer ((of v)ᵀ *ᵥ Pi.single j 1) ∈ {w ∈ U.map (castMap2 γ).mulVecLin | LatticeExpressionJoinBound.IsIrreducibleClosed (F (F R) * R ^ 2) w} :=
      fun j => ⟨(pr.2 _).1, fun i => AlgebraicHeight.of_int_cast_abs_le (by simpa using vb i j) K1⟩
    have e : (N : ℚ) • x = ∑ j, x j • matrixCentralizer ((of v)ᵀ *ᵥ Pi.single j 1) := by
      refine sub_eq_zero.1 (PrimeFiltrationFamily.trace_form_nondegenerate witness10 (sub_mem (Submodule.smul_mem _ _ m)
        (sum_mem fun j _ => Submodule.smul_mem _ _ (pr.2 _).1)) fun z u => ?_)
      rw [show (N : ℚ) • x = ∑ j, x j • (N : ℚ) • matrixCentralizer (Pi.single j 1 : Vec2 D.n ℤ) by
        simp only [cast_single_eq_single, smul_comm (x _), ← Finset.smul_sum, ← pi_eq_sum_univ'], ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [← smul_sub, smul_dotProduct, (pr.2 _).2 z u, smul_zero]
    rw [e]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (col j))
  have sl : LatticeExpressionJoinBound.BoxRow (F (F R) * R ^ 2 + R) D.L := ⟨s.1.trans le_add_self,
    ⟨s.2.1.1.trans le_add_self, fun i k m => (s.2.1.2 i k m).trans (Nat.cast_le.2 le_add_self)⟩⟩
  have hMappedBound2 : LatticeExpressionJoinBound.hasBoundedSpanningSet (F (F R) * R ^ 2 + R) (U.map (castMap2 γ).mulVecLin) :=
    hSpan.trans (Submodule.span_mono fun w h => ⟨h.1, fun i => AlgebraicHeight.alg_bound_mono (h.2 i) le_self_add⟩)
  have hPoint : D.IsAdmissibleExtension (U.map (castMap2 γ).mulVecLin) (act2 γ y) := ⟨witness10.1, witness10.2.1, PrimeFiltrationFamily.arithmetic_action_mem_mapped_span hA.2.2⟩
  have hom : ∀ x, castMap2 γ * ad D.L ℚ x = ad D.L ℚ (castMap2 γ *ᵥ x) * castMap2 γ := (isAutomorphism_of_congruence hγ).2.2.1
  have hLe : U.map (castMap2 γ).mulVecLin ≤ D.lieCenter (U.map (castMap2 γ).mulVecLin) := by
    rintro _ ⟨w, hw, rfl⟩
    refine mem_centralizer_iff2.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    change ad D.L ℚ (castMap2 γ *ᵥ u) *ᵥ (castMap2 γ *ᵥ w) = 0
    rw [mulVec_mulVec, ← hom u, ← mulVec_mulVec, exists_fourth_roots u hu w hw, mulVec_zero]
  have hResult := ((hSignSq D _ (U.map (castMap2 γ).mulVecLin) (U.map (castMap2 γ).mulVecLin) sl).2.2.2 hMappedBound2).2.2.2.2.1 _ hPoint hLe
  have Q : ScaleAtLeast65536 (F (F R)) := (s.1.trans (le_apply_of_ground_relation g R)).trans (le_apply_of_ground_relation g _)
  have hRLe : R ≤ A 0 (F (F R)) := (le_apply_of_ground_relation g R).trans (le_apply_of_ground_relation g _)
  have r2 : R ^ 2 ≤ A 1 (F (F R)) := scale2 Q hRLe (constantLift Q (by decide))
  have hBoundTwo : F (F R) * R ^ 2 ≤ A 2 (F (F R)) := segmentProfile Q (standardProductBasis le_rfl) (up r2)
  have hBoundThree2 : F (F R) * R ^ 2 + R ≤ A 3 (F (F R)) := ad Q hBoundTwo (up hRLe)
  have hFMono : F (F (F R) * R ^ 2 + R) ≤ F (F (F (F R))) := g.mono ((up hBoundThree2 (by decide : 3 ≤ 9)).trans (g.le _))
  have hTower : F (F (F (F R))) ≤ hxPolar F R := outputMatrix g (i := 4) (j := 0) le_rfl
  exact ⟨γ, hγ, congruence_action_preserves_point hγ c, fun j => AlgebraicHeight.alg_bound_mono (hResult j.1) (hFMono.trans hTower)⟩
theorem period_generation_of_closure (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity) : SubfamilyStabilityFromBounds := fun F g red hSignSq D R y s sp =>
  ⟨exists_bounded_congruence_translate g red hSignSq frameworkInput s sp, fun _ a q q' => bounded_special_point_map g s sp a q q'⟩
theorem period_generation_from_reduction : SubfamilyStabilityFromBounds := period_generation_of_closure (special_points_countable_dense cayley_param_bijection lie_domain_chart_structure)
end PureShimuraBounds2.Ackermann2
