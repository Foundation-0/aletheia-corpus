/- Reading edition
Shows generic points of open sets have commuting kernels for a bilinear bracket, gives a
positive-definite lower bound, and derives domain correspondence and torsion statements
from growth domination.
-/

import P.SpecialPoints.A.AlgebraicHeightBoundsForLieOperations
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.SpecialPoints.P.PeriodDomainPredicateAndGraphBounds
import P.PureShimura.P.PlaneNormsAndCayleyDistances

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.FrameHeightCriterion
open PureShimura2 PureShimura2.L Matrix Filter Topology
open LinearMap (ker range)
theorem reg2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (cm : ∀ v w u, a v w = 0 → a v (a w u) = a w (a v u)) {N : Set E} (o : IsOpen N) (ne : N.Nonempty)
    (sk : ∀ v ∈ N, ∀ u, a v (a v u) = 0 → a v u = 0) : ∃ v₀ ∈ N, ∀ᶠ v in 𝓝 v₀, ∀ w w', a v w = 0 → a v w' = 0 → a w w' = 0 := by
  have hLocalStable : ∀ v ∈ N, ∀ᶠ v' in 𝓝 v, v' ∈ N ∧ ∀ u, a v' (a v u) = 0 → a v u = 0 := fun v m => by
    let φ : E →ₗ[ℝ] (range (a v) →L[ℝ] E) := LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ a.domRestrict₂ (range (a v))
    have e : ∀ v', Function.Injective (φ v') ↔ ∀ u, a v' (a v u) = 0 → a v u = 0 := fun v' => (injective_iff_map_eq_zero _).trans
      ⟨fun h u e => congrArg Subtype.val (h ⟨_, u, rfl⟩ e), by rintro h ⟨_, u, rfl⟩ e; exact Subtype.ext (h u e)⟩
    exact (o.eventually_mem m).and ((φ.continuous_of_finiteDimensional.continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.eventually_mem ((e v).2 (sk v m)))).mono fun v' => (e v').1)
  obtain ⟨v₀, m, hMinRank⟩ := (InvImage.wf (fun v => Module.finrank ℝ (ker (a v))) wellFounded_lt).has_min N ne
  refine ⟨v₀, m, (hLocalStable v₀ m).mono fun v ⟨m, h⟩ w w' e e' => ?_⟩
  have d := Submodule.finrank_add_finrank_le_of_disjoint (s := range (a v₀)) (t := ker (a v))
    (Submodule.disjoint_def.2 (by rintro _ ⟨u, rfl⟩; exact h u))
  rw [← (a v₀).finrank_range_add_finrank_ker, add_le_add_iff_left] at d
  obtain ⟨ε, ⟨m', h'⟩, e0⟩ := ((((Continuous.tendsto' (f := fun ε : ℝ => v + ε • w) (by fun_prop) 0 v (by simp)).eventually
    (hLocalStable v m)).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  have x : ∀ u, a (v + ε • w) u = a v u + ε • a w u := fun u => by rw [map_add, map_smul]; rfl
  have : a (v + ε • w) w' = 0 := (Submodule.eq_of_le_of_finrank_le (S₁ := ker (a (v + ε • w))) (S₂ := ker (a v)) (fun u k => h' u (by
    rw [x, ← cm v w u e, ← map_smul, ← map_add, ← x, show a (v + ε • w) u = 0 from k, map_zero])) (d.trans (not_lt.1 (hMinRank _ m')))).ge e'
  rw [x, e', zero_add] at this
  exact (smul_eq_zero.1 this).resolve_left e0
theorem low {n : ℕ} {M : SquareMatrix n ℝ} (h : M.PosDef) : ∃ a > 0, ∀ u, ‖u‖ * ‖u‖ * a ≤ u ⬝ᵥ M *ᵥ u := by
  obtain ⟨a, p, k⟩ := (isCompact_sphere (0 : Vec2 n ℝ) 1).exists_forall_le' (f := fun u => u ⬝ᵥ M *ᵥ u) (a := 0) (by fun_prop)
    fun u m => h.dotProduct_mulVec_pos (Metric.ne_of_mem_sphere m one_ne_zero)
  refine ⟨a, p, fun u => (norm_nonneg u).eq_or_lt.elim (fun e => by simp [norm_eq_zero.1 e.symm]) fun l => ?_⟩
  have := k (‖u‖⁻¹ • u) (by simp [norm_smul, l.ne'])
  rwa [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (mul_pos l l)] at this
theorem interior_commuting_centralizer_nonempty {D : Datum2} {O : Set (Vec2 D.n ℝ)} (o : IsOpen O) (ne : (O ∩ D.X).Nonempty) : (interior {v | (∃ x, x ∈ O ∧ x ∈ D.X ∧ ad D.L ℝ v *ᵥ x = 0) ∧
    ∀ w w', ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ v *ᵥ w' = 0 → ad D.L ℝ w *ᵥ w' = 0}).Nonempty := by
  obtain ⟨y, yo, hy⟩ := ne
  obtain ⟨c, -, Z⟩ := GrowthHypothesis.hPrimeCase D.n
  obtain ⟨a, p, l⟩ := low (connectedComponentIn_subset _ _ hy).2
  obtain ⟨r, hrPos, b⟩ := Metric.isOpen_iff.1 o y yo
  have hOpenSet : IsOpen {v | c * SubdataAndModularForms.domainSeparation D y v < min 1 (r * r * a)} := isOpen_lt (by unfold SubdataAndModularForms.domainSeparation SubdataAndModularForms.hPolar; fun_prop) continuous_const
  obtain ⟨v, m, k⟩ := reg2 (toLin'.toLinearMap ∘ₗ adLinear D.L ℝ) (fun v w u (e : ad D.L ℝ v *ᵥ w = 0) => (base_scale_input v w u).trans (by
    rw [e, ad_zero, zero_mulVec, zero_add]; rfl)) hOpenSet ⟨y, by simp [SubdataAndModularForms.domainSeparation, SubdataAndModularForms.hPolar, hrPos, p]⟩ fun v m u (e : ad D.L ℝ v *ᵥ ad D.L ℝ v *ᵥ u = 0) => by
      obtain ⟨x, hx, -, -, k⟩ := Z D le_rfl y hy v (lt_min_iff.1 m).1.le
      refine by_contra fun (c : ad D.L ℝ v *ᵥ u ≠ 0) => ?_
      have := (connectedComponentIn_subset _ _ hx).2.dotProduct_mulVec_pos c
      rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, k _ e, mulVec_zero,
        smul_zero, add_zero, dotProduct_neg, killing_ad_mulVec_left, e, mulVec_zero, dotProduct_zero, neg_neg] at this
      exact this.false
  refine ⟨v, mem_interior_iff_mem_nhds.2 (((hOpenSet.eventually_mem m).mono fun v m => ?_).and k)⟩
  obtain ⟨x, hx, d, e, -⟩ := Z D le_rfl y hy v (lt_min_iff.1 m).1.le
  exact ⟨x, b (mem_ball_iff_norm.2 (lt_of_mul_self_lt_mul_self₀ hrPos.le (lt_of_mul_lt_mul_right
    (((l _).trans d).trans_lt (lt_min_iff.1 m).2) p.le))), hx, (e x hx).2 rfl⟩
variable {F G : Sc}
theorem hermitianDomain2 (h : DominatesIterates F G) : embeddingDomainCorrespondence G := fun D R s =>
  have : K.DomainSizeBound (K.hFrame7 s.1) D 0 := ⟨s⟩
  K.P.predicate_bound_mono (K.predicate_bound_ack_six s.1 (h := K.domain_membership_bound)) ((ack_le_ground h.1 R).trans (h.iterate_le_dominating_scale R 1))
theorem tor (h : DominatesIterates F G) (hSignSq : tripleNormLimit F) : BoundedAbelianLieExtension G := by
  intro D R O s o d ne
  have : K.DomainSizeBound (K.hFrame7 s.1) D 0 := ⟨s⟩
  have : ∀ (α : Type) [FiniteCoords ℝ α] (f : α → Vec2 D.n ℝ) (i : ℕ) [K.BoundedGraphInput realOrder (K.hFrame7 s.1) f i], K.IsBoundedDefinable realOrder (K.hFrame7 s.1) (fun _ a => f a ∈ O) (max 5 i + 2) :=
    K.IsBoundedDefinable.adCentralizer (S := fun _ y => y ∈ O) ⟨K.le_affineLineGrading_of_le _ _ 5, K.P.predicate_bound_mono d (K.le_affineLineGrading_of_le _ R 5)⟩
  obtain ⟨q, a, k⟩ := K.everyAtom.exists_finite_valuation_conditions (Fin D.n) (A 1 R) _ (s.1.trans (AlgebraicHeight.le_ack_iterate2 1 R)) (K.le_ack_six_of_scale_bound s.1 _)
    (K.P.predicate_bound_mono (K.predicate_bound_of_prod_unit (K.hFrame7 s.1) 99) (K.double_ack_level_le_ack_six s.1 99)) (interior_commuting_centralizer_nonempty o ne)
  obtain ⟨⟨x, hxMem, hx, e⟩, k⟩ := k (countable_algebraicClosure_rat q) ((dist_self _).trans_le (by positivity))
  have m : ∀ {z}, z ∈ D.lieCenter (ℚ ∙ q) ↔ ad D.L ℚ q *ᵥ z = 0 := mem_centralizer_iff2.trans ⟨fun h => h q (Submodule.mem_span_singleton_self q), fun h x hx => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [ad_smul, smul_mulVec, h, smul_zero]⟩
  have c0 : ∀ z ∈ D.lieCenter (ℚ ∙ q), ad D.L ℝ (countable_algebraicClosure_rat q) *ᵥ countable_algebraicClosure_rat z = 0 := fun z h =>
    (ad_cast_mulVec_cast _ _).trans ((congrArg countable_algebraicClosure_rat (m.1 h)).trans (funext fun _ => Rat.cast_zero))
  have hAdZero : ∀ x ∈ D.lieCenter (ℚ ∙ q), ∀ z ∈ D.lieCenter (ℚ ∙ q), ad D.L ℚ x *ᵥ z = 0 := fun x a z b =>
    funext fun i => Rat.cast_eq_zero.1 (congrFun ((ad_cast_mulVec_cast x z).symm.trans (k _ _ (c0 x a) (c0 z b))) i)
  have adm : D.IsAdmissibleExtension (D.lieCenter (ℚ ∙ q)) x := ⟨hx, fun x a z b => (hAdZero x a z b).symm ▸ zero_mem _, mem_real_span_iff_rho_add_central.2 fun φ => m.2 (by
    rw [← functional_comp_realMatrix_mulVec, ← ad_rat_cast_real, e]; exact funext fun _ => φ.map_zero)⟩
  have ce : D.lieCenter (D.lieCenter (ℚ ∙ q)) = D.lieCenter (ℚ ∙ q) :=
    le_antisymm (fun z k => m.2 (mem_centralizer_iff2.1 k q (m.2 (ad_mulVec_self q)))) fun z k => mem_centralizer_iff2.2 fun x a => hAdZero x a z k
  have sl := (bounded_datum_iff_lattice_and_point.1 s).1.mono (self_le_ground h.1 R)
  have s1 := ((hSignSq D _ (ℚ ∙ q) ⊥ sl).2.2.2 (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_span_singleton_self q,
    fun i => AlgebraicHeight.alg_bound_mono (a i) ((Function.iterate_add_apply _ 5 1 R).ge.trans (ack_le_ground h.1 R (k := 6)))⟩))).2.1
  exact ⟨x, hxMem, _, adm, ce, s1.mono (h.iterate_le_dominating_scale R 2), (((hSignSq D _ _ ⊥ (sl.mono (self_le_ground h.1 _))).2.2.2 s1).2.2.2.2.1 x adm ce.ge).mono (h.iterate_le_dominating_scale R 3)⟩
end PureShimuraBounds2.LatticeExpressionJoinBound.FrameHeightCriterion
