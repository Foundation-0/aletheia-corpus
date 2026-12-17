/- Reading edition
Defines a submodule cut out by an adjoint kernel and fibre conditions, characterizes its
membership, proves bracket closure, builds commuting idempotent projections, and relates
determinant nonvanishing to kernel containment.
-/

import P.PureShimura.A.AdaptedChartsAndWeightLoci
import P.PureShimura.U.UpperEigenspacePreservation
import P.PureShimura.S.SpecialPointDensityCriterion

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.Q
open Matrix Complex PureShimura2.LatticeModel PureShimura2.L Filter Topology
open NormedSpace (exp)
variable {D : Datum2} {x y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {t : Vec2 D.n ℤ} {a b : Vec2 D.n ℂ}

def adKernelInvariantSubmodule (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) (y : Vec2 D.n ℝ) : Submodule ℂ (Vec2 D.n ℂ) :=
  LinearMap.ker (ad D.L ℂ (permutationTags (countable_algebraicClosure_rat (matrixCentralizer t)))).mulVecLin ⊓
  ⨅ x ∈ D.subspaceSlice U y, (degreeBlock U).comap (D.pm x).mulVecLin
theorem mem_partialHom_iff : a ∈ adKernelInvariantSubmodule U t y ↔ ad D.L ℂ (permutationTags (countable_algebraicClosure_rat (matrixCentralizer t))) *ᵥ a = 0 ∧ ∀ x ∈ D.subspaceSlice U y, D.pm x *ᵥ a ∈ degreeBlock U := by simp [adKernelInvariantSubmodule]
theorem mem_partialHom_iff_genericFiber : a ∈ adKernelInvariantSubmodule U t y ↔ a ∈ compatibleVectors D U t y := by
  rw [mem_partialHom_iff, show permutationTags (countable_algebraicClosure_rat (matrixCentralizer t)) = fun i => (t i : ℂ) from funext fun i => by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer], compatibleVectors, span_reduceInteger_eq_degreeBlock, Set.mem_setOf]
theorem cast_mem_span_of_mem (h : x ∈ project2 U) : permutationTags x ∈ degreeBlock U := span_reduceInteger_eq_degreeBlock.le (Submodule.subset_span ⟨x, h, rfl⟩)
theorem map_mem_of_generators_mem2 {M : Type} [AddCommGroup M] [Module ℂ M] (f : Vec2 D.n ℂ →ₗ[ℂ] M) {W : Submodule ℂ M} (h : ∀ u ∈ project2 U, f (permutationTags u) ∈ W)
    (m : a ∈ degreeBlock U) : f a ∈ W := (span_reduceInteger_eq_degreeBlock.ge.trans (Submodule.span_le.2 (Set.image_subset_iff.2 h) : _ ≤ W.comap f)) m
theorem exists_commuting_projection2 (o : D.TorsionMatrixCompatibility U y) : ∃ π : SquareMatrix D.n ℝ, π * π = π ∧ (∀ v, π.map ofReal *ᵥ v = 0 ↔ v ∈ degreeBlock U) ∧ (∀ w, π *ᵥ w = 0 ↔ w ∈ project2 U) ∧
    ∀ u ∈ project2 U, Commute π (ad D.L ℝ u) := by
  obtain ⟨N, v, p⟩ := exists_cell_projection2 o
  have P : H.GradingEigenBounds.HasIntegralGrading D (project2 U) N _ := ⟨LinearGroup.EffectiveHeightBounds4.weight_polynomial_matrix_bound p, fun a _ m => LinearGroup.EffectiveHeightBounds4.two_pow_mono p a m, killing_nondegenerate_on_real_span o⟩
  have hPNeZero := (LinearGroup.EffectiveHeightBounds4.projection_zero_of_neg_eigenvector p).ne'
  generalize Siegel2.intMatrixToReal2 v = e at P
  have k : ∀ w, (1 - (N : ℝ)⁻¹ • e) *ᵥ w = 0 ↔ w ∈ project2 U := fun w => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
    exact ⟨fun q => q ▸ Submodule.smul_mem _ _ (P.mem w), fun m => by rw [P.perm_apply_eq_of_fixes_torsion m, inv_smul_smul₀ hPNeZero]⟩
  refine ⟨_, by rw [mul_sub, mul_one, mul_smul_comm, (ext_iff_mulVec.2 fun w => by
    rw [← mulVec_mulVec, (k _).2 (P.mem w), zero_mulVec] : _ * e = 0), smul_zero, sub_zero], fun v => ⟨fun q => ?_,
      map_mem_of_generators_mem2 (mulVecLin _) (W := ⊥) fun u m => (complexify_mulVec2 _ u).symm.trans (by rw [(k u).2 m]; rfl)⟩, k, fun u m =>
    (Commute.one_left _).sub_left ((P.genericFiberMap (realSpan_isSub o.2.1 u m)).smul_left _)⟩
  rw [FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.eq_re_add_I_im2 v, mulVec_add, mulVec_smul, ← complexify_mulVec2, ← complexify_mulVec2] at q
  rw [FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.eq_re_add_I_im2 v]
  exact add_mem (cast_mem_span_of_mem ((k _).1 ((FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.re_ofReal_add_I _ _).symm.trans (by rw [q, map_zero])))) (Submodule.smul_mem _ _
    (cast_mem_span_of_mem ((k _).1 ((FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.im_ofReal_add_I _ _).symm.trans (by rw [q, map_zero])))))
open scoped Matrix.Norms.Operator in
theorem ad_mem_of_span_mem (G : GeneralPosition2 D U t y) (h : a ∈ degreeBlock U) (k : b ∈ adKernelInvariantSubmodule U t y) : ad D.L ℂ a *ᵥ b ∈ adKernelInvariantSubmodule U t y := by
  refine map_mem_of_generators_mem2 ((mulVecBilin ℂ ℂ).flip b ∘ₗ adLinear D.L ℂ) (fun u m => ?_) h
  obtain ⟨l, hl⟩ := (adLinear D.L ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun z e => eq_zero_of_killing_dot fun w => by
    rw [killing_eq_trace_ad_mul, show ad D.L ℂ z = 0 from e, mul_zero, trace_zero])
  replace hl : ∀ z, l (ad D.L ℂ z) = z := LinearMap.congr_fun hl
  obtain ⟨π, -, p, -⟩ := exists_commuting_projection2 (compatible_of_admissible G.1)
  refine mem_partialHom_iff.2 ⟨(base_scale_input _ _ b).trans (by
    rw [(mem_partialHom_iff.1 (mem_partialHom_iff_genericFiber.2 (mem_genericFiber_of_mem_block G (cast_mem_span_of_mem m)))).1, (mem_partialHom_iff.1 k).1, ad_zero]; simp), fun x n => ?_⟩
  have := H.LevelBoundAlgebraic.hDist7 (((π.map ofReal * D.pm x).mulVecLin ∘ₗ l).restrictScalars ℝ) (ad D.L ℂ (permutationTags u)) (ad D.L ℂ b) fun s => by
    have e : s • ad D.L ℂ (permutationTags u) = (ad D.L ℝ (s • u)).map ofReal := by
      rw [← ad_complexify, show permutationTags (s • u) = (s : ℂ) • permutationTags u from funext fun _ => ofReal_mul _ _, ad_smul, coe_smul]
    have c : ∀ A : SquareMatrix D.n ℝ, exp (A.map ofReal) = (exp A).map ofReal := fun A => (NormedSpace.map_exp (ofRealHom.mapMatrix : SquareMatrix D.n ℝ →+* SquareMatrix D.n ℂ)
      (continuous_id.matrix_map continuous_ofReal) A).symm
    have i := exp_mul_exp_neg (ad D.L ℂ (permutationTags (s • u)))
    have i' := mul_eq_one_comm.1 i
    have g := exp_ad_intertwines_ad (L := D.L) (permutationTags (s • u))
    have st := realSpan_isSub G.1.2.1 _ ((project2 U).smul_mem s m)
    have q := (mem_partialHom_iff.1 k).2 _ ⟨exp_ad_mem_hermitianDomain (s • u) n.1, sub_mem (exp_mulVec_mem_of_invariant st x (sub_add_cancel x y ▸ add_mem n.2 G.1.2.2)) G.1.2.2⟩
    rw [pm_eq_lowerProj, complexify_mulVec2, ← c, ← ad_complexify, g.scaling_zero_iff_components i, posProj_conj i',
      ← pm_eq_lowerProj] at q
    replace q := map_mem_of_generators_mem2 (exp (-ad D.L ℂ (permutationTags (s • u)))).mulVecLin (fun w r => by
      rw [mulVecLin_apply, ← ad_neg, show -permutationTags (s • u) = permutationTags (-(s • u)) from funext fun _ => (ofReal_neg _).symm, ad_complexify, c,
        ← complexify_mulVec2]
      exact cast_mem_span_of_mem (exp_mulVec_mem_of_invariant (realSpan_isSub G.1.2.1 _ (neg_mem ((project2 U).smul_mem s m))) w r)) q
    rw [mulVecLin_apply, mulVec_mulVec, ← mul_assoc, ← mul_assoc, i', one_mul, ← p, mulVec_mulVec, ← mul_assoc,
      ← mulVec_mulVec] at q
    rw [smul_neg, e, ← ad_complexify]
    exact (congrArg (fun M => _ *ᵥ l M) ((g.inv2 i).ad_mulVec_eq_conj i' b).symm).trans ((congrArg _ (hl _)).trans q)
  rw [← ad_bracket_eq_commutator] at this
  replace this := (congrArg ((π.map ofReal * D.pm x) *ᵥ ·) (hl _)).symm.trans this
  rwa [← mulVec_mulVec, p, ad_mul_vec_antisymm, mulVec_neg, neg_mem_iff] at this
theorem ad_mem_of_mem2 (G : GeneralPosition2 D U t y) (h : a ∈ adKernelInvariantSubmodule U t y) (k : b ∈ adKernelInvariantSubmodule U t y) : ad D.L ℂ a *ᵥ b ∈ adKernelInvariantSubmodule U t y := by
  refine mem_partialHom_iff.2 ⟨(base_scale_input _ _ b).trans (by rw [(mem_partialHom_iff.1 h).1, (mem_partialHom_iff.1 k).1, ad_zero]; simp), fun x n => ?_⟩
  have h1 := (mem_partialHom_iff.1 h).2 x n
  have k1_2 := (mem_partialHom_iff.1 k).2 x n
  have z : ∀ a, iSmulAd D.L (permutationTags x) *ᵥ iSmulAd D.L (permutationTags x) *ᵥ (a - D.pm x *ᵥ a) = -(iSmulAd D.L (permutationTags x) *ᵥ (a - D.pm x *ᵥ a)) := fun a => by
    have c : ∀ v, iSmulAd D.L (permutationTags x) *ᵥ iSmulAd D.L (permutationTags x) *ᵥ iSmulAd D.L (permutationTags x) *ᵥ v = iSmulAd D.L (permutationTags x) *ᵥ v := fun v => by
      rw [mulVec_mulVec, mulVec_mulVec, (tripotent_of_mem_period (connectedComponentIn_subset _ _ n.1) : IsNilpotentCube D.L (permutationTags x))]
    simp only [pm_eq_lowerProj, posProj, ← mulVec_mulVec, mulVec_sub, mulVec_smul, mulVec_add, c, smul_mulVec, add_mulVec]
    module
  have d : ∀ a b, iSmulAd D.L (permutationTags x) *ᵥ ad D.L ℂ a *ᵥ b = ad D.L ℂ (iSmulAd D.L (permutationTags x) *ᵥ a) *ᵥ b + ad D.L ℂ a *ᵥ iSmulAd D.L (permutationTags x) *ᵥ b :=
    fun a b => by rw [ad_iad_mulVec_commutator, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]
  have w := add_mem ((mem_partialHom_iff.1 (ad_mem_of_span_mem G h1 k)).2 x n) (neg_mem ((mem_partialHom_iff.1 (ad_mem_of_span_mem G k1_2 (sub_mem h (mem_partialHom_iff_genericFiber.2 (mem_genericFiber_of_mem_block G h1))))).2 x n))
  have hZa := z a
  have hZb := z b
  rw [← mulVec_neg, ← ad_mul_vec_antisymm] at w
  rw [← add_sub_cancel (D.pm x *ᵥ a) a, ad_add, add_mulVec, mulVec_add, ← congrArg (ad D.L ℂ (a - _) *ᵥ ·)
    (add_sub_cancel (D.pm x *ᵥ b) b), mulVec_add, mulVec_add, ← add_assoc]
  generalize a - D.pm x *ᵥ a = f, b - D.pm x *ᵥ b = f' at hZa hZb w ⊢
  have c := congrArg (· *ᵥ ad D.L ℂ f *ᵥ f') (tripotent_of_mem_period (connectedComponentIn_subset _ _ n.1) : IsNilpotentCube D.L (permutationTags x))
  simp only [← mulVec_mulVec, d, mulVec_add, hZa, hZb, ad_neg, neg_mulVec, mulVec_neg] at c
  rwa [show D.pm x *ᵥ ad D.L ℂ f *ᵥ f' = 0 by
    simp only [pm_eq_lowerProj, posProj, smul_mulVec, add_mulVec, ← mulVec_mulVec, d, mulVec_add, hZa, hZb, ad_neg, neg_mulVec, mulVec_neg]
    linear_combination (norm := module) (-6⁻¹ : ℂ) • c, add_zero]
theorem analytic_at_det_of_entries {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} (f : V →ₗ[ℝ] SquareMatrix n ℝ)
    (A : SquareMatrix n ℝ) : AnalyticOnNhd ℝ (fun v => (f v + A).det) Set.univ := fun v _ => FunctionalTranscendence.MatrixAnalyticity.AnalyticMatrixAt.det fun i j =>
  (FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends (entryLinearMap ℝ ℝ i j ∘ₗ f) v).add analyticAt_const
theorem det_ne_zero_iff_kernel {n : ℕ} {R : Type} [Field R] {π A : SquareMatrix n R} (i : π * π = π) (c : Commute π A) :
    (A * π + (1 - π)).det ≠ 0 ↔ ∀ z, A *ᵥ z = 0 → π *ᵥ z = 0 := by
  rw [Ne, ← exists_mulVec_eq_zero_iff]
  refine ⟨fun h z e => by_contra fun n => h ⟨_, n, by
    rw [mulVec_mulVec, add_mul, mul_assoc, sub_mul, i, one_mul, sub_self, add_zero, ← c.eq, ← mulVec_mulVec, e, mulVec_zero]⟩,
    fun h ⟨z, n, e⟩ => n ?_⟩
  have k := congrArg (π *ᵥ ·) e
  simp only [mulVec_mulVec, mul_add, mul_sub, mul_one, i, sub_self, add_zero, ← mul_assoc, c.eq, mulVec_zero] at k
  rw [mul_assoc, i] at k
  rwa [add_mulVec, k, zero_add, sub_mulVec, one_mulVec, ← i, ← mulVec_mulVec, h _ ((mulVec_mulVec _ _ _).trans k),
    sub_zero] at e
open scoped Matrix.Norms.Operator in
theorem eventually_exp_orbit {V : Submodule ℝ (Vec2 D.n ℝ)} (h : y ∈ D.X) (s : Lie.Sub D.L V) (m : y ∈ V) :
    ∀ᶠ t : V in 𝓝 ⟨y, m⟩, ∃ v ∈ V, ∃ k ∈ V, ad D.L ℝ y *ᵥ k = 0 ∧ t.1 = exp (ad D.L ℝ v) *ᵥ k := by
  obtain ⟨π, hπ⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  replace hπ : ∀ v (a : v ∈ V), π v = ⟨v, a⟩ := fun v a => LinearMap.congr_fun hπ ⟨v, a⟩
  obtain ⟨f, f1, f2⟩ := hasStrictFDerivAt_exp_action (adLinear D.L ℝ ∘ₗ (ad D.L ℝ y).mulVecLin) (1 + ad D.L ℝ y ^ 2) y
  simp only [LinearMap.comp_apply, mulVecLin_apply, ← ad_eq_ad_linear, add_mulVec, one_mulVec, pow_two,
    ← mulVec_mulVec, ad_mul_vec_antisymm (_ *ᵥ _) y, add_neg_cancel_right] at f1 f2
  have e := (π.toContinuousLinearMap.hasStrictFDerivAt.comp (0 : V) (HasStrictFDerivAt.comp (f := V.subtypeL) (0 : V) f2
    V.subtypeL.hasStrictFDerivAt)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v =>
      ⟨v, (congrArg π (f1 v)).trans (hπ v v.2)⟩)
  simp only [map_zero, mulVec_zero, add_zero, one_mulVec, LinearMap.coe_toContinuousLinearMap', hπ y m, ad_zero,
    NormedSpace.exp_zero] at e
  rw [← e, eventually_map]
  refine .of_forall fun v => ?_
  have k := add_mem m (add_mem v.2 (s y m _ (s y m v v.2)))
  exact ⟨_, s y m v v.2, _, k, by
    rw [mulVec_add, mulVec_add, ad_mulVec_self, zero_add]
    exact (congrArg _ (ad_sq_on_pp_eq_neg (x := ad D.L ℝ y *ᵥ v) h ⟨_, rfl⟩)).trans (add_neg_cancel _),
    congrArg Subtype.val (hπ _ (exp_mulVec_mem_of_invariant (s _ (s y m v v.2)) _ k))⟩
theorem eventually_and_frequently_ad_kernel_proj (V : Submodule ℝ (Vec2 D.n ℝ)) {π : SquareMatrix D.n ℝ} (i : π * π = π) (c : ∀ u ∈ V, Commute π (ad D.L ℝ u)) {a : V}
    (h : ∀ z, ad D.L ℝ a *ᵥ z = 0 → π *ᵥ z = 0) : (∀ᶠ v : V in 𝓝 a, ∀ z, ad D.L ℝ v *ᵥ z = 0 → π *ᵥ z = 0) ∧
      ∀ b, ∃ᶠ v : V in 𝓝 b, ∀ z, ad D.L ℝ v *ᵥ z = 0 → π *ᵥ z = 0 := by
  have hDetAnalytic : AnalyticOnNhd ℝ (fun v : V => (ad D.L ℝ v * π + (1 - π)).det) Set.univ :=
    analytic_at_det_of_entries (LinearMap.mulRight ℝ π ∘ₗ adLinear D.L ℝ ∘ₗ V.subtype) (1 - π)
  simp only [← fun v : V => det_ne_zero_iff_kernel i (c v v.2)] at h ⊢
  exact ⟨hDetAnalytic.continuous.continuousAt.eventually_ne h, fun b => not_eventually.1 fun e =>
    h (congrFun (hDetAnalytic.eq_of_eventuallyEq analyticOnNhd_const e) a)⟩
theorem curve_point_gives_solution (G : GeneralPosition2 D U t y) : ∃ b ∈ project2 U, ad D.L ℝ y *ᵥ b = 0 ∧
    ∀ v, ad D.L ℂ (permutationTags b) *ᵥ v = 0 → v ∈ degreeBlock U ∧ D.complexAdjoint y *ᵥ v = 0 := by
  obtain ⟨π, i, -, p, c⟩ := exists_commuting_projection2 (compatible_of_admissible G.1)
  obtain ⟨⟨m, hPointCondition, my⟩, -, -, -, a, a1, a2⟩ := G
  have s := realSpan_isSub hPointCondition
  have hAdCube : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := (connectedComponentIn_subset _ _ m).1
  obtain ⟨u, n, v, v1, k, k1_2, hVectorSpec, e⟩ := (((eventually_and_frequently_ad_kernel_proj _ i c (a := ⟨_, cast_mem_realSpan a1⟩) fun z e => (p z).2 (realSpan_le_realSpan_iff.2
    (show (⊥ : RationalSubspace D.n).comap (ad D.L ℚ a).mulVecLin ≤ U from a2) (mem_realSpan_comap_iff.2 (by
      rw [← ad_rat_cast_real, e]; exact zero_mem _)))).2 _).and_eventually (eventually_exp_orbit m s my)).exists
  obtain ⟨⟨b, hBMem, hBKer⟩, n1, hBSpec⟩ := (((eventually_and_frequently_ad_kernel_proj (project2 U ⊓ LinearMap.ker (ad D.L ℝ y).mulVecLin) (π := -ad D.L ℝ y ^ 2) (by
    linear_combination (norm := noncomm_ring) hAdCube * ad D.L ℝ y) (fun k e => (Commute.pow_left (sub_eq_zero.1
      ((ad_bracket_eq_commutator y k).symm.trans ((congrArg _ e.2).trans ad_zero))) 2).neg_left) (a := ⟨y, my, ad_mulVec_self y⟩) fun z q => by
        rw [neg_mulVec, pow_two, ← mulVec_mulVec, q, mulVec_zero, neg_zero]).2 _).and_eventually (eventually_and_frequently_ad_kernel_proj (project2 U ⊓ LinearMap.ker
          (ad D.L ℝ y).mulVecLin) i (fun k e => c k e.1) (a := ⟨k, k1_2, hVectorSpec⟩) fun w q => by
    have := exp_mulVec_mem_of_invariant (s _ (neg_mem v1)) _ ((p _).1 (n (exp (ad D.L ℝ v) *ᵥ w) (by rw [e, ← (exp_ad_intertwines_ad v).monoElt, q, mulVec_zero])))
    rwa [mulVec_mulVec, ad_neg, mul_eq_one_comm.1 (exp_mul_exp_neg _), one_mulVec, ← p] at this).1).exists
  have r : ∀ z, ad D.L ℝ b *ᵥ z = 0 → permutationTags z ∈ degreeBlock U ⊓ LinearMap.ker (D.complexAdjoint y).mulVecLin := fun z e =>
    ⟨cast_mem_span_of_mem ((p z).1 (hBSpec z e)), (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.ad_ofReal_mulVec_ofReal y z).trans (by
      rw [← neg_neg (ad D.L ℝ y), ← hAdCube, pow_succ', ← mul_neg, ← mulVec_mulVec, n1 z e, mulVec_zero]; rfl)⟩
  refine ⟨b, hBMem, hBKer, fun v q => ?_⟩
  rw [FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.eq_re_add_I_im2 v, mulVec_add, mulVec_smul, FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.ad_ofReal_mulVec_ofReal, FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.ad_ofReal_mulVec_ofReal] at q
  have := add_mem (r _ ((FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.re_ofReal_add_I _ _).symm.trans (by rw [q, map_zero]))) (Submodule.smul_mem _ I
    (r _ ((FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.im_ofReal_add_I _ _).symm.trans (by rw [q, map_zero]))))
  rwa [← FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.eq_re_add_I_im2 v] at this
theorem ad_eq_zero_of_centralizes (G : GeneralPosition2 D U t y) (h : a ∈ degreeBlock U) (k : ∀ u ∈ U, ad D.L ℂ (permutationTags (countable_algebraicClosure_rat u)) *ᵥ a = 0)
    (e : ad D.L ℂ (permutationTags (countable_algebraicClosure_rat (matrixCentralizer t))) *ᵥ b = 0) : ad D.L ℂ a *ᵥ b = 0 := by
  have hAdKerMap : ∀ (φ : ℂ →ₗ[ℚ] ℚ) u v, ad D.L ℂ (permutationTags (countable_algebraicClosure_rat u)) *ᵥ v = 0 → ad D.L ℚ u *ᵥ (φ ∘ v) = 0 := fun φ u v e => funext fun i => by
    have := congrArg φ (congrFun e i)
    rw [ad_complexify, ad_rat_cast_real] at this
    simpa [mulVec, dotProduct, realMatrix, ← Rat.smul_def] using this
  exact map_mem_of_generators_mem2 ((mulVecBilin ℂ ℂ).flip b ∘ₗ adLinear D.L ℂ) (U := U ⊓ D.lieCenter U) (W := ⊥) (fun u m => map_mem_of_generators_mem2 (mulVecLin _)
    (U := LinearMap.ker (ad D.L ℚ (matrixCentralizer t)).mulVecLin) (W := ⊥) (fun w r => (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.ad_ofReal_mulVec_ofReal u w).trans (by
      rw [show ad D.L ℝ u *ᵥ w = 0 from bracket_mem_of_generators (W := ⊥) (fun x a z c => by
        rw [G.2.2.2.1 x a.1 (fun a' q => by rw [ad_mul_vec_antisymm, mem_centralizer_iff2.1 a.2 a' q, neg_zero]) z c]
        exact funext fun _ => Rat.cast_zero) u m w r]
      rfl)) (mem_rationalSpan_iff_forall_functional.2 fun φ => hAdKerMap φ _ b e)) (mem_rationalSpan_iff_forall_functional.2 fun φ => ⟨mem_rationalSpan_iff_forall_functional.1 h φ, mem_centralizer_iff2.2 fun u m => hAdKerMap φ u a (k u m)⟩)
theorem eq_zero_of_killing_orthogonal2 (o : D.TorsionMatrixCompatibility U y) (h : a ∈ degreeBlock U) (k : ∀ u ∈ U, permutationTags (countable_algebraicClosure_rat u) ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ a = 0) : a = 0 :=
  funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => Rat.cast_eq_zero.1 (congrFun (killing_nondegenerate_on_real_span o _
    (cast_mem_realSpan (mem_rationalSpan_iff_forall_functional.1 h φ)) (killing_orthogonal_extends_to_real_span fun u m => by
      have := congrArg φ (k u m)
      rw [dotProduct_mulVec, show permutationTags (countable_algebraicClosure_rat u) ᵥ* killingMatrix2 D.L ℂ = fun i => ((u ᵥ* killingMatrix2 D.L ℚ) i : ℂ) from funext fun i => by
        simp [permutationTags, countable_algebraicClosure_rat, killingMatrix2, vecMul, dotProduct]] at this
      rw [killing_symm, dotProduct_mulVec]
      simpa [dotProduct, ← Rat.smul_def] using this)) i)

end PureShimura2.TangentSymplecticCorrespondence.Q
