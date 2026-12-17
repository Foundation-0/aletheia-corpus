/- Reading edition
Proves closure properties of weight-supported nilpotent coordinates and adapted charts,
identifies the generic fiber via translated frames, and assembles chart-filling statements
from frame rigidity and lattice inputs.
-/

import P.PureShimura.F.FrameRigidityAndPolynomialMaps
import P.PureShimura.Z.ZilberPinkReductionStatementsPart3
import P.PureShimura.F.FrobeniusLiftAndBoundLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.Q
open Matrix Complex PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits PureShimura2.LatticeModel.K PureShimura2.L Filter Topology
variable {D : Datum2} {s : TaggedSlotIndex} {E : Frame2 s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q : SquareMatrix s.s.N ℂ} {x y : Vec2 D.n ℝ}
  {Z Z' a : Vec2 s.s.N ℂ} {Λ : FiniteGrowthAlgebra.AuxVar2 s.l} {U : RationalSubspace D.n} {t : Vec2 D.n ℤ}

theorem activeKeys_neg2 (h : ActiveKeysBounded s.H s.μ Λ Z) : ActiveKeysBounded s.H s.μ Λ (-Z) := fun i e => h i (neg_ne_zero.1 e)
theorem activeKeysBounded_add (h : ActiveKeysBounded s.H s.μ Λ Z) (k : ActiveKeysBounded s.H s.μ Λ Z') : ActiveKeysBounded s.H s.μ Λ (Z + Z') :=
  IsIrreducibleClosed.add (H := s.H) (S := {v | v ⬝ᵥ s.μ = -1 ∧ v ∈ Λ}) h k
theorem mulVec_mem_weightSupported (h : SubFamily s.H Λ q) (k : a ∈ perm2 s Λ) : q *ᵥ a ∈ perm2 s Λ :=
  show IsIrreducibleClosed s.H Λ (q *ᵥ a) from h.modularAction (show IsIrreducibleClosed s.H Λ a from k) fun _ b _ c => Λ.add_mem b c
theorem projector_mulVec_activeKeys (k : a ∈ perm2 s Λ) : ActiveKeysBounded s.H s.μ Λ (adjointProjector s.H s.μ ℂ *ᵥ a) :=
  supported_of_projector_mulVec (by rw [mulVec_mulVec, SubmoduleModel]) (mulVec_mem_weightSupported (diagonal_weightSupported Λ.zero_mem _) k)
theorem compatLocus_iff : compatLocus s Λ a ↔ ∀ Z, ActiveKeysBounded s.H s.μ Λ Z → adjointProjector s.H s.μ ℂ *ᵥ ex s.H (-Z) *ᵥ a ∈ perm2 s Λ :=
  forall₂_congr fun Z _ => forall_congr' fun i => by
    rw [adjointProjector, mulVec_diagonal]; split_ifs with h <;> simp [h]
theorem compatLocus_mulVec (h : isLatticeAutomorphism s.H Λ q) (f : isWeightTriangular s.H s.μ q) (k : compatLocus s Λ a) : compatLocus s Λ (q *ᵥ a) := compatLocus_iff.2 fun Z l i n => by
  by_contra c
  obtain ⟨P, e⟩ := (((Poly2.poly_id.smul (-1)).ex (.const (q *ᵥ a))).ratio_scalar_descends (adjointProjector s.H s.μ ℂ)).ev i
  simp only [neg_one_smul] at e
  refine n ((e Z).symm.trans (one_smul ℂ Z ▸ congrFun ((AnalyticOnNhd.eval_linearMap (LinearMap.toSpanSingleton ℂ _ Z)
    P).eq_of_eventuallyEq analyticOnNhd_const (Eventually.mono (nhdsWithin_univ (0 : ℂ) ▸ eventually_isUnit_det
      (g := fun z : ℂ => ex s.H (-(z • Z)) * q) ((continuous_adExp.comp (by fun_prop)).mul continuous_const).continuousWithinAt (by
        simpa only [zero_smul, neg_zero, exp_zero2, one_mul] using (hRelation3 s).isUnit_lift_of_lowerTriangular h f)) fun z u => (e (z • Z)).trans ?_)) 1))
  have b := bounded_mul4 ((hRelation3 s).exp_isLatticeAutomorphism (activeKeys_neg2 (activeKeys_smul l z))) h
  obtain ⟨W, ⟨w, g⟩, -⟩ := (hRelation3 s).hundred_le_lam b u
  have := projector_mulVec_activeKeys (mulVec_mem_weightSupported (bounded_mul4 b ((hRelation3 s).exp_isLatticeAutomorphism w)).2 (compatLocus_iff.1 k W w))
  rw [mulVec_mulVec, mulVec_mulVec, ((hRelation3 s).lowerTriangular_iff_projector.1 g).1, mulVec_mulVec, mul_assoc, mul_assoc, (exp_homogeneous_and_mul_neg_eq_one (ad_cube_eq_zero_of_activeKeys w)).2, mul_one,
    ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact by_contra fun n => c (this i n).2
theorem frame_offset_unique (p : productCoeff s E Z x) (p' : productCoeff s E Z' x) (l : ActiveKeysBounded s.H s.μ ⊤ Z) (l' : ActiveKeysBounded s.H s.μ ⊤ Z') : Z = Z' := by
  obtain ⟨q, -, f, e⟩ := exists_automorphism_of_frames (productCoeff_exp_neg_mul_iff.2 p) (productCoeff_exp_neg_mul_iff.2 p')
  obtain ⟨-, ⟨S, h⟩, -⟩ := productCoeff_zero_iff2.1 (productCoeff_exp_neg_mul_iff.2 p)
  have := (hRelation3 s).projector_mulVec_mulVec_h_eq_zero f
  have k : (q * (ex s.H (-Z) * E) : Matrix _ _ ℂ) = ex s.H (-Z' + Z) * (ex s.H (-Z) * E) := e.symm.trans (by
    rw [← Matrix.mul_assoc, ← (hRelation3 s).ex_add (activeKeysBounded_add (activeKeys_neg2 l') l) (activeKeys_neg2 l), add_neg_cancel_right])
  rwa [← h.e_mul_s_mul (hRelation3 s).h, mulVec_mulVec _ q, k, ← mulVec_mulVec, h.e_mul_s_mul, (hRelation3 s).exp_mulVec_gradingElement (activeKeysBounded_add (activeKeys_neg2 l') l), mulVec_add, (hRelation3 s).projector_mulVec_h_eq_zero, zero_add, projector_mulVec_of_supported (activeKeysBounded_add (activeKeys_neg2 l') l),
    neg_add_eq_zero, eq_comm] at this
theorem span_reduceInteger_eq_degreeBlock : Submodule.span ℂ (permutationTags '' (project2 U : Set (Vec2 D.n ℝ))) = degreeBlock U := le_antisymm (Submodule.span_le.2
  (Set.image_subset_iff.2 fun _ a => mem_rationalSpan_iff_forall_functional.2 fun φ => mem_real_span_iff_rho_add_central.1 a (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)))
  (Submodule.span_mono (Set.image_subset_iff.2 fun _ a => ⟨_, cast_mem_realSpan a, rfl⟩))
theorem mem_genericFiber_of_mem_block (G : GeneralPosition2 D U t y) {v : Vec2 D.n ℂ} (m : v ∈ degreeBlock U) : v ∈ compatibleVectors D U t y := by
  have k : ∀ (b : Vec2 D.n ℝ) (W : Submodule ℂ (Vec2 D.n ℂ)), (∀ u ∈ U, permutationTags (ad D.L ℝ b *ᵥ countable_algebraicClosure_rat u) ∈ W) → ∀ v ∈ degreeBlock U,
      ad D.L ℂ (permutationTags b) *ᵥ v ∈ W := fun b W h v m => (Submodule.span_le (p := W.comap (ad D.L ℂ (permutationTags b)).mulVecLin)).2
    (Set.image_subset_iff.2 fun u a => by
      rw [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, ad_complexify, ← complexify_mulVec2]; exact h u a) m
  refine ⟨(congrArg (ad D.L ℂ · *ᵥ v) (funext fun i => by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer])).trans (k (countable_algebraicClosure_rat (matrixCentralizer t)) ⊥ (fun u a => by
    rw [ad_cast_mulVec_cast, G.2.2.1 u a]; exact funext fun i => by simp [permutationTags, countable_algebraicClosure_rat]) v m), fun x n => ?_⟩
  have := k x _ fun u a => span_reduceInteger_eq_degreeBlock.le (Submodule.subset_span ⟨_, (compatible_of_mem_slice (compatible_of_admissible G.1) n).2.2 u a, rfl⟩)
  rw [span_reduceInteger_eq_degreeBlock, FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.holoProj_mulVec_eq]
  exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (this v m)) (this _ (this v m)))
theorem adjointProjector_mul_pm_eq (p : productCoeff s E 0 x) (v : Vec2 D.n ℂ) : adjointProjector s.H s.μ ℂ *ᵥ E *ᵥ D.pm x *ᵥ v = adjointProjector s.H s.μ ℂ *ᵥ E *ᵥ v ∧
    (adjointProjector s.H s.μ ℂ *ᵥ E *ᵥ v = 0 → D.pm x *ᵥ v = 0) := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := productCoeff_zero_iff2.1 p
  obtain ⟨a, b⟩ := (mem_upper_iff (h.finalCost m)).1 u
  rw [← projector_scaling_spec.2.1, lowerProj_absorb_iff_upperProj, projector_scaling_spec.2.2] at a
  refine ⟨by rw [pm_eq_lowerProj, (h.mul_scaling_components_comm _ _).2, mulVec_mulVec, b], fun e => (smul_eq_zero.1 ((FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.adjoint_holoProj_eigen
    (connectedComponentIn_subset _ _ m) v).symm.trans ((h.ker _).1 ?_ x m))).resolve_left (neg_ne_zero.2 I_ne_zero)⟩
  rw [pm_eq_lowerProj, (h.mul_scaling_components_comm _ _).2, ← a, ← mulVec_mulVec, e, mulVec_zero]
theorem jacobian_det_ne_zero_of_relations (A : IsAdaptedChartData s U t y Λ E) (l : ActiveKeysBounded s.H s.μ Λ Z) (p : productCoeff s E Z x) (n : x ∈ D.subspaceSlice U y) (b : Vec2 D.n ℂ) :
    D.pm x *ᵥ b ∈ degreeBlock U ↔ adjointProjector s.H s.μ ℂ *ᵥ ex s.H (-Z) *ᵥ E *ᵥ b ∈ perm2 s Λ := by
  have k := adjointProjector_mul_pm_eq (productCoeff_exp_neg_mul_iff.2 p)
  simp only [← mulVec_mulVec] at k
  refine ⟨fun c i e => (projector_mulVec_activeKeys (mulVec_mem_weightSupported ((hRelation3 s).exp_isLatticeAutomorphism (activeKeys_neg2 l)).2 (A.2.2.le ⟨_, mem_genericFiber_of_mem_block A.1 c, rfl⟩)) i (by
    rwa [(k b).1])).2, fun c => ?_⟩
  obtain ⟨b', g, e⟩ := A.2.2.ge (mulVec_mem_weightSupported ((hRelation3 s).exp_isLatticeAutomorphism l).2 c)
  rw [sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans ((k (b - b')).2 (by
    rw [mulVec_sub, mulVec_sub, mulVec_sub, e, mulVec_mulVec _ (ex s.H (-Z)) (ex s.H Z), (hRelation3 s).ex_neg_mul_ex l, one_mulVec,
      mulVec_mulVec _ (adjointProjector _ _ _) (adjointProjector _ _ _), SubmoduleModel, sub_self])))]
  exact span_reduceInteger_eq_degreeBlock.le (g.2 x n)
theorem adaptedChart_mul (A : IsAdaptedChartData s U t y Λ E) (h : isLatticeAutomorphism s.H Λ q) (f : isWeightTriangular s.H s.μ q) : IsAdaptedChartData s U t y Λ (q * E) :=
  ⟨A.1, frame_mul_automorphism A.2.1 h.1 f, Set.Subset.antisymm (Set.forall_mem_image.2 fun b m => mulVec_mulVec b q E ▸
    mulVec_mem_weightSupported h.2 (A.2.2.le ⟨b, m, rfl⟩)) fun a m => (A.2.2.ge (mulVec_mem_weightSupported (nonsing_inv h).2 m)).imp fun b e => ⟨e.1, by
      rw [← mulVec_mulVec, e.2, mulVec_mulVec, mul_nonsing_inv _ (bounded_det2 h), one_mulVec]⟩⟩
theorem exists_iterated_contraction (p : productCoeff s E 0 y) : ∃ n, ActiveKeysBounded s.H (-s.μ) ⊤ n ∧ isWeightTriangular s.H s.μ (ex s.H n) ∧ ex s.H n *ᵥ scaledGradingVec s = E *ᵥ permutationTags y ∧
    n = -I • (scaledGradingVec s - E *ᵥ permutationTags y) := by
  have u := (productCoeff_zero_iff2.1 p).2.2
  have l : ActiveKeysBounded s.H (-s.μ) ⊤ (-I • (scaledGradingVec s - E *ᵥ permutationTags y)) := fun i e => supported_of_projector_mulVec (Λ := ⊤) (upper_iff_projection_fixed.1 u) (fun _ _ => trivial) i
    (right_ne_zero_of_mul e)
  have e : ex s.H (-I • (scaledGradingVec s - E *ᵥ permutationTags y)) *ᵥ scaledGradingVec s = E *ᵥ permutationTags y := by
    have w := u.wt projector_scaling_spec.1
    generalize scaledGradingVec s = c at w ⊢
    rw [iSmulAd, smul_mulVec] at w
    have w' : ad s.H.L ℂ (-I • (c - E *ᵥ permutationTags y)) *ᵥ c = -(c - E *ᵥ permutationTags y) := by
      rw [ad_mul_vec_antisymm, mulVec_smul, neg_smul, neg_neg, w]
    rw [ex, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w', mulVec_neg, ad_smul, smul_mulVec,
      ad_mulVec_self, smul_zero, neg_zero, smul_zero, add_zero, neg_sub, add_sub_cancel]
  have a := (hRelation3 s).neg2.exp_isLatticeAutomorphism l
  exact ⟨_, l, (weightTriangular_iff_upper a.1.2 (mul_nonsing_inv _ (bounded_det2 a))).2 (e.symm ▸ u), e, rfl⟩
theorem chart2 (ch : N.BoundedFrobeniusPrime) (p : productCoeff s E 0 y) (e : E *ᵥ permutationTags y = scaledGradingVec s) (m : x ∈ D.X) :
    ActiveKeysBounded s.H s.μ ⊤ (E *ᵥ D.co y x) ∧ productCoeff s E (E *ᵥ D.co y x) x := by
  obtain ⟨k, ⟨S, h⟩, u⟩ := productCoeff_zero_iff2.1 p
  obtain ⟨c1, c2, -⟩ := ((ch D).1 y k).2 x m
  have l : ActiveKeysBounded s.H s.μ ⊤ (E *ᵥ D.co y x) := supported_of_projector_mulVec (by
    rw [← projector_scaling_spec.2.2, ← e, ← (h.mul_scaling_components_comm _ _).2, ← pm_eq_lowerProj, c1]) fun _ _ => trivial
  refine ⟨l, (h.frame_iff_lift_rel u k (exp_homogeneous_and_mul_neg_eq_one (ad_cube_eq_zero_of_activeKeys l)).1 (exp_homogeneous_and_mul_neg_eq_one (ad_cube_eq_zero_of_activeKeys l)).2).2 ?_⟩
  rw [N.movesTo, lift_mulVec, h.isFormula_set_eq k, sub_self, add_zero, show S *ᵥ _ = D.e2 (D.co y x) *ᵥ S *ᵥ E *ᵥ permutationTags y by
    simp only [ex, Datum2.e2, Ring.inverse_eq_inv', add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h.as,
      mulVec_add, mulVec_smul], h.isFormula_set_eq k]
  exact c2
theorem binaryEquiv (ch : N.BoundedFrobeniusPrime) (overflow_le_bucket_capacity : F.SpecialLieStructure) (A : IsAdaptedChartData s U t y Λ E) : ∃ k, isLatticeAutomorphism s.H Λ k ∧ isWeightTriangular s.H s.μ k ∧ (k * E) *ᵥ permutationTags y = scaledGradingVec s ∧
    ∀ x ∈ D.X, x ∈ D.subspaceSlice U y ↔ ActiveKeysBounded s.H s.μ Λ ((k * E) *ᵥ D.co y x) := by
  obtain ⟨n, l, f, e, d⟩ := exists_iterated_contraction A.2.1
  have n1 : IsIrreducibleClosed s.H Λ (hRelation3 s).h := fun i b => (show s.H.wt i = 0 from (hRelation3 s).gradingElement_weight_zero i b) ▸ Λ.zero_mem
  have hLatticeMem : IsIrreducibleClosed s.H Λ (E *ᵥ permutationTags y) := A.2.2.le ⟨_, mem_genericFiber_of_mem_block A.1 (span_reduceInteger_eq_degreeBlock.le (Submodule.subset_span ⟨y, A.1.1.2.2, rfl⟩)), rfl⟩
  have hLatticeMemN : IsIrreducibleClosed s.H Λ n := by rw [d, sub_eq_add_neg]; exact ((n1.smul I).add hLatticeMem.neg2).smul _
  have a := (hRelation3 s).neg2.exp_isLatticeAutomorphism (Λ := Λ) fun i b => ⟨(l i b).1, hLatticeMemN i b⟩
  have B := adaptedChart_mul A (nonsing_inv a) (inv10 f (bounded_det2 a))
  have c : ((ex s.H n)⁻¹ * E) *ᵥ permutationTags y = scaledGradingVec s := by
    rw [← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (bounded_det2 a), one_mulVec]
  refine ⟨_, nonsing_inv a, inv10 f (bounded_det2 a), c, fun x m => ?_⟩
  have c1 := (((ch D).1 y B.2.1.1).2 x m).1
  have w := jacobian_det_ne_zero_of_relations B (Z := 0) (fun _ e => (e rfl).elim) B.2.1 ⟨B.2.1.1, by simp⟩ (D.co y x)
  rw [c1, neg_zero, exp_zero2, one_mulVec, projector_mulVec_of_supported (chart2 ch B.2.1 c m).1] at w
  rw [(overflow_le_bucket_capacity D U y (compatible_of_admissible A.1.1)).2.2.2.2.2.1 x m]
  exact ⟨fun b i e => ⟨((chart2 ch B.2.1 c m).1 i e).1, w.1 b.1 i e⟩, fun b => ⟨w.2 fun i e => (b i e).2, _, c1⟩⟩
variable (s Λ) in
def boundedSublattice : Submodule ℂ (Vec2 s.s.N ℂ) := Pi.spanSubset ℂ {i | s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ}
theorem mem_spanSubset_iff_activeKeys : Z ∈ boundedSublattice s Λ ↔ ActiveKeysBounded s.H s.μ Λ Z := Pi.mem_spanSubset_iff.trans (forall_congr' fun _ => not_imp_comm)

theorem chartFillsSpecialLocus_of_inputs (ch : N.BoundedFrobeniusPrime) (overflow_le_bucket_capacity : F.SpecialLieStructure) (monoElt : EquivariantFiberLiftExists) : ChartFillsSpecialLocus := fun D s U t y Λ E A => by
  obtain ⟨k, a, f, c, w⟩ := binaryEquiv ch overflow_le_bucket_capacity A
  have B := adaptedChart_mul A a f
  have o := compatible_of_admissible A.1.1
  have m := A.2.1.1
  refine ⟨?_, ?_, ((eventually_isUnit_det (g := fun x => ex s.H (-((k * E) *ᵥ D.co y x)) * k) ((((continuous_adExp.comp (continuous_const.matrix_mulVec
    continuous_id).neg).mul continuous_const).continuousAt.comp_continuousWithinAt ((((ch D).1 y m).1 y m).mono
      fun _ h => h.1))) ?_).and self_mem_nhdsWithin).mono fun x b => leadingCoefficientSpace (bounded_mul4 ((hRelation3 s).exp_isLatticeAutomorphism (activeKeys_neg2 ((w x b.2.1).1 b.2))) a)
        b.1 (by rw [Matrix.mul_assoc]; exact productCoeff_exp_neg_mul_iff.2 (chart2 ch B.2.1 c b.2.1).2)⟩
  · obtain ⟨γ, g, h⟩ := monoElt D s E y A.2.1 Λ 0 U y o fun Z v l b => (controlAssignment_mul (E := k * E) (nonsing_inv a) (inv10 f (bounded_det2 a)) Z v l (by
      rwa [nonsing_inv_mul_cancel_left _ _ (bounded_det2 a)])).mono fun z ⟨W, d, e⟩ => ⟨1, one_mem _, _, (w _ e.1).2
        (frame_offset_unique e (chart2 ch B.2.1 c e.1).2 (activeKeys_top d) (chart2 ch B.2.1 c e.1).1 ▸ d), (EntrywiseAnalyticAt.P.arithmeticAction_one_apply _).symm⟩
    obtain rfl : γ = 1 := Units.ext (Matrix.ext fun i j => sub_eq_zero.1 (zero_dvd_iff.1 ((mem_principalCongruence_iff.1 g).2 i j)))
    simpa only [EntrywiseAnalyticAt.P.arithmeticAction_one_apply, Set.image_id'] using h
  · have z := jacobian_det_ne_zero_of_relations A (Z := 0) (fun _ e => (e rfl).elim) A.2.1 ⟨m, by simp⟩
    simp only [neg_zero, exp_zero2, one_mulVec] at z
    rw [← (overflow_le_bucket_capacity D U y o).2.2.2.2.2.2.1, show negOneWeightCard s Λ = Module.finrank ℂ (boundedSublattice s Λ) from Pi.dim_spanSubset.symm]
    refine (LinearEquiv.ofBijective (((adjointProjector s.H s.μ ℂ).mulVecLin ∘ₗ E.mulVecLin).restrict (p := D.slice U y) (q := boundedSublattice s Λ)
      fun v b => mem_spanSubset_iff_activeKeys.2 (projector_mulVec_activeKeys (A.2.2.le ⟨v, mem_genericFiber_of_mem_block A.1 b.1, rfl⟩))) ⟨(injective_iff_map_eq_zero _).2 ?_,
        fun ⟨Z, l⟩ => ?_⟩).finrank_eq.symm
    · rintro ⟨_, b, v, rfl⟩ e
      exact Subtype.ext ((adjointProjector_mul_pm_eq A.2.1 v).2 ((adjointProjector_mul_pm_eq A.2.1 v).1.symm.trans (congrArg Subtype.val e)))
    obtain ⟨b, g, rfl⟩ := A.2.2.ge fun i e => (mem_spanSubset_iff_activeKeys.1 l i e).2
    exact ⟨⟨_, span_reduceInteger_eq_degreeBlock.le (g.2 y ⟨m, by simp⟩), b, rfl⟩, Subtype.ext ((adjointProjector_mul_pm_eq A.2.1 b).1.trans (projector_mulVec_of_supported (mem_spanSubset_iff_activeKeys.1 l)))⟩
  simpa only [frame_offset_unique (chart2 ch B.2.1 c m).2 B.2.1 (chart2 ch B.2.1 c m).1 fun _ e => (e rfl).elim, neg_zero, exp_zero2, one_mul]
    using (hRelation3 s).isUnit_lift_of_lowerTriangular a f

theorem adapted_chart_statement_of_inputs (ch : N.BoundedFrobeniusPrime) (overflow_le_bucket_capacity : F.SpecialLieStructure) : WeightSupportKernelCharacterization := fun D s U t y Λ E A a => by
  obtain ⟨k, b, f, c, w⟩ := binaryEquiv ch overflow_le_bucket_capacity A
  have B := adaptedChart_mul A b f
  obtain ⟨-, ⟨S, h⟩, -⟩ := productCoeff_zero_iff2.1 A.2.1
  refine ⟨fun m => ⟨?_, fun Z l i _ => mulVec_mem_weightSupported ((hRelation3 s).exp_isLatticeAutomorphism (activeKeys_neg2 l)).2 m i⟩, fun ⟨e, n⟩ => A.2.2.le
    ⟨S *ᵥ a, ⟨by rw [h.as, e, mulVec_zero], fun x m => span_reduceInteger_eq_degreeBlock.ge ((jacobian_det_ne_zero_of_relations B ((w x m.1).1 m) (chart2 ch B.2.1 c m.1).2 m _).2 ?_)⟩,
      h.e_mul_s_mul a⟩⟩
  · obtain ⟨v, g, rfl⟩ := A.2.2.ge m
    rw [← h.ad_intertwine3, g.1, mulVec_zero]
  rw [← mulVec_mulVec (S *ᵥ a), h.e_mul_s_mul]
  exact compatLocus_iff.1 (compatLocus_mulVec b f n) _ ((w x m.1).1 m)
theorem Poly2.det {N n : ℕ} {ι : Type} {M : Vec2 N ℂ → ι → SquareMatrix n ℂ} (h : ∀ i a, Poly2 (M · i a)) : Poly2 fun Z i => (M Z i).det := fun i =>
  (congrArg (· ∈ _) (funext fun Z => by simp only [det_apply', Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]; rfl)).mp
    (sum_mem fun (σ : Equiv.Perm (Fin n)) (_ : σ ∈ Finset.univ) => mul_mem (intCast_mem _ (Equiv.Perm.sign σ))
      (prod_mem fun a (_ : a ∈ Finset.univ) => h i (σ a) a))
theorem adjugate_projector_translate (l : ActiveKeysBounded s.H s.μ Λ Z) : (liftToGenericFiber s.H s.μ (q * ex s.H (-Z))).adjugate *ᵥ adjointProjector s.H s.μ ℂ *ᵥ (q * ex s.H (-Z)) *ᵥ (hRelation3 s).h =
    (liftToGenericFiber s.H s.μ q).adjugate *ᵥ adjointProjector s.H s.μ ℂ *ᵥ q *ᵥ (hRelation3 s).h + (liftToGenericFiber s.H s.μ q).det • -Z := by
  rw [liftToGenericFiber, mul_assoc, mul_assoc, (hRelation3 s).ex_mul_adjointProjector (activeKeys_neg2 l), ← mul_assoc, ← liftToGenericFiber, ← mulVec_mulVec, (hRelation3 s).exp_mulVec_gradingElement (activeKeys_neg2 l),
    mulVec_add, mulVec_add, mulVec_add, ← congrArg (q *ᵥ ·) (projector_mulVec_of_supported (activeKeys_neg2 l)), mulVec_mulVec (-Z), mulVec_mulVec (-Z),
    ← mul_assoc, ← lift_mul_projector_eq.1, ← mulVec_mulVec (-Z), projector_mulVec_of_supported (activeKeys_neg2 l), mulVec_mulVec (-Z), adjugate_mul, smul_mulVec, one_mulVec]
theorem polynomial_vanishing_compatLocus : ZariskiDenseSupportTransfer := by
  intro s Λ q T a hT hTSub b m
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℂ (Vec2 s.s.N ℂ), ∀ z, z ∈ perm2 s Λ ↔ z ∈ W := ⟨Pi.spanSubset ℂ {i | s.H.wt i ∈ Λ}, fun _ =>
    (Pi.mem_spanSubset_iff.trans (forall_congr' fun _ => not_imp_comm)).symm⟩
  have lw : ∀ Z, ActiveKeysBounded s.H s.μ Λ Z → Z ∈ W := fun Z l => (hW Z).1 fun i e => (l i e).2
  have hExtend : ∀ F, Poly2 F → (∀ Z ∈ T, F Z ∈ W) → ∀ Z, ActiveKeysBounded s.H s.μ Λ Z → F Z ∈ W := fun F f k Z l => (hW _).1 fun i n => by
    obtain ⟨P, e⟩ := f.ev i
    exact by_contra fun c => n ((e Z).symm.trans (hTSub P (fun Z t => (e Z).trans (by_contra fun n =>
      c ((hW _).2 (k Z t) i n))) Z l))
  have A : isLatticeAutomorphism s.H ⊤ q := ⟨a, fun _ _ _ => trivial⟩
  have hProjExp : ∀ v, Poly2 fun Z => adjointProjector s.H s.μ ℂ *ᵥ ex s.H (-Z) *ᵥ v := fun v => by
    simpa only [neg_one_smul] using ((Poly2.poly_id.smul (-1)).ex (.const v)).ratio_scalar_descends (adjointProjector s.H s.μ ℂ)
  replace hT : ∀ Z ∈ T, ActiveKeysBounded s.H s.μ Λ Z ∧ ∃ Z' F, ActiveKeysBounded s.H s.μ Λ Z' ∧ isLatticeAutomorphism s.H ⊤ F ∧ isWeightTriangular s.H s.μ F ∧
      ex s.H (-Z) * q⁻¹ = F * ex s.H (-Z') := fun Z t => by
    obtain ⟨l, Z', l', f⟩ := hT Z t
    have c := bounded_mul4 (bounded_mul4 ((hRelation3 s).exp_isLatticeAutomorphism (activeKeys_top (activeKeys_neg2 l'))) A) ((hRelation3 s).exp_isLatticeAutomorphism (activeKeys_top l))
    exact ⟨l, Z', _, l', nonsing_inv c, inv10 f (bounded_det2 c), by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv (exp_homogeneous_and_mul_neg_eq_one (ad_cube_eq_zero_of_activeKeys l)).2, mul_assoc,
        nonsing_inv_mul_cancel_right _ _ (bounded_det2 ((hRelation3 s).exp_isLatticeAutomorphism (activeKeys_neg2 l')))]⟩
  have s1 := hExtend (fun Z => (liftToGenericFiber s.H s.μ (ex s.H (-Z) * q⁻¹)).adjugate *ᵥ adjointProjector s.H s.μ ℂ *ᵥ (ex s.H (-Z) * q⁻¹) *ᵥ (hRelation3 s).h) (by
    simp only [← cramer_eq_adjugate_mulVec, ← mulVec_mulVec]
    refine Poly2.det (M := fun Z i => updateCol _ i _) fun i c j => ?_
    simp only [updateCol_apply]
    split_ifs
    · exact hProjExp _ c
    · refine (congrArg (· ∈ _) (funext fun Z => ?_)).mp (((hProjExp (q⁻¹ *ᵥ adjointProjector s.H s.μ ℂ *ᵥ Pi.single j 1)).add
        (.const ((1 - adjointProjector s.H s.μ ℂ) *ᵥ Pi.single j 1))) c)
      simp only [mulVec_mulVec, ← add_mulVec]
      simp only [mulVec_single_one, liftToGenericFiber, mul_assoc, col_apply]) fun Z t => by
    obtain ⟨-, Z', F, l, -, f, e⟩ := hT Z t
    simp only [e, adjugate_projector_translate l, (hRelation3 s).projector_mulVec_mulVec_h_eq_zero f, mulVec_zero, zero_add]
    exact W.smul_mem _ (neg_mem (lw _ l))
  refine compatLocus_iff.2 fun Z l => (hW _).2 (hExtend _ (hProjExp b) (fun Z t => ?_) Z l)
  obtain ⟨l, Z', F, l', c, f, e⟩ := hT Z t
  have u := (isUnit_iff_isUnit_det _).1 ((hRelation3 s).isUnit_lift_of_lowerTriangular c f)
  have hProjAbsorb : ∀ v, adjointProjector s.H s.μ ℂ *ᵥ F *ᵥ adjointProjector s.H s.μ ℂ *ᵥ v = adjointProjector s.H s.μ ℂ *ᵥ F *ᵥ v := fun v => by
    rw [mulVec_mulVec, mulVec_mulVec, ((hRelation3 s).lowerTriangular_iff_projector.1 f).1, mulVec_mulVec]
  have s2 : ∀ V, ActiveKeysBounded s.H s.μ Λ V → (liftToGenericFiber s.H s.μ F).adjugate *ᵥ V ∈ W := fun V k => by
    have d : adjointProjector s.H s.μ ℂ *ᵥ ad s.H.L ℂ V *ᵥ F *ᵥ (hRelation3 s).h = V := by
      obtain ⟨X, rfl⟩ := mulVec_surjective_iff_isUnit.2 c.1.1 V
      rw [← harm.monoElt c.1.2, ← hProjAbsorb, ad_mul_vec_antisymm, TaggedIndex.ad_gradingElement, show adjointProjector s.H s.μ ℂ *ᵥ -(weightDiagonal2 s.H s.μ ℂ *ᵥ X) = adjointProjector s.H s.μ ℂ *ᵥ X from
        funext fun i => by
        simp only [adjointProjector, weightDiagonal2, mulVec_diagonal, Pi.neg_apply]; split_ifs with h <;> simp [h], hProjAbsorb, projector_mulVec_of_supported k]
    have := W.closed_of_finiteDimensional.mem_of_tendsto (b := 𝓝[≠] (0 : ℂ)) ((show Continuous fun z : ℂ =>
      (liftToGenericFiber s.H s.μ (ex s.H (z • V) * F)).adjugate *ᵥ (V + z • (2 : ℂ)⁻¹ • adjointProjector s.H s.μ ℂ *ᵥ ad s.H.L ℂ V ^ 2 *ᵥ F *ᵥ (hRelation3 s).h) by
        have := continuous_adExp (s := s)
        unfold liftToGenericFiber; fun_prop).continuousWithinAt (x := 0)) (eventually_nhdsWithin_of_forall fun z n => by
      have := s1 _ (activeKeys_neg2 (activeKeysBounded_add (activeKeys_smul k z) (activeKeys_neg2 l)))
      simp only [neg_neg, (hRelation3 s).ex_add (activeKeys_smul k z) (activeKeys_neg2 l), mul_assoc, e] at this
      rw [← mul_assoc, adjugate_projector_translate l', W.add_mem_iff_left (W.smul_mem _ (neg_mem (lw _ l')))] at this
      refine (W.smul_mem_iff n).1 ((congrArg (· ∈ W) ((congrArg _ ?_).trans (mulVec_smul _ _ _))).mp this)
      simp only [← mulVec_mulVec, ex, Ring.inverse_eq_inv', ad_smul, smul_pow, add_mulVec, one_mulVec, smul_mulVec,
        mulVec_add, mulVec_smul, (hRelation3 s).projector_mulVec_mulVec_h_eq_zero f, d]
      module)
    simpa only [zero_smul, exp_zero2, one_mul, add_zero, SetLike.mem_coe] using this
  obtain ⟨v, n, k⟩ := (Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 fun v n => by
      have g := projector_mulVec_activeKeys ((hW v).2 n)
      rw [Submodule.mem_comap, mulVecLin_apply, ← add_sub_cancel (adjointProjector s.H s.μ ℂ *ᵥ v) v, mulVec_add, ← show liftToGenericFiber s.H s.μ F *ᵥ
        (v - adjointProjector s.H s.μ ℂ *ᵥ v) = v - adjointProjector s.H s.μ ℂ *ᵥ v by
          simp only [liftToGenericFiber, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_sub, projector_mulVec_of_supported g]; abel,
        mulVec_mulVec (_ - _), adjugate_mul, smul_mulVec, one_mulVec]
      exact add_mem (s2 _ g) (W.smul_mem _ (sub_mem n (lw _ g))))
    (Submodule.equivMapOfInjective (liftToGenericFiber s.H s.μ F).adjugate.mulVecLin (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 (by rw [det_adjugate]; exact u.pow _))) W).finrank_eq.symm).ge
    ((hW _).1 (mulVec_mem_weightSupported ((hRelation3 s).exp_isLatticeAutomorphism (activeKeys_neg2 l')).2 m))
  rw [← nonsing_inv_mul_cancel_right q (ex s.H (-Z)) (bounded_det2 A), e, ← mulVec_mulVec, ← mulVec_mulVec, ← k, ← hProjAbsorb, mulVec_mulVec,
    mulVec_mulVec, ← lift_mul_projector_eq.2, mulVecLin_apply, mulVec_mulVec, mul_assoc, mul_adjugate, mul_smul_comm, mul_one, smul_mulVec]
  exact W.smul_mem _ (lw _ (projector_mulVec_activeKeys ((hW v).2 n)))

variable {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D C p} {P : CoordinateFamily e}
theorem exists_frame_of_height_bound {c x h} (a : FieldInequalityAt P c x h) : ∃ E, productCoeff e.toTaggedSlotIndex E 0 P.y ∧ P.E = h * E := by
  obtain ⟨-, -, Q, ⟨d, -, α, k, b, -, g⟩, -, E, o, f⟩ := a
  obtain ⟨⟨i, m, -⟩, r, -⟩ := c.fr _ _ _ o
  have := frame_isogeny_translate (s := e.toTaggedSlotIndex) (E' := E * normProduct.ratMatrixToComplex α) ⟨m, by rwa [neg_zero, exp_zero2, Matrix.one_mul]⟩ (admissible_inv k) (by
    rw [Matrix.mul_assoc, ← K.rat_cast_int_matrix_mulVec, admissible_mul_inv k, K.rat_cast_single_one, Matrix.mul_one])
  rw [b, ← rational_action_mul, admissible_inv_mul k, rational_action_one] at this
  exact ⟨_, this, by rw [← g, f, Matrix.mul_assoc]⟩
theorem adaptedChart_of_weight_data {b γ} {Λ : FiniteGrowthAlgebra.AuxVar2 e.l} (B : ExpansionTermIndex P b γ) (G : GeneralPosition2 D U t P.y) (A : genericFiberImageIsWeightSpace U t Λ P) : IsAdaptedChartData e.toTaggedSlotIndex U t P.y Λ P.E := by
  obtain ⟨h, -, -, f, m, c, x, a, -⟩ := B.2.1
  obtain ⟨E, o, r⟩ := exists_frame_of_height_bound a
  exact ⟨G, r ▸ frame_mul_automorphism o (map_ringHom2 (Λ := ⊤) ⟨(exists_constant_bound e.hH.1 _).mem_lieAut_of_mem_G m, fun _ _ _ => trivial⟩ _).1 (isWeightTriangular_map f _), A⟩
theorem chart_assembly_proof : MainReductionFromNeatness := fun _ _ gt hHeightOffdiag hBlockEnd hUniformizerLtOne D C g selectionMatrix => by
  obtain ⟨c₁, h, h₁⟩ := hHeightOffdiag D C g selectionMatrix
  obtain ⟨c₂, -, h₂⟩ := hBlockEnd D C g selectionMatrix
  obtain ⟨c₃, -, h₃⟩ := hUniformizerLtOne g.toTaggedSlotIndex
  refine ⟨c₁ + c₂ + c₃, by omega, fun p _ e o c U t Λ P b γ η j ϱ G A B r a a' t1 t2 hTRel hTAux => ?_⟩
  obtain ⟨n, n0, k⟩ := h₂ p e o (by omega) U t Λ P b γ η j G A B r a a'
  have u := h₁ p e o (by omega) P b γ η j t B r (commute_of_mem_realSpan G.1.2.2 fun z m => by rw [ad_mul_vec_antisymm, G.2.2.1 z m, neg_zero]) a
  have w := gt D _ U t _ Λ _ (adaptedChart_of_weight_data B G A)
  refine h₃ p e.toLoc (congrArg DominatesLogIterates.toTaggedSlotIndex o) (by omega) Λ b j ϱ n n0 B.2.2.2.2.2 t1 t2 hTRel hTAux r.2.2 fun z m =>
    (w z).2 ⟨?_, k z m⟩
  replace m := ((w _).1 m).1
  clear k n0
  induction n with
  | zero => rwa [pow_zero, one_mulVec] at m
  | succ n ih => exact ih ((u _).2 (by rwa [mulVec_mulVec z, ← pow_succ']))

end PureShimura2.TangentSymplecticCorrespondence.Q
