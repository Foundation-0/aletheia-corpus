/- Reading edition
Proves monotonicity of level functions, scale bounds for Jordan decompositions, embedding
transfer for analytic curves and diagonal slices, and then establishes the analytic and
paired curve counting statements.
-/

import P.SpecialSubvarieties.R.RecordCountingImplicationSchemes
import P.SpecialSubvarieties.S.SecondaryBranchSpecializationConditions
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.Shimura.T.TangentSpacesAndTranscendence
import P.MixedShimura.R.RankConditionPolynomialEquations
import P.SpecialSubvarieties.E.ExtensionDegreeBoundAssembly
import P.SpecialPoints.A.AckermannIterationArithmetic

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.C.Geodesic
open PureShimura2 MixedShimura3 MixedShimura3.MixedDatum MvPolynomial Metric PureShimura2.LinearGroup.isChartPlace
open PureShimuraBounds2 (A ScaleAtLeast65536 isBoundedDatum LevelFunction MonotoneWithAckermannLowerBound hxPolar)
open PureShimuraBounds2.Setup6 (segmentProfile constantLift standardProductBasis up)
open MixedShimura3.N (GaussianFiltrationData UniformPowerComparison degreePair comparison_iff slice_and_transcendence_of_curve)
open MixedShimura3.J (blockDiagonalPair b2 secondBlock_blockDiag)
open PureShimura2.N.HeightCounting (hyPos)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r g' r' M k e N R R' : ℕ} {B : MixedDatum g} {B' : MixedDatum g'} {F : ℕ → ℕ} {S : Scheme2} {D : Datum2}

theorem sub2 {σ τ : Type} (s : σ → τ ⊕ ℂ) (P : MvPolynomial σ ℂ) : ∃ P' : MvPolynomial τ ℂ, P'.totalDegree ≤ P.totalDegree ∧
    ∀ w w', (∀ i, (s i).elim w id = w' i) → eval w P' = eval w' P := by
  refine ⟨bind₁ (fun i => (s i).elim MvPolynomial.X C) P, (MixedShimura2.SymmetricOrbitExtensions.totalDegree_bind_le2 (b := 1) le_rfl fun i => ?_).trans_eq (mul_one _), fun w w' h =>
    (eval₂Hom_bind₁ (RingHom.id ℂ) w _ P).trans (congrArg (eval · P) (funext fun i => .trans ?_ (h i)))⟩
  · cases s i
    exacts [(totalDegree_X _).le, (totalDegree_C _).trans_le zero_le_one]
  · cases s i
    exacts [eval_X _, eval_C _]
theorem isBoundedDatum_mono7 (h : isBoundedDatum D R) (l : R ≤ R') : isBoundedDatum D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := h.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem bounded_mono240 (h : IsBoundedContext B R) (l : R ≤ R') : IsBoundedContext B R' :=
  ⟨isBoundedDatum_mono7 h.1 l, isBoundedDatum_mono7 h.2.1 l, isBoundedDatum_mono7 h.2.2.1 l, fun i j k =>
    let ⟨P, a, b, c, d⟩ := h.2.2.2 i j k; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem level_function_mono2 (a : OptimalSubvarietyInputs) {y} (h : LevelFunction D R y) (b : ScaleAtLeast65536 R) (l : R ≤ R') : LevelFunction D R' y := by
  obtain ⟨P, s, m, χ, w⟩ := h
  have p : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) b)
  have q : (R : ℝ) ≤ R' := Nat.cast_le.2 l
  exact ⟨P, fun i j => ⟨(s i j).1.trans (Int.ofNat_le.2 l), (s i j).2.trans (Int.ofNat_le.2 l)⟩, m, χ,
    (a.G.f.hSubstitutionInput _ Unit _ _ χ (one_div_pos.2 p) w).1 _ (one_div_pos.2 (p.trans_le q)) (one_div_le_one_div_of_le p q)⟩
theorem jordan_bounded_at_scale (a : OptimalSubvarietyInputs) (prod_pow_bounds : Siegel2.N.SiegelReductionBound2) (inducedMap : MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 R) (l : g + r ≤ R) {T : Siegel2.CoordinateFamily (g + r)} (h : ZilberPink3.JordanSl2Decomposition T) : MixedShimura2.IsReducedMixedPoint (1 / F R) T := by
  have p : (0 : ℝ) < Siegel2.N.reduce2 g := by unfold Siegel2.N.reduce2; positivity
  have q : (Siegel2.N.reduce2 g : ℝ) ≤ F R := Nat.cast_le.2 ((ZilberPink3.S.dimension_constant_le_E_one b (le_self_add.trans l)).trans (iterate_bound_step (m := 0) inducedMap b le_rfl))
  exact ⟨h.1, (a.G.f.hTangentLift _).2.1 _ _ _ (one_div_pos.2 (p.trans_le q)) (one_div_le_one_div_of_le p q) ((prod_pow_bounds g).2 _ h.2.1), h.2.2⟩
theorem composed_coordinate_bound_le_ack (inducedMap : MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 k) (h1 : g + r ≤ k) (h2 : B.E.n ≤ k) : ∃ m, (∀ U (T : Siegel2.CoordinateFamily (g + r)), MixedShimura2.exists_lift_embedding U T < m ∧ MixedShimura2.periodGraphPairRank U T < m) ∧
    (m + m + 2) * 3 ≤ F k ∧ Fintype.card (MixedShimura3.N.LayeredIndex B r) ≤ F k ∧ m * m * (F (F k) * k) ≤ F (F (F k)) := by
  have m1 : 4 * ((g + r) * (g + r)) + 1 ≤ A 3 k := PureShimuraBounds2.Setup6.ad b (segmentProfile b (constantLift b (by norm_num)) (segmentProfile b (j := 0) h1 h1)) (constantLift b (by norm_num))
  have rho_inv_mul_rho := segmentProfile b (PureShimuraBounds2.Setup6.ad b (j := 0) h1 h1) (PureShimuraBounds2.Setup6.ad b (j := 0) h1 h1)
  have l1 := (lt_growth_self inducedMap k).le
  have routing_lower_bound := (lt_growth_self inducedMap (F k)).le
  have b2 : ScaleAtLeast65536 (F (F k)) := b.trans (l1.trans routing_lower_bound)
  have base_ad_cube_mul_vec := ((up m1).trans (inducedMap.le k)).trans routing_lower_bound
  refine ⟨4 * ((g + r) * (g + r)) + 1, fun U T => ?_, (up (segmentProfile b (PureShimuraBounds2.Setup6.ad b (PureShimuraBounds2.Setup6.ad b m1 m1) (constantLift b (a := 2) (by norm_num)))
    (constantLift b (a := 3) (by norm_num)))).trans (inducedMap.le k), le_trans ?_
    ((up (PureShimuraBounds2.Setup6.ad b (segmentProfile b rho_inv_mul_rho rho_inv_mul_rho) (segmentProfile b (standardProductBasis h2) (standardProductBasis h2)))).trans (inducedMap.le k)),
    (up (segmentProfile b2 (segmentProfile b2 (j := 0) base_ad_cube_mul_vec base_ad_cube_mul_vec) (segmentProfile b2 (j := 0) le_rfl (l1.trans routing_lower_bound)))).trans (inducedMap.le _)⟩
  · have hFinrankLe : MixedShimura2.exists_lift_embedding U T ≤ (g + r) * (g + r) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
    have r1 : MixedShimura2.periodGraphPairRank U T ≤ 4 * ((g + r) * (g + r)) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]; ring_nf; rfl)
    omega
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, le_refl]

structure SymplecticGrowth (j : B.P r → B'.P r') : Prop where
  mem : ∀ x ∈ B.X r, j x ∈ B'.X r'
  inj : Function.Injective j
  co : ∀ i', ∃ o : _ ⊕ ℂ, ∀ x ∈ B.X r, lexKey (j x) i' = o.elim (lexKey x) id
  back : ∀ i, ∃ i', ∀ x ∈ B.X r, lexKey (j x) i' = lexKey x i
theorem curve_mem_domain {x : ℂ → B.P r} (h : LocalModelGrowth x) : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ B.X r := fun t m => ⟨h.1.2 t m, h.2.2.1 t m⟩
theorem SymplecticGrowth.arithmetic_action_preserves_curve {j : B.P r → B'.P r'} (h : SymplecticGrowth j) {x : ℂ → B.P r} (u : LocalModelGrowth x) : LocalModelGrowth fun t => j (x t) := by
  have o : Siegel2.IsHolomorphicAtIdentity fun t => lexKey (j (x t)) := fun i => by
    obtain ⟨(c | c) | c, w⟩ := h.co i
    exacts [(u.1.1 c).congr fun t m => w _ (curve_mem_domain u t m), (u.2.1 c).congr fun t m => w _ (curve_mem_domain u t m),
      (differentiableOn_const c).congr fun t m => w _ (curve_mem_domain u t m)]
  exact ⟨⟨fun i => o (.inl i), fun t m => (h.mem _ (curve_mem_domain u t m)).1⟩, fun i => o (.inr i), fun t m => (h.mem _ (curve_mem_domain u t m)).2,
    u.2.2.2.imp fun t m => ⟨m.1, h.inj.ne m.2⟩⟩
theorem id_lift : SymplecticGrowth fun x : B.P r => x := ⟨fun _ => id, fun _ _ => id, fun i => ⟨.inl i, fun _ _ => rfl⟩, fun i => ⟨i, fun _ _ => rfl⟩⟩
variable (a : OptimalSubvarietyInputs) (b : LieAndAnalyticInputs)
include a b
theorem diagonal_slice_embedding {B₂ : MixedDatum (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : LinearGroup.IsProductDatum e) {s : B.P r} (hs : s ∈ B.X r) : SymplecticGrowth (blockDiagonalPair e s) := by
  have k : ∀ i, ∀ x ∈ B.X r, lexKey (blockDiagonalPair e s x) (.inr (e i)) = Sum.elim (B.D.co B.D.y₀ s.2) (B.D.co B.D.y₀ x.2) i := fun i x m => by
    change B₂.D.co B₂.D.y₀ (hJT e s.2 x.2) (e i) = _
    rw [base_point_concat q, co_concat q b.ch hyPos hs.2 hyPos m.2, concat_apply_equiv]
  have k' : ∀ i j, ∀ x ∈ B.X r, lexKey (blockDiagonalPair e s x) (.inl (MixedShimura2.blockIndexEquiv g r g r i, MixedShimura2.blockIndexEquiv g r g r j)) = Matrix.fromBlocks s.1 0 0 x.1 i j :=
    fun i j x _ => by simp [lexKey, MixedShimura2.pairEntry, blockDiagonalPair, MixedShimura2.reindexedBlockDiagonal]
  refine ⟨fun x m => ⟨((a.l.orbitEquiv g r g r).1 _ _).1.2 ⟨hs.1, m.1⟩, (q.2.1 _ _).2 ⟨hs.2, m.2⟩⟩, fun x y h => Prod.ext
    ((secondBlock_blockDiag s.1 x.1).symm.trans ((congrArg (fun z => b2 z.1) h).trans (secondBlock_blockDiag _ _))) ((concat_right_part (e := e) s.2 x.2).symm.trans
      ((congrArg (fun z i => z.2 (e (.inr i))) h).trans (concat_right_part (e := e) s.2 y.2))), ?_, ?_⟩
  · rintro (⟨i, j⟩ | i)
    · obtain ⟨i | i, rfl⟩ := (MixedShimura2.blockIndexEquiv g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (MixedShimura2.blockIndexEquiv g r g r).surjective j
      exacts [⟨.inr _, k' _ _⟩, ⟨.inr 0, k' _ _⟩, ⟨.inr 0, k' _ _⟩, ⟨.inl (.inl (i, j)), k' _ _⟩]
    · obtain ⟨i | i, rfl⟩ := e.surjective i
      exacts [⟨.inr (B.D.co B.D.y₀ s.2 i), k _⟩, ⟨.inl (.inr i), k _⟩]
  · rintro (⟨i, j⟩ | i)
    exacts [⟨_, k' (.inr i) (.inr j)⟩, ⟨_, k (.inr i)⟩]

variable (l1 : SpecialSubvarietyAxioms) (rel : BoundedSeminormKernelGenerators) (inducedMap : MonotoneWithAckermannLowerBound F) {κ β : Type} {θ : Vec2 B.D.n ℝ → κ → ℂ} {𝔉 : Vec2 B.D.n ℝ → Prop}
include l1 rel inducedMap
theorem exists_curve_in_zero_locus_of_card_gt (routing_lower_bound : SpecialLocalParametrization) {j : B.P r → B'.P r'} (hjProp3 : SymplecticGrowth j) (scaledBoxBudget : ScaleAtLeast65536 k) (raw : ZeroSetCurveProperty r M B θ 𝔉 (F k) (F (F k))) (h1 : g' + r' ≤ k)
    (h2 : B'.E.n ≤ k) {T : Finset (B.P r)} {l : B.P r → B'.L r'} {f : β → MvPolynomial (MixedShimura2.PreservesUpper g r M × κ) ℂ} (e0 : 0 < e) (e1 : e ≤ k)
    (n1 : 1 ≤ N) (hf : ∀ i, GrowthBounds.CoordDual Set.univ (F k) (f i)) (hT : ∀ p ∈ T, ZilberPink3.JordanSl2Decomposition p.1 ∧ 𝔉 p.2 ∧ p ∈ B.X r ∧ IsAdmissibleExtension (l p) (j p) ∧
      (∀ i, eval (stateAt (MixedShimura2.co M) θ p) (f i) = 0) ∧ ∃ v, GaussianFiltrationData (l p) (k * N ^ k) v) (hc : F (F (F k)) * (N : ℝ) ^ (1 / (e : ℝ)) < T.card) :
    ∃ p ∈ T, ∃ p' ∈ T, ∃ x : ℂ → B.P r, LocalModelGrowth x ∧ x 0 = p ∧ j p ∈ pairedLocus (l p') (j p') ∧
      (∀ t ∈ ball (0 : ℂ) 1, ∀ i, eval (stateAt (MixedShimura2.co M) θ (x t)) (f i) = 0) ∧ ∀ 𝔨, TorsionMatrixCompatibility 𝔨 (j p) → (∀ t ∈ ball (0 : ℂ) 1, j (x t) ∈ pairedLocus 𝔨 (j p)) →
        Siegel2.HasTranscendenceDegreeAtMost (1 + hFinMod (𝔨 ⊓ l p') (j p)) fun t => lexKey (x t) := by
  obtain ⟨m, hm, m1, rho_inv_mul_rho, base_ad_cube_mul_vec⟩ := composed_coordinate_bound_le_ack inducedMap scaledBoxBudget h1 h2
  obtain ⟨μ, T', s1, s2, mulVec_eq_zero_of_det_ne_zero⟩ := MixedShimura2.N.exists_subset_card_gt_of_cover (fun _ : Fin m × Fin m => ((F (F k) * k : ℕ) : ℝ)) (fun μ p => degreePair (l p) (j p) = (μ.1.1, μ.2.1))
    (fun p _ => ⟨(⟨_, (hm _ _).1⟩, ⟨_, (hm _ _).2⟩), rfl⟩) (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; exact_mod_cast base_ad_cube_mul_vec) (by positivity)) hc)
  obtain ⟨L, Q, cartanForm_map_one, complement_mul_add⟩ := rel g' r' B' (μ.1.1, μ.2.1)
  choose o ho using hjProp3.co
  choose w hw using hjProp3.back
  choose Q' u1 hLeMul3 using fun i => sub2 (τ := MixedShimura3.N.LayeredIndex B' r' ⊕ MixedShimura2.EuclideanPlane (g + r) ⊕ Fin B.D.n)
    (Sum.elim (fun i => .inl (.inl i)) fun i => (o i).map .inr id) (Q i)
  have hEvalIff2 : ∀ d, ∀ x ∈ B.X r, (∀ i, eval (Sum.elim d (lexKey x)) (Q' i) = 0) ↔ UniformPowerComparison (μ.1.1, μ.2.1) d (j x) := fun d x m =>
    (forall_congr' fun i => by
      rw [hLeMul3 i _ (Sum.elim d (lexKey (j x))) (Sum.rec (fun _ => rfl) fun c => by
        rw [Sum.elim_inr, Sum.elim_inr, ho c x m]; cases o c <;> rfl)]).trans (complement_mul_add d _ (hjProp3.mem x m))
  choose! v hWitness using fun p m => (hT p m).2.2.2.2.2
  have hKPos : 0 < k := lt_of_lt_of_le (by norm_num) scaledBoxBudget
  have hOneLeK : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hKPos
  have hOneLeKE : (1 : ℝ) ≤ (k * e : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos hKPos e0)
  obtain ⟨_, hp, p', hp', x, d, r1, r2, rfl, hImageEq, hR1Spec, hAdjoint⟩ := raw (k * e) _ L β (k * N ^ k) T' v f Q' (Nat.mul_pos hKPos e0)
    ((up (segmentProfile scaledBoxBudget (j := 0) le_rfl e1)).trans (inducedMap.le k)) rho_inv_mul_rho (one_le_mul_of_one_le_of_one_le hOneLeK (one_le_pow₀ (Nat.one_le_cast.2 n1))) hf
    (fun i => (u1 i).trans ((cartanForm_map_one i).trans (le_trans (by have := μ.1.2; have := μ.2.2; dsimp only; omega) m1))) (fun p m =>
      let ⟨t1, t2, hEstimate13, zilber_pink_of_orthogonal_to_both, all_statements_of_orthogonal_to_both, _⟩ := hT p (s1 m)
      ⟨t1, t2, all_statements_of_orthogonal_to_both, (hEvalIff2 _ p hEstimate13).2 (s2 p m ▸ (comparison_iff a b (hWitness p (s1 m)) zilber_pink_of_orthogonal_to_both (hjProp3.mem p hEstimate13)).2 zilber_pink_of_orthogonal_to_both), (hWitness p (s1 m)).rowSchedule⟩) (lt_of_le_of_lt (by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg,
        show (k : ℝ) * (1 / (k * e : ℕ)) = 1 / e by push_cast; field_simp, Nat.cast_mul (F _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hOneLeK
        ((div_le_one (by linarith)).2 hOneLeKE)).trans_eq (Real.rpow_one _)) (by positivity)) (Nat.cast_nonneg _)) mulVec_eq_zero_of_det_ne_zero)
  obtain ⟨t1, t2⟩ := slice_and_transcendence_of_curve a b l1 routing_lower_bound (hWitness p' (s1 hp')) (hT p' (s1 hp')).2.2.2.1 (hjProp3.arithmetic_action_preserves_curve r1) r2 hImageEq hR1Spec fun t m =>
    (s2 p' hp').symm ▸ (hEvalIff2 _ _ (curve_mem_domain r1 t m)).1 (hAdjoint t m).2
  exact ⟨_, s1 hp, p', s1 hp', x, r1, rfl, t1, fun t m => (hAdjoint t m).1, fun 𝔨 n s i => (t2 𝔨 n s (w ∘ i)).imp fun P h => ⟨h.1, fun t m =>
    (congrArg (eval · P) (funext fun c => (hw (i c) _ (curve_mem_domain r1 t m)).symm)).trans (h.2 t m)⟩⟩
omit a b l1 rel in
theorem intStep (rw : RecordCountingBound F S) (lv : ZilberPink3.logT 6 g M) {i : LayeredIndex g M} (hDegree15 : layeredSizeAtMost i R) : R + R ≤ F R ∧ F R ≤ F (F R) ∧ R ≤ F (F (F R)) ∧
    (F (F (F (F (F R)))) : ℝ) ≤ hxPolar F R ∧ ZeroSetCurveProperty i.r M i.B ((S.C i.B.D).θ M) (LevelFunction i.B.D (F (F (F R)))) (F (F (F R))) (F (F (F (F R)))) := by
  have l : R ≤ F (F (F R)) := iterate_mono_count (m := 0) (n := 3) inducedMap (by norm_num) R
  exact ⟨(up (PureShimuraBounds2.Setup6.ad hDegree15.2.1.1 (j := 0) le_rfl le_rfl)).trans (inducedMap.le R), (lt_growth_self inducedMap _).le, l, Nat.cast_le.2 (iterate_mono_count (m := 5) (n := 99) inducedMap (by norm_num) R),
    rw g M lv _ _ _ ⟨hDegree15.1.1.1.trans l, hDegree15.1.1.2.trans l⟩ (isBoundedDatum_mono7 hDegree15.2.1 l)⟩
variable (prod_pow_bounds : Siegel2.N.SiegelReductionBound2) (rw : RecordCountingBound F S) (dt : AdmissibleVectorBound F)
include prod_pow_bounds rw dt
theorem analytic_curve_counting_holds (routing_lower_bound : SpecialLocalParametrization) : AnalyticCurveCounting (hxPolar F) S := fun g M lv i _ R hDegree15 e β N T l f e0 e1 n1 hf hT hc => by
  obtain ⟨s1, s2, mulVec_eq_zero_of_det_ne_zero, hIterAux5, hSubstInv⟩ := intStep inducedMap rw lv hDegree15
  have hFiniteType3 := hDegree15.2.1.1
  have h1 := hDegree15.1.1.2
  have h2 := hDegree15.2.2.2.1.2.1.1
  exact exists_curve_in_zero_locus_of_card_gt a b l1 rel inducedMap routing_lower_bound id_lift (hFiniteType3.trans (by omega)) hSubstInv (by omega) (by omega) e0 (by omega) n1
    (fun k => ⟨(hf k).1.imp fun _ h => ⟨h.1.trans mulVec_eq_zero_of_det_ne_zero, h.2⟩, (hf k).2⟩) (fun p m =>
      let ⟨t1, t2, hEstimate13, zilber_pink_of_orthogonal_to_both, all_statements_of_orthogonal_to_both⟩ := hT p m
      ⟨t1, level_function_mono2 a t2 hFiniteType3 mulVec_eq_zero_of_det_ne_zero, ⟨t1.1, t2.choose_spec.2.1⟩, hEstimate13, all_statements_of_orthogonal_to_both, dt g _ _ _ (by omega) (bounded_mono240 hDegree15.2 (by omega)) N _ p n1 (jordan_bounded_at_scale a prod_pow_bounds inducedMap hFiniteType3 h1 t1)
        (level_function_mono2 a t2 hFiniteType3 (by omega)) hEstimate13 zilber_pink_of_orthogonal_to_both⟩) ((mul_le_mul_of_nonneg_right hIterAux5 (by positivity)).trans_lt hc)
theorem paired_curve_counting_holds (routing_lower_bound : SpecialLocalParametrization) (gatherAt : C.firstBlockLevelBound F) : PairedCurveCounting (hxPolar F) S := fun g M lv i _ R hDegree15 B₂ e₂ s q hQ hGeneric hSum e β N T l f e0 e1 n1 hf hT hc => by
  obtain ⟨s1, s2, mulVec_eq_zero_of_det_ne_zero, hIterAux5, hSubstInv⟩ := intStep inducedMap rw lv hDegree15
  have hFiniteType3 := hDegree15.2.1.1
  have h1 := hDegree15.1.1.2
  have h2 := hQ.2.2.1.2.1.1
  exact exists_curve_in_zero_locus_of_card_gt a b l1 rel inducedMap routing_lower_bound (diagonal_slice_embedding a b q ⟨hGeneric.1, hSum.choose_spec.2.1⟩) (hFiniteType3.trans (by omega)) hSubstInv (by omega) (by omega) e0 (by omega) n1
    (fun k => ⟨(hf k).1.imp fun _ h => ⟨h.1.trans mulVec_eq_zero_of_det_ne_zero, h.2⟩, (hf k).2⟩) (fun p m =>
      let ⟨t1, t2, hEstimate13, zilber_pink_of_orthogonal_to_both, all_statements_of_orthogonal_to_both⟩ := hT p m
      ⟨t1, level_function_mono2 a t2 hFiniteType3 mulVec_eq_zero_of_det_ne_zero, ⟨t1.1, t2.choose_spec.2.1⟩, hEstimate13, all_statements_of_orthogonal_to_both, dt _ _ _ _ (by omega) (bounded_mono240 hQ (by omega)) N _ (blockDiagonalPair e₂ s p) n1
        (((a.l.orbitEquiv g _ g _).1 _ _).2.1 _ (jordan_bounded_at_scale a prod_pow_bounds inducedMap hFiniteType3 h1 hGeneric) (jordan_bounded_at_scale a prod_pow_bounds inducedMap hFiniteType3 h1 t1)) (gatherAt.1 _ _ _ e₂ R _ _ q hDegree15.2.1 hDegree15.2.1 hSum t2) hEstimate13 zilber_pink_of_orthogonal_to_both⟩)
    ((mul_le_mul_of_nonneg_right hIterAux5 (by positivity)).trans_lt hc)
theorem smallPointCounting_iterate (fx : BoundedComplexityFiniteness) : SmallPointCounting (hxPolar F) S := fun g M lv i _ R hDegree15 l V T ⟨𝒢, hf, hV⟩ hT hc => by
  subst hV
  obtain ⟨s1, s2, mulVec_eq_zero_of_det_ne_zero, hIterAux5, hSubstInv⟩ := intStep inducedMap rw lv hDegree15
  have hFiniteType3 := hDegree15.2.1.1
  have h1 := hDegree15.1.1.2
  have h2 := hDegree15.2.2.2.1.2.1.1
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hc)
  obtain ⟨t1, t2, hEstimate13, -⟩ := hT p hp
  obtain ⟨N, sz⟩ := (fx g _ _).1 l p (((l1 g _ _).2 _ _).1 hEstimate13).1
  obtain ⟨v, hWitness⟩ := dt g _ _ _ (by omega) (bounded_mono240 hDegree15.2 (by omega)) N l p (sz.2.elim fun _ h => h.2.1.trans_le h.1) (jordan_bounded_at_scale a prod_pow_bounds inducedMap hFiniteType3 h1 t1)
    (level_function_mono2 a t2 hFiniteType3 (by omega)) hEstimate13 sz
  obtain ⟨m, hm, m1, -⟩ := composed_coordinate_bound_le_ack (B := i.B) (r := i.r) (k := F (F R)) inducedMap (hFiniteType3.trans (by omega)) (by omega) (by omega)
  obtain ⟨L, Q, cartanForm_map_one, complement_mul_add⟩ := rel g i.r i.B (degreePair l p)
  choose Q' u1 hLeMul3 using fun c => sub2 (τ := Empty ⊕ MixedShimura2.EuclideanPlane (g + i.r) ⊕ Fin i.B.D.n)
    (Sum.elim (fun c => .inr (v c : ℂ)) fun c => .inl (.inr c)) (Q c)
  have hEvalIff2 : ∀ d, ∀ x ∈ i.B.X i.r, (∀ c, eval (Sum.elim d (lexKey x)) (Q' c) = 0) ↔ IsAdmissibleExtension l x := fun d x m =>
    ((forall_congr' fun c => by rw [hLeMul3 c _ (Sum.elim (fun c => (v c : ℂ)) (lexKey x)) (Sum.rec (fun _ => rfl) fun _ => rfl)]).trans
      (complement_mul_add _ x m)).trans (comparison_iff a b hWitness hEstimate13 m)
  obtain ⟨_, hp, -, -, x, d, r1, -, rfl, -, -, hAdjoint⟩ := hSubstInv 1 Empty L 𝒢 1 T (fun _ => Empty.elim) Subtype.val Q' one_pos
    (le_trans (le_trans (by norm_num) hFiniteType3) mulVec_eq_zero_of_det_ne_zero) (by simp) le_rfl (fun k => ⟨(hf _ k.2).1.imp fun _ h => ⟨h.1.trans mulVec_eq_zero_of_det_ne_zero, h.2⟩, (hf _ k.2).2⟩)
    (fun c => (u1 c).trans ((cartanForm_map_one c).trans (le_trans (Nat.mul_le_mul_right 3 (Nat.add_le_add_right
      (Nat.add_le_add (hm _ _).1.le (hm _ _).2.le) 2)) m1))) (fun p m =>
      let ⟨t1, t2, hEstimate13, zilber_pink_of_orthogonal_to_both⟩ := hT p m
      ⟨t1, level_function_mono2 a t2 hFiniteType3 mulVec_eq_zero_of_det_ne_zero, fun k => zilber_pink_of_orthogonal_to_both.2 _ k.2, (hEvalIff2 _ p zilber_pink_of_orthogonal_to_both.1).2 hEstimate13, fun c => c.elim⟩) (by
      rw [Real.one_rpow, mul_one]
      exact ((Nat.cast_le.2 (lt_growth_self inducedMap _).le).trans hIterAux5).trans_lt (Nat.cast_lt.2 hc))
  exact ⟨x, r1, hp, fun t m => ⟨⟨curve_mem_domain r1 t m, fun P k => (hAdjoint t m).1 ⟨P, k⟩⟩, (hEvalIff2 _ _ (curve_mem_domain r1 t m)).1 (hAdjoint t m).2⟩⟩
omit rel inducedMap rw dt in
theorem assembly_of_inputs (routing_lower_bound : SpecialLocalParametrization) (F : ℕ → ℕ) (S : Scheme2) : pointCountingAssembly F S := fun rel inducedMap rw gatherAt dt =>
  ⟨analytic_curve_counting_holds a b l1 rel inducedMap prod_pow_bounds rw dt routing_lower_bound, paired_curve_counting_holds a b l1 rel inducedMap prod_pow_bounds rw dt routing_lower_bound gatherAt⟩
end ShimuraComponentBounds.C.Geodesic
