/- Reading edition
Proves reductions that enlarge the coefficient field while saturating weight orbits, build
bounded product embeddings of data, and combine many supplementary inputs into the period
representation bound.
-/

import P.SpecialPoints.A.AlgebraicHeightBoundsForLieOperations
import P.PureShimura.P.PeriodRepresentationAlongDomain

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound
open PureShimura2 Matrix Module Complex PureShimura2.L PureShimura2.Top.U
open PureShimura2.Lie (RationalSlTwoFrame IsSpecialPoint CoordinateRankEmbedding graphPoint wronskianDet2 Comparison2 MinusculeAbelianDichotomy monoElt)
open PureShimura2.Top (TriBits HasCompatibleGaloisLift FrameReduction CoordDual)
variable {F G : Sc} {R r : ℕ} {D : Datum2} {E E' : TriBits} {A : IntSquareMatrix r}

theorem exists_saturated_weight_structure (mv : Lie.boundedWeightRealization) {n} {L : LieLattice2 n} {J} (P : RationalSlTwoFrame L J E A ⊤) (j : J ∈ periodPoints2 L) (hSpecialSub : IsSpecialPoint E') (cm : IsSpecialPoint E) (le : E' ≤ E)
    (hk : 3 ^ r * finrank ℚ E' ≤ finrank ℚ E) (F : P.IsGaloisCompatible2) (h : ∀ σ σ' : IsIntegralAutomorph, (∀ a ∈ E', σ a = σ' a) → P.μ σ = P.μ σ') :
    ∃ (J' : _) (P' : RationalSlTwoFrame L J' E A ⊤), ∀ σ, wronskianDet2 A (P.μ σ) (P'.μ σ) ∧ ∀ ν, wronskianDet2 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨f, hf⟩ : ∃ f : Fin (3 ^ r) → Fin r → ℤ, Set.Icc (-1) 1 ⊆ Set.range f :=
    ⟨fun i j => (finFunctionFinEquiv.symm i j).1 - 1, fun ν a => ⟨finFunctionFinEquiv fun j => ⟨(ν j + 1).toNat, by
      have : ν j ≤ 1 := a.2 j
      omega⟩, funext fun j => by
        have : -1 ≤ ν j := a.1 j
        simp only [Equiv.symm_apply_apply]; omega⟩⟩
  have := cm.1
  obtain ⟨t, t1, t2⟩ := is_galois_of_algebraic_alg_closed (fun L c => (Siegel2.F.complex_extensions_and_independence L c).1) le hk f
  obtain ⟨a, ha, a1⟩ := hSpecialSub.2.1
  have a0 : ∀ σ : ℂ ≃+* ℂ, (σ a).im ≠ 0 := fun σ e => a1 (conj_eq_iff_im.1
    (σ.injective ((hSpecialSub.2.2 σ a ha).2.trans (conj_eq_iff_im.2 e))))
  obtain ⟨J', b, P', F', e⟩ := slot2 mv P j cm F (le ha) a0 t t1
  have p : ∀ (σ : ℂ ≃+* ℂ) ν, 0 < (σ a).im → wronskianDet2 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := fun σ ν s w => by
    obtain ⟨J₁, b₁, P₁, -, e₁⟩ := slot2 mv P j cm F (le ha) a0 (fun _ => ν) fun _ _ _ => rfl
    obtain ⟨i, rfl⟩ := hf ((e₁ σ).2 s w ▸ box P₁ (connectedComponentIn_subset _ _ b₁) σ)
    obtain ⟨σ', x, y⟩ := t2 σ i
    exact ⟨σ', ((e σ').2 (by rwa [x a ha]) (by rwa [h σ' σ x, y])).trans y⟩
  refine ⟨J', P', fun σ => ⟨(e σ).1, fun ν w => ?_⟩⟩
  rcases lt_or_gt_of_ne (a0 σ) with s | s
  · obtain ⟨σ', x⟩ := p (σ.trans starRingAut) (-ν) (neg_pos.2 s) (by
      rw [EndomorphismLevelData.conj P σ _ fun _ _ => rfl]; exact blockIndex_neg w)
    exact ⟨σ'.trans starRingAut, by rw [EndomorphismLevelData.conj P' σ' _ fun _ _ => rfl, x, neg_neg]⟩
  · exact p σ ν s w
theorem bounded_datum_of_new_basepoint (s : isBoundedDatum D R) {J} (x : J ∈ periodPoints2 D.L) (v : IsIrreducibleClosed R J) : isBoundedDatum ⟨_, D.L, J, x⟩ R := bounded_datum_iff_lattice_and_point.2 ⟨(bounded_datum_iff_lattice_and_point.1 s).1, v⟩
theorem finite_degree_steps_of_simple (s : W.isIrreducibleDatum D) : Lie.IsIrreducibleRational D.L := ⟨Nat.pos_of_ne_zero fun e => s.1 (funext fun i => (Fin.cast e i).elim0), s.2⟩
theorem sym (symInput : MinusculeAbelianDichotomy) {n} {L : LieLattice2 n} {J} (P : RationalSlTwoFrame L J E A ⊤) (y : ∀ σ, Lie.isMinuscule A (P.μ σ)) {σ} (z : P.μ σ ≠ 0)
    (add7 : ¬ Lie.Ab A (Set.range P.μ)) : Aᵀ = A ∧ 2 ≤ r := by
  rcases (symInput r A (Set.range P.μ) P.isActiveSlot.1 (Set.forall_mem_range.2 y) ⟨_, ⟨σ, rfl⟩, z⟩).resolve_left add7 with h | h | h
  · exact (symm_and_size_of_equiv h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega
  · exact (symm_and_size_of_equiv h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega
  · exact ⟨(symm_and_size_of_equiv h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩
section
variable (g : MonotoneWithAckermannLowerBound F)
include g
theorem exists_bounded_extension_datum (hc : Comparison2) (m0 : Lie.boundedWeightRealization) (ext : ResiduePowerLifting F) (mv : boundedWeightRealization F) (P : RationalSlTwoFrame D.L D.y₀ E' A ⊤) (s : isBoundedDatum D R) (p : SubFamily R P) (f : IsBoundedIntegral R E)
    (hSpecialSub : IsSpecialPoint E') (cm : IsSpecialPoint E) (le : E' ≤ E) (h : 3 ^ r * finrank ℚ E' ≤ finrank ℚ E) :
    ∃ (D' : Datum2) (φ : Matrix (Fin D'.n) (Fin D.n) ℤ), CoordinateRankEmbedding D'.L D.L φ ∧ HasCompatibleGaloisLift D D' (φ.map (Int.cast : ℤ → ℚ)) 0 ∧
      CoordDual D' (LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) ∧ isBoundedDatum D' (F (F R)) ∧ ReducedFourVertexData (F (F R)) (φ.map (Int.cast : ℤ → ℚ)) ∧
      ∃ P' : RationalSlTwoFrame D'.L D'.y₀ E A ⊤, P'.IsGaloisCompatible2 ∧ SubFamily (F (F R)) P' ∧ ∀ σ, wronskianDet2 A (P.μ σ) (P'.μ σ) ∧ ∀ ν, wronskianDet2 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨D₁, φ, s1, s2, a, b, c, Q, u, e, q⟩ := ext D E' r A P R s hSpecialSub p E cm le f
  obtain ⟨J₀, P₀, y⟩ := exists_saturated_weight_structure m0 Q D₁.mem hSpecialSub cm le h u fun σ σ' h => e ▸ neg_inj.1
    ((EndomorphismLevelData.conj P σ (σ.trans starRingAut) fun _ _ => rfl).symm.trans (EndomorphismLevelData.conj P σ' _ fun a b => congrArg star (h a b)))
  obtain ⟨J', x, P', v1, v2, v3, hMovedPoint⟩ := mv D₁ E r A Q _ s1 cm q u P₀.μ (fun σ => (y σ).1) (EndomorphismLevelData.conj P₀)
  rw [e, ← v2] at y
  rw [intMatrix_cast_eq] at b
  refine ⟨⟨_, D₁.L, J', connectedComponentIn_subset _ _ x⟩, φ, a, compatibleLift_of_injective hc (lieHom_of_embedding a) (injective_of_rank_eq a.1)
    (mem_connectedComponentIn D.mem) (b ▸ D₁.mem) (b ▸ x), ⟨sub_range_of_lieHom (lieHom_of_embedding a), c.trans (Submodule.span_mono ?_)⟩,
    bounded_datum_of_new_basepoint (bounded_datum_mono (self_le_ground g _) s1) _ hMovedPoint, (s2.map (Int.castRingHom ℚ)).mono (self_le_ground g _), P', v1, v3, y⟩
  rintro _ ⟨ω, s, v, rfl⟩
  exact ⟨ω, s, _, ⟨v, rfl⟩, rfl⟩
theorem exists_bounded_product_embedding (pairing5 : BoundedProductDatum F) {m : ℕ} {B H : Fin m → Datum2} {ρ : ∀ j, Matrix (Fin (B j).n) (Fin D.n) ℚ} {α : ∀ j, Matrix (Fin (H j).n) (Fin (B j).n) ℚ}
    (b : ScaleAtLeast65536 R) (l : m ≤ R) (h : ∀ j, D.Hom (B j) (ρ j)) (k : ∀ x, (∀ j, ρ j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x = 0)
    (a : ∀ j, HasCompatibleGaloisLift (B j) (H j) (α j) 0) (s : ∀ j, isBoundedDatum (H j) R ∧ (B j).n ≤ R ∧ ReducedFourVertexData R (α j) ∧ ReducedFourVertexData R (ρ j)) : ∃ D' ι π γ, IsDirectSumDecomposition D' H ι π ∧
      isBoundedDatum D' (F^[3] R) ∧ (∀ j, ReducedFourVertexData (F^[3] R) (π j) ∧ π j * γ = α j * ρ j) ∧ HasCompatibleGaloisLift D D' γ 0 ∧ ReducedFourVertexData (F^[3] R) γ := by
  obtain ⟨D', ι, π, d, s1, s2⟩ := pairing5 R m H b l fun j => (s j).1
  obtain ⟨γ, e, u⟩ := d.exists_pow_eval_lower_bound h k a
  simp only [mulVec_zero, Finset.sum_const_zero] at u
  refine ⟨D', ι, π, γ, d, bounded_datum_mono (up g R 1 3) s1, fun j => ⟨Condition.mono (up g R 1 3) (s2 j).2, e j⟩, u, ?_⟩
  rw [← Matrix.one_mul γ, ← d.sum, Matrix.sum_mul]
  refine matrix_height_bound_sum g (large_growth_iterate g b 2) (((Finset.card_fin m).trans_le l).trans (up g R 0 2)) fun j _ => ?_
  rw [Matrix.mul_assoc, e]
  exact matrix_height_bound_mul g (exists_model_with_given_periods g b) (((Fintype.card_fin _).trans_le (s j).1.2.1.1).trans (self_le_ground g R)) (s2 j).1
    (matrix_height_bound_mul g b ((Fintype.card_fin _).trans_le (s j).2.1) (s j).2.2.1 (s j).2.2.2)
end

theorem main_reduction_of_inputs (h : DominatesIterates F G) (hc : Comparison2) (symInput : MinusculeAbelianDichotomy) (m0 : Lie.boundedWeightRealization) (pj : frameCoordinateAndSubspaceBounds F) (selectionMatrix : BoundedToriAndFrameReductions F) (fix_advice : boundedFullFrameExists F) (mv : boundedWeightRealization F) (ext : ResiduePowerLifting F) (unitaryLieAlgebra : NonabelianReduction F)
    (dec : BoundedSimpleDecomposition F) (pairing5 : BoundedProductDatum F) (hundred_le_lam : boundedCommonFieldExtension F) : boundedAffineSubspaceLift G := fun D R s => by
  classical
  have g := h.1
  have b := large_growth_iterate g s.1
  obtain ⟨m, hMLe, H, π, ι₀, a, -, k⟩ := dec D R s
  replace hMLe := fun j => (hMLe.trans s.2.1.1).trans (up g R 0 j)
  have one : ∀ j, ∃ (B : Datum2) (α : _) (E : _) (r : ℕ) (A : IntSquareMatrix r) (Q : RationalSlTwoFrame B.L B.y₀ E A ⊤), HasCompatibleGaloisLift (H j) B α 0 ∧ IsSpecialPoint E ∧
      (Aᵀ = A ∧ 2 ≤ r ∧ ∃ σ, Q.μ σ ≠ 0) ∧ isBoundedDatum B (F^[4] R) ∧ ReducedFourVertexData (F^[4] R) α ∧ SubFamily (F^[4] R) Q := fun j => by
    obtain ⟨J, x, E, r, A, cm, P, y, p, v⟩ := fix_advice _ _ (a j).1 (finite_degree_steps_of_simple (a j).2.1)
    have x' := connectedComponentIn_subset _ _ x
    have hJ8 : J ≠ 0 := fun z => (a j).2.1.1 (eq_zero_of_basepoint_eq_zero (D := ⟨_, _, J, x'⟩) hc z
      ((connectedComponentIn_eq x).le (mem_connectedComponentIn (H j).mem)))
    obtain ⟨σ, z⟩ := exists_weight_coord_ne_zero P x' hJ8
    have e : realMatrix 1 *ᵥ J = J := by simp [realMatrix]
    have l : HasCompatibleGaloisLift (H j) ⟨_, _, J, x'⟩ 1 0 := compatibleLift_of_injective hc (fun x => by simp) (fun _ _ e => by simpa using e) x (e.symm ▸ x')
      (e.symm ▸ mem_connectedComponentIn x')
    have s1 := bounded_datum_of_new_basepoint (bounded_datum_mono (up g R 1 2) (a j).1) x' v
    by_cases c : Lie.Ab A (Set.range P.μ)
    · obtain ⟨B, α, c1, c2, finiteness_branch_of_auxiliary_results, r', slotLabels, P', -, hNewPointCondition, hNewPointRelation⟩ := unitaryLieAlgebra ⟨_, _, J, x'⟩ E r A P _ s1 cm p hJ8 c
      exact ⟨B, α, E, r', _, P', by simpa using compatibleLift_comp l c1, cm, ⟨CartanMatrix.A_isSymm r', slotLabels, hNewPointCondition⟩, bounded_datum_mono (up g R 3 4) finiteness_branch_of_auxiliary_results, Condition.mono (up g R 3 4) c2,
        hNewPointRelation.mono (up g R 3 4)⟩
    · exact ⟨⟨_, _, J, x'⟩, 1, E, r, A, P, l, cm, ⟨(sym symInput P y z c).1, (sym symInput P y z c).2, σ, z⟩, bounded_datum_mono (up g R 2 4) s1, fun i k => by
        rw [one_apply]; split_ifs; exacts [height_bound_one (b 4), AlgebraicHeight.bounded_zero3 (b2 (b 4))], p.mono (up g R 2 4)⟩
  choose B α E' r A Q l hSpecialSub t s1 s2 hBlock7 using one
  obtain ⟨G₀, ι, ρ, γ, d, d1, d2, d3, hDecomposition⟩ := exists_bounded_product_embedding g pairing5 (b 4) (hMLe 4) (fun j => (a j).2.2.2.2.1) k l fun j =>
    ⟨s1 j, (a j).1.2.1.1.trans (up g R 1 4), s2 j, Condition.mono (up g R 1 4) (a j).2.2.1⟩
  obtain ⟨p, pl, E, r1, r2, cm, f, sp, e⟩ := hundred_le_lam (F^[7] R) (Finset.univ.image E') _ (b 7) le_rfl fun E h => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact ⟨hSpecialSub j, (hBlock7 j).1.mono (up g R 4 7)⟩
  choose H' φ _ cartanForm_map_one complement_mul_add theta_structure_properties fourCoordinateTensor P' hWidthLe _ hIff5 using fun j =>
    have t := e _ (Finset.mem_image_of_mem E' (Finset.mem_univ j))
    exists_bounded_extension_datum g hc m0 ext mv (Q j) (bounded_datum_mono (up g R 4 8) (s1 j)) ((hBlock7 j).mono (up g R 4 8)) f (hSpecialSub j) cm t.1 (le_trans (Nat.mul_le_mul_right _
      ((three_pow_le_growth g (b 4) ((pj _ _ _ _ _ _ _ _ (bounded_datum_iff_lattice_and_point.1 (s1 j)).1 (mem_connectedComponentIn (B j).mem) (hSpecialSub j) (hBlock7 j)).1.trans (s1 j).2.1.1)).trans
        (up g R 5 7))) t.2)
  obtain ⟨D', ι', ρ', β, c, c1, c2, finiteness_branch_of_auxiliary_results, slotLabels⟩ := exists_bounded_product_embedding g pairing5 (b 10) (hMLe 10) (fun j => (d.scaleChain j).hom (d.hyPos j)) (fun x h y _ => by
    rw [vec_eq_of_projections_eq d.sum (x := x) (y := 0) fun j => (h j).trans (mulVec_zero _).symm,
      show countable_algebraicClosure_rat (0 : Vec2 G₀.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]) cartanForm_map_one fun j =>
    ⟨theta_structure_properties j, (s1 j).2.1.1.trans (up g R 4 10), fourCoordinateTensor j, Condition.mono (up g R 7 10) (d2 j).1⟩
  obtain ⟨q, w⟩ := c.pre cm fun j => by
    obtain ⟨t1, t2, σ, hSigmaProperty⟩ := t j
    obtain ⟨σ', hSigmaEq⟩ := (hIff5 j σ).2 _ blockIndex_refl
    exact ⟨singleBlockFrame (P' j) cm ⟨hWidthLe j, t1, t2, σ', by rwa [hSigmaEq]⟩, fun _ σ ν w => (hIff5 j σ).2 ν (blockIndex_trans (hIff5 j σ).1 w)⟩
  refine ⟨D', _, 0, _, by simpa using compatibleLift_comp d3 finiteness_branch_of_auxiliary_results, boundedSubspaceWithPrime.mono (h.iterate_le_dominating_scale R 14) ⟨(bounded_span_of_matrix_range slotLabels).mono (up g R 13 14), c.coordDual_of_projections (sub_range_of_lieHom finiteness_branch_of_auxiliary_results.lie) complement_mul_add ?_, E,
    D'.n.eq_zero_or_pos.elim (fun z => ⟨bounded_datum_mono (up g R 13 14) c1, f.mono (up g R 8 14), q, w, fun j => (((q.P j).mem ⟨0, (q.P j).isActiveSlot.2⟩).1
      (funext fun i => (Fin.cast z i).elim0)).elim⟩) ((selectionMatrix D' _ c1 ⟨E, q, w⟩).2.2.2 E q w), p, pl.trans (up g R 8 14), r1, r2,
      fun ν n1 neg_one_zpow_mul_self3 f f1 f2 => sp ν n1 neg_one_zpow_mul_self3 f f1 (f2.trans ((β.mulVecLin.finrank_range_le.trans_eq (finrank_fin_fun ℚ)).trans d1.2.1.1))⟩,
    Condition.mono (h.iterate_le_dominating_scale R 14) (matrix_height_bound_mul g (b 13) (((Fintype.card_fin _).trans_le d1.2.1.1).trans (up g R 7 13)) slotLabels (Condition.mono (up g R 7 13) hDecomposition)),
    fun _ => AlgebraicHeight.bounded_zero3 ((b2 s.1).trans (h.iterate_le_dominating_scale R 0)), fun y _ => ?_⟩
  · rintro j _ ⟨x, rfl⟩
    exact ⟨_, ⟨ι j *ᵥ x, rfl⟩, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, (c2 j).2, ← mulVec_mulVec, (d.scaleChain j).stack]⟩
  · rw [add_zero, ratMatrixToReal_mul, ← mulVec_mulVec, LinearMap.range_eq_map, map_real_span_mem]
    exact ⟨_, mem_realSpan_top, rfl⟩

theorem period_rep_bounds_of_inputs (h : DominatesIterates F G) (l1 : Siegel2.coefficientNorm2) (on : HermitianTransfer.HermitianPointsHaveDomainLifts) (hc : Comparison2) (c0 : Lie.PeriodRepresentationOfChartBounds) (symInput : MinusculeAbelianDichotomy) (m0 : Lie.boundedWeightRealization) (pj : frameCoordinateAndSubspaceBounds F) (fix_advice : boundedFullFrameExists F)
    (cast_val_of_dvd : PeriodRepresentationOfChartBounds F) (mv : boundedWeightRealization F) (ext : ResiduePowerLifting F) (hundred_le_lam : boundedCommonFieldExtension F) (ignoreExtra : positiveRepresentationTraceBounds F) : PeriodRepresentationBounds G := by
  have g := h.1
  refine ⟨fun D R d s hForward => ?_, fun D R d s ⟨_, _, ⟨c⟩⟩ => ?_⟩ <;> obtain ⟨J, x, E', r, A, hSpecialSub, P, y, p, v⟩ := fix_advice D R d (finite_degree_steps_of_simple s) <;>
    have x' := connectedComponentIn_subset _ _ x <;> have hXComponentEq : D.X = hermitianDomain2 D.L J := connectedComponentIn_eq x <;>
    have d1 := bounded_datum_of_new_basepoint (bounded_datum_mono (self_le_ground g R) d) x' v
  swap
  · obtain ⟨k, hKCondition, m, m1, c', c1, c2, finiteness_branch_of_auxiliary_results⟩ := cast_val_of_dvd ⟨_, _, J, x'⟩ E' r A P _ d1 hSpecialSub p ((c0 _ _ _ x' _ _ _ P hSpecialSub).2 ⟨_, _, periodRepresentation_of_mem_domain l1 on c x⟩)
    obtain ⟨τ, a, b⟩ := on k _ m _ J c' x' _ (hXComponentEq.le (mem_connectedComponentIn D.mem))
    have l := h.iterate_le_dominating_scale R 2
    exact ⟨k, hKCondition.trans l, m, m1.trans l, { c' with τ₀ := τ, mem := a.1, hcLe2 := (((l1 k).1 τ a.1).2.2.2.2 _).2 b.symm },
      fun i => Condition.mono l (c1 i), fun i => Condition.mono l (c2 i), finiteness_branch_of_auxiliary_results.mono l⟩
  have b := large_growth_iterate g d.1
  obtain ⟨hJ8, add7⟩ := not_or.1 fun h => hForward (let ⟨g, m, ⟨c⟩⟩ := (c0 _ _ _ x' _ _ _ P hSpecialSub).1 h
    ⟨g, m, periodRepresentation_of_mem_domain l1 on c (hXComponentEq.le (mem_connectedComponentIn D.mem))⟩)
  obtain ⟨σ, z⟩ := exists_weight_coord_ne_zero P x' hJ8
  have t := sym symInput P y z add7
  obtain ⟨q, ql, E, p1, p2, cm, hFieldCondition, sp, e⟩ := hundred_le_lam (F R) {E'} _ (b 1) le_rfl (by simpa using ⟨hSpecialSub, p.1⟩)
  obtain ⟨le, e⟩ := e E' (Finset.mem_singleton_self _)
  have := hSpecialSub.1
  have hFinrankPos : 0 < finrank ℚ E' := finrank_pos
  obtain ⟨D', φ, a, l, f, s1, s2, P', hNewPoint, hBlock7, w⟩ := exists_bounded_extension_datum g hc m0 ext mv (D := ⟨_, _, J, x'⟩) P (bounded_datum_mono (up g R 1 2) d1) (p.mono (up g R 1 2)) hFieldCondition hSpecialSub cm le
    (le_trans (Nat.mul_le_mul_right _ (three_pow_le_growth g d.1 ((pj D _ _ _ _ _ _ P (bounded_datum_iff_lattice_and_point.1 d1).1 x hSpecialSub p).1.trans d.2.1.1))) e)
  obtain ⟨σ', o⟩ := (w σ).2 _ blockIndex_refl
  have i := injective_of_rank_eq a.1
  obtain ⟨y', t', m, ϱ, ψ, a', z', e', dt, -⟩ := ignoreExtra D' _ ⟨fun h => z (funext fun i => by
      have := P'.third_joint_of_generation_and_bounds σ' i
      rw [show permutationTags D'.y₀ = 0 from funext fun k => Complex.ofReal_eq_zero.2 (congrFun h k), monoElt, ad_zero, zero_mulVec, o] at this
      simpa using (smul_eq_zero.1 this.symm).resolve_right (EndomorphismLevelData.discriminant_ne_zero_of_adjoint P' σ' i)), (hasFiniteDegreeSteps_of_frame P' D'.mem).2⟩
    (exists_noncentral_commutant P' D'.mem cm hNewPoint (((b2 (b 1)).trans (Nat.le_mul_of_pos_right _ hFinrankPos)).trans e))
    ⟨s1, _, mem_connectedComponentIn D'.mem, E, r, A, P', cm, hNewPoint, t.1, t.2, hBlock7⟩
  refine ⟨D', _, (killingMatrix2 D'.L ℤ).det.natAbs, le_trans (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (abs_int_le_height (height_bound_det g (b 7)
      (((Fintype.card_fin _).trans_le s1.2.1.1).trans (up g R 4 7)) (matrix_height_bound_killing g (bounded_datum_iff_lattice_and_point.1 s1).1))))) (h.iterate_le_dominating_scale R 8),
    boundedSubspaceWithPrime.mono (h.iterate_le_dominating_scale R 4) ⟨bounded_span_of_matrix_range s2, f, E, ⟨s1, hBlock7.1, singleBlockFrame P' cm ⟨hNewPoint, t.1, t.2, σ', o ▸ z⟩, fun _ σ ν v => (w σ).2 ν (blockIndex_trans (w σ).1 v),
      fun _ => hBlock7⟩, q, ql.trans (up g R 2 4), p1, p2, fun ν n1 neg_one_zpow_mul_self3 g g1 g2 => sp ν n1 neg_one_zpow_mul_self3 g g1 (g2.trans
        (((LinearMap.finrank_range_le _).trans_eq (finrank_fin_fun ℚ)).trans d1.2.1.1))⟩,
    ⟨y', t', m, ϱ, ψ, a', z', e', dt.mono (h.iterate_le_dominating_scale R 5)⟩, ⟨⟨1, one_pos, le_rfl, fun i j => by simp⟩,
      (LinearMap.finrank_range_of_inj i).trans (finrank_fin_fun ℚ), l.lie,
      fun y h => (congrArg (· ∈ D'.X) (add_zero _)).mp (l.mem y (hXComponentEq.le h)), by simp, f.2.trans (Submodule.span_mono ?_)⟩, Condition.mono (h.iterate_le_dominating_scale R 4) s2⟩
  rintro _ ⟨ω, c, _, ⟨v, rfl⟩, rfl⟩
  exact ⟨ω, v, c, rfl⟩
end PureShimuraBounds2.LatticeExpressionJoinBound
