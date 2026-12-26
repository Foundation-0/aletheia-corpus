/- Reading edition
Shows proportionality is preserved by shear monomial maps and splits along tensor
products, then combines product compatibility of bases with admissibility hypotheses to
derive the main assembled statement.
-/

import P.Shimura.S.SizeMonotonicityAndDenominators
import P.SpecialSubvarieties.D.DescentTreeIngredients
import P.Shimura.P.ProportionalThetaProducts
import P.SpecialSubvarieties.C.ConjugateCountAndSpanSizeBounds
import P.SpecialSubvarieties.L.LevelIndexedStatementFramework

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.T
open Matrix PureShimura2 PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace MixedDatum ShimuraComponentBounds ShimuraComponentBounds.Morphism3
open PureShimuraBounds2 (ScaleAtLeast65536 A coeffBound2 scaledThetaPairs)
open Siegel2 (NonzeroScalarProportional)
open MixedShimura2 (reindexedBlockDiagonal co monomialMap)
open MixedShimura2.C (projectively_equivalent_symm projectively_equivalent_trans)
variable {g r M : ℕ}

theorem proportional_shear_product {𝔲 : MixedShimura2.Sub r} (𝒟 : MixedShimura2.AsympMonotone g r M 𝔲) {c c'} (h : NonzeroScalarProportional c c') : NonzeroScalarProportional (monomialMap 𝒟.α c) fun i => ∏ k, c' k ^ 𝒟.α i k := by
  obtain ⟨N, n⟩ : ∃ N, ∀ i, (𝒟.α i).degree = N :=
    (isEmpty_or_nonempty _).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => (𝒟.hom i j).1⟩
  exact (funext fun i => Finsupp.prod_fintype _ _ fun _ => pow_zero _ : monomialMap 𝒟.α c' = _) ▸ MixedShimura2.C.proportional_homogeneous_monomials n h
theorem exists_scalar_of_proportional_product {κ ι : Type} {a a' : κ → ℂ} {b : ι → ℂ} {w} (h : NonzeroScalarProportional a a') (p : NonzeroScalarProportional (htPos2 a b) w) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ i, w i = a' i.1 * (s • b) i.2 :=
  let ⟨s, u, v⟩ := projectively_equivalent_trans (tensor_proportional2 (projectively_equivalent_symm h) ⟨1, one_ne_zero, (one_smul _ _).symm⟩) p
  ⟨s, u, fun i => (congrFun v i).trans (mul_left_comm _ _ _)⟩

variable {B B' : MixedDatum g} {B₂ : MixedDatum (g + g)} {E₂ : Datum2} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n} {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n}
theorem exists_iterated_contraction (normalize_permutation_endpoints : IsProductDatum e) {u} (h : u ∈ B₂.D.X) : (fun i => u (e (.inl i))) ∈ B.D.X ∧ (fun i => u (e (.inr i))) ∈ B'.D.X := by
  obtain ⟨_, _, rfl⟩ := exists_concat_eq e u
  rwa [concat_left_part, concat_right_part, ← concat_mem_domain_iff normalize_permutation_endpoints]
theorem admissible_extension_of_bases (x : LieAndAnalyticInputs) (normalize_permutation_endpoints : IsProductDatum e) (base_ad_cube_mul_vec : 3 ∣ M) {𝔲 otherSub : MixedShimura2.Sub r} (𝒟 : MixedShimura2.AsympMonotone g r M 𝔲) (otherMono : MixedShimura2.AsympMonotone g r M otherSub) {𝒮 doubledSub}
    (blockSumEmbedding : MixedShimura2.ThetaFamilyStructure g r M 𝒮) (hDoubledProp : MixedShimura2.ThetaFamilyStructure (g + g) (r + r) M doubledSub) {π₁ π₂ : MixedShimura2.PreservesUpper (g + g) (r + r) M → MixedShimura2.PreservesUpper g r M}
    (hπ : ∀ T ∈ MixedShimura2.siegelBlockMatrices g r, ∀ T' ∈ MixedShimura2.siegelBlockMatrices g r, ∀ k, co M (reindexedBlockDiagonal T T') k = co M T (π₁ k) * co M T' (π₂ k))
    (unitaryLieAlgebra : ∀ k k' : MixedShimura2.PreservesUpper g r M, k.1 = none ∨ k'.1 = none → ∃ i, π₁ i = k ∧ π₂ i = k') {n n' n₂ : ℕ} {θ : _ → Fin n → ℂ} {θ' : _ → Fin n' → ℂ}
    {Θ : _ → Fin n₂ → ℂ} {𝒯 blockFamily2 hFirstBound6} (b : B.D.Base M θ 𝒯) (b' : B'.D.Base M θ' blockFamily2) (b₂ : B₂.D.Base M Θ hFirstBound6) {𝔥 U} {G : RationalSubspace E₂.n} {W}
    (slotDegree : ∀ (z : B.P r) (z' : B'.P r), IsAdmissibleExtension (B := B₂) (𝔥, U) (reindexedBlockDiagonal z.1 z'.1, prob e z.2 z'.2) ↔ ExplicitAbc B B' e₂ 𝔥 G z z')
    (w : ∀ z, z ∈ W ↔ IsAdmissibleExtension (B := B₂) (𝔥, U) z) (hAdmissibleForm : ∀ X, MixedShimura2.IsAdmissibleExtension 𝔥 X → ∃ T T', X = reindexedBlockDiagonal T T')
    (v : (Fin 𝒟.n × Fin n → ℂ) × (Fin otherMono.n × Fin n' → ℂ)) :
    (∃ z z', ExplicitAbc B B' e₂ 𝔥 G z z' ∧ NonzeroScalarProportional (stateAt 𝒟.θ θ z) v.1 ∧ NonzeroScalarProportional (stateAt otherMono.θ θ' z') v.2) ↔ ∃ (c c' : _ → ℂ) (η : _ → ℂ) (t : _ → ℂ) (t' : _ → ℂ),
      (∃ p ∈ levelOrbit M W, NonzeroScalarProportional (stateAt (co M) Θ p) fun i => c (π₁ i.1) * c' (π₂ i.1) * η i.2) ∧
      scaledThetaPairs B₂.D.X Θ (fun y => θ fun i => y (e (.inl i))) (η, t) ∧ scaledThetaPairs B₂.D.X Θ (fun y => θ' fun i => y (e (.inr i))) (η, t') ∧
      (∀ i, v.1 i = (∏ k, c k ^ 𝒟.α i.1 k) * t i.2) ∧ ∀ i, v.2 i = (∏ k, c' k ^ otherMono.α i.1 k) * t' i.2 := by
  have mm : ∀ (z : B.P r) (z' : B'.P r), ExplicitAbc B B' e₂ 𝔥 G z z' → (z.1 ∈ MixedShimura2.siegelBlockMatrices g r ∧ z'.1 ∈ MixedShimura2.siegelBlockMatrices g r) ∧ hJT e z.2 z'.2 ∈ B₂.D.X :=
    fun z z' t => ⟨(MixedShimura2.LT.BlockSum.siegelBlockSum_mem_mixed_iff _ _).1 t.1.1, ((B₂.levelPowerOperator_prod.2.1 _ _).1 ((slotDegree _ _).2 t).2.1).2⟩
  have hSelfRel : ∀ {κ : Type} (c : κ → ℂ), NonzeroScalarProportional c c := fun c => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨z, z', t, q, q'⟩
    obtain ⟨⟨m, m'⟩, m₂⟩ := mm z z' t
    obtain ⟨s, s0, q⟩ := exists_scalar_of_proportional_product (proportional_shear_product 𝒟 (hSelfRel _)) q
    obtain ⟨s', hsSpec, q'⟩ := exists_scalar_of_proportional_product (proportional_shear_product otherMono (hSelfRel _)) q'
    refine ⟨co M z.1, co M z'.1, Θ (hJT e z.2 z'.2), s • θ z.2, s' • θ' z'.2, ⟨(reindexedBlockDiagonal z.1 z'.1, prob e z.2 z'.2), ⟨1, one_mem _, 1, one_mem _, _,
      (w _).2 ((slotDegree _ _).2 t), Prod.ext (MixedShimura2.arithmeticAction_one_apply _).symm (PrimeFiltrationFamily.arithmeticAction_one_apply _).symm⟩, 1, one_ne_zero, funext fun i => ?_⟩,
      ⟨_, m₂, 1, s, one_ne_zero, s0, ?_⟩, ⟨_, m₂, 1, s', one_ne_zero, hsSpec, ?_⟩, q, q'⟩
    · rw [one_smul, ← hπ _ m _ m']; rfl
    all_goals simp only [one_smul, concat_left_part, concat_right_part]
  rintro ⟨c, c', η, t, t', ⟨_, ⟨β, k, δ, l, ⟨T, u⟩, o, rfl⟩, pa⟩, ⟨u₁, n₁, s₁, r₁, i₁, j₁, q₁⟩, ⟨u2, n₂, s₂, r₂, i₂, j₂, q₂⟩, q, q'⟩
  replace o := (w _).1 o
  obtain ⟨T, T', rfl⟩ := hAdmissibleForm T o.1
  obtain ⟨u, u', rfl⟩ := exists_concat_eq e u
  have hSlotEq := (slotDegree (T, u) (T', u')).1 o
  obtain ⟨⟨m, m'⟩, m₂⟩ := mm _ _ hSlotEq
  replace pa := projectively_equivalent_trans (tensor_proportional2 (((hDoubledProp.mem β).1 k).2 _ o.1.1)
    ((b₂.sep _ m₂ _ (PrimeFiltrationFamily.arithmetic_action_mem_domain (((x.lv _ M).1 δ).1 l).1 m₂)).2 ⟨δ, l, rfl⟩)) pa
  have n1 := MixedShimura2.C.co_ne_zero hDoubledProp o.1.1
  have hModelNe := b₂.model.ne _ m₂
  obtain ⟨i, hi⟩ := Function.ne_iff.1 n1
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hModelNe
  have p1 := bracket2 (a' := fun k => c (π₁ k) * c' (π₂ k)) (fun k => ⟨(k, j), rfl, rfl⟩) hj pa n1
  have p2 := bracket2 (π₁ := Prod.snd) (π₂ := Prod.fst) (a' := η) (b' := fun k => c (π₁ k) * c' (π₂ k)) (fun k => ⟨(i, k), rfl, rfl⟩) hi
    (pa.imp fun s h => ⟨h.1, funext fun k => (mul_comm _ _).trans ((congrFun h.2 k).trans (congrArg (s * ·) (mul_comm _ _)))⟩) hModelNe
  rw [show co M (reindexedBlockDiagonal T T') = _ from funext (hπ _ m _ m')] at p1
  obtain ⟨i, hi⟩ := (blockSumEmbedding.off _ m).2 none
  obtain ⟨i', hi'⟩ := (blockSumEmbedding.off _ m').2 none
  have hFirstTerm := bracket2 (fun k => unitaryLieAlgebra k (none, i') (.inr rfl)) hi' p1 (MixedShimura2.C.co_ne_zero blockSumEmbedding m)
  have hSecondTerm := bracket2 (b' := c) (a' := c') (fun k => (unitaryLieAlgebra (none, i) k (.inl rfl)).imp fun _ => And.symm) hi (by simpa only [mul_comm] using p1)
    (MixedShimura2.C.co_ne_zero blockSumEmbedding m')
  have hThetaRel : ∀ v ∈ B₂.D.X, ∀ s : ℂ, s ≠ 0 → η = s • Θ v → NonzeroScalarProportional (θ u) (θ fun i => v (e (.inl i))) ∧
      NonzeroScalarProportional (θ' u') (θ' fun i => v (e (.inr i))) := fun v n s s0 h => by
    obtain ⟨γ, d, rfl⟩ := (b₂.sep _ m₂ _ n).1 (projectively_equivalent_trans p2 (projectively_equivalent_symm ⟨s, s0, h⟩))
    obtain ⟨ε, d1, ε', d2, rfl⟩ := (mem_congruence_product_iff normalize_permutation_endpoints x.lv base_ad_cube_mul_vec _).1 d
    have := (concat_mem_domain_iff normalize_permutation_endpoints _ _).1 m₂
    exact ⟨(b.sep _ this.1 _ (exists_iterated_contraction normalize_permutation_endpoints n).1).2 ⟨ε, d1, by rw [action_pair_concat, concat_left_part]⟩, (b'.sep _ this.2 _ (exists_iterated_contraction normalize_permutation_endpoints n).2).2 ⟨ε', d2, by rw [action_pair_concat, concat_right_part]⟩⟩
  exact ⟨_, _, hSlotEq, (funext q).symm.subst (tensor_proportional2 (proportional_shear_product 𝒟 hFirstTerm) (projectively_equivalent_trans (hThetaRel _ n₁ _ i₁ (congrArg Prod.fst q₁)).1 ⟨_, j₁, congrArg Prod.snd q₁⟩)),
    (funext q').symm.subst (tensor_proportional2 (proportional_shear_product otherMono hSecondTerm) (projectively_equivalent_trans (hThetaRel _ n₂ _ i₂ (congrArg Prod.fst q₂)).2 ⟨_, j₂, congrArg Prod.snd q₂⟩))⟩

set_option maxHeartbeats 400000 in
theorem main_of_finiteness_inputs (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (l1 : SpecialSubvarietyAxioms) (go : MixedShimura2.growthFunctionExists 8) (mu : ZilberPink3.boundedModelExistence) (scaleChain : PureShimuraBounds2.Ackermann2.UniformProjectionAndSpanExponentBound)
    (fa : ∀ S, uniformKernelLevelBound S → ∀ g M, ZilberPink3.logT 8 g M → ∀ i : LayeredIndex g M, Nonempty (QuasiperiodicLift S i)) : ProductComplexityStep := by
  rintro F S projectiveNumerator ⟨pd, ht⟩ g M lv ⟨r, 𝔲, 𝒟, B⟩ f R ⟨hFiniteType, hSubAddSingle⟩ otherSub otherMono B' E₂ e₂ 𝔥 G ⟨ft', sa'⟩ p₂ s₂ hSectionInput3 ⟨N, coordGrading, down⟩ hAdmissibleForm
  dsimp only at *
  have inducedMap := projectiveNumerator.inducedMap.toMonotoneWithAckermannLowerBound
  obtain ⟨hModelPeriods, hModelSpec, rR, hRRSpec⟩ := ZilberPink3.layeredSizeAtMost.hundred_le_lam lv hFiniteType.1
  replace hModelPeriods : ScaleAtLeast65536 R := hModelPeriods
  have base_ad_cube_mul_vec : 3 ∣ M := (Nat.dvd_factorial three_pos (le_trans (by omega) (GrowthBounds.le_E 9 (g + 65536)))).trans lv.2
  obtain ne | ⟨z₀, zPrime, t₀⟩ := (em (∃ z z' : _ × _, ExplicitAbc (r := r) B B' e₂ 𝔥 G z z')).symm
  · exact fun _ _ _ _ _ ⟨z, z', t, _⟩ => absurd ⟨z, z', t⟩ ne
  have hRRLe : R + R ≤ F R := (PureShimuraBounds2.K.le_ack_six_of_scale_bound hModelPeriods _).trans ((ShimuraComponentBounds.ackIterate_mono (by omega) R).trans (inducedMap.le R))
  have a2 := lt_growth_self inducedMap (F R)
  have a7 : F (F R) ≤ F^[5] (F (F R)) := iterate_mono_count inducedMap (Nat.zero_le 5) _
  have hBaseProp2 := hFiniteType.1.2
  obtain ⟨D₂, e, normalize_permutation_endpoints, sd⟩ := pd B.D B'.D R hSubAddSingle.1 sa'.1
  obtain ⟨B₂, rfl, hB2Spec⟩ := projectiveNumerator.main_reduction (g + g) D₂ (F R) (by omega) sd
  obtain ⟨U, hUSpec, slotDegree⟩ := exists_target_index_with_bounds (r := r) a x scaleChain inducedMap projectiveNumerator.red normalize_permutation_endpoints p₂ (blockSize_mono hSubAddSingle (by omega)) (blockSize_mono sa' (by omega)) hB2Spec (sizeAtMost_mono s₂ (by omega)) G
  replace hUSpec := hUSpec N (by omega) _ (L.compatible_of_admissible t₀.2) down
  replace slotDegree := slotDegree 𝔥
  have fin : A 1 (F (F^[5] (F (F R)))) ≤ PureShimuraBounds2.hxPolar F R := ((ShimuraComponentBounds.ackIterate_mono (by omega) _).trans (inducedMap.le _)).trans
    ((apply_le_iterate_succ5 inducedMap (apply_le_iterate_succ5 inducedMap (m := 7) le_rfl)).trans (iterate_mono_count inducedMap (by omega) R))
  generalize F^[5] _ = Y at a7 hUSpec fin
  have hGraphY := lt_growth_self inducedMap Y
  have y : ScaleAtLeast65536 Y := le_trans hModelPeriods (by omega)
  obtain ⟨c, 𝒮, hg⟩ := (go g).up M lv
  obtain ⟨c₂, doubledSub, hg₂⟩ := (go (g + g)).approximable_level_step_sub_inv M lv
  have blockSumEmbedding := a.b.hMLeB2 g r M c 𝒮 hg
  have hDoubledProp := a.b.hMLeB2 _ (r + r) M c₂ doubledSub hg₂
  obtain ⟨π₁, π₂, hπ, unitaryLieAlgebra⟩ := (a.b.hB1 g r).2 g r M
  obtain ⟨dData, d1, d2⟩ := mu _ M c₂ doubledSub hg₂ (r + r) ⊥ (F R) sd.1 (by omega) (by omega) (by omega)
    (fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero) bot_le
  have hChainLe := (iterate_bound_step inducedMap (m := 1) (R := R) (k := 4) sd.1 le_rfl).trans a7
  obtain ⟨f₂⟩ := fa S projectiveNumerator.exists_scheme_bound_of_orthogonality _ M lv.approximable_level_step_sub_inv ⟨r + r, ⊥, dData, B₂⟩
  have H := ht _ M lv.approximable_level_step_sub_inv _ f₂ Y ⟨⟨⟨hFiniteType.1.1.trans (by omega), show g + g + (r + r) ≤ Y by omega⟩, d1.trans hChainLe, fun i => (d2 i).trans hChainLe, bot_le⟩,
    blockSize_mono hB2Spec a7⟩ (𝔥, U) _ ((slotDegree _ _).2 t₀) ⟨MixedShimura2.budget_mono2 hSectionInput3 (by omega), hUSpec⟩
  have w := (((l1 _ (r + r) B₂).2 (𝔥, U) _).1 ((slotDegree _ _).2 t₀)).2
  have hBoundY : PureShimuraBounds2.logT M Y := ⟨lv.1, base_ad_cube_mul_vec, by omega⟩
  have hSizeY := sizeAtMost_mono hSubAddSingle.1 (show R ≤ Y by omega)
  have hRangeAux4 := sizeAtMost_mono sa'.1 (show R ≤ Y by omega)
  have hSympSize := sizeAtMost_mono hB2Spec.1 a7
  obtain ⟨α, hAdjointPairs, hkAddTwo, hLower⟩ := consequence_of_common_and_shared (fun i => e (.inl i)) y (fun u h => (exists_iterated_contraction normalize_permutation_endpoints h).1) fun u v => by
    obtain ⟨_, _, rfl⟩ := exists_concat_eq e u
    obtain ⟨_, _, rfl⟩ := exists_concat_eq e v
    rw [ad_concat_mulVec normalize_permutation_endpoints, concat_left_part, concat_left_part, concat_left_part]
  obtain ⟨α', k1', hk2Right, hLowerRight⟩ := consequence_of_common_and_shared (fun i => e (.inr i)) y (fun u h => (exists_iterated_contraction normalize_permutation_endpoints h).2) fun u v => by
    obtain ⟨_, _, rfl⟩ := exists_concat_eq e u
    obtain ⟨_, _, rfl⟩ := exists_concat_eq e v
    rw [ad_concat_mulVec normalize_permutation_endpoints, concat_right_part, concat_right_part, concat_right_part]
  have hGraphRel := projectiveNumerator.nm.inducedMap _ _ α 0 M M Y hSympSize hSizeY hBoundY hBoundY hAdjointPairs (fun _ => PureShimuraBounds2.AlgebraicHeight.bounded_zero3 (le_trans (by decide) y)) hkAddTwo
  have G2 := projectiveNumerator.nm.inducedMap _ _ α' 0 M M Y hSympSize hRangeAux4 hBoundY hBoundY k1' (fun _ => PureShimuraBounds2.AlgebraicHeight.bounded_zero3 (le_trans (by decide) y)) hk2Right
  simp only [hLower, hLowerRight] at hGraphRel G2
  have u1 := (ShimuraComponentBounds.ackIterate_mono (m := 1) (by omega) Y).trans (inducedMap.le Y)
  have := complexInvariant_monomial_product (le_trans y hGraphY.le) π₁ π₂ (fun i k => 𝒟.α i k) (fun i k => otherMono.α i k) ⟨(card_le_A_one y (by omega) (by omega) hBoundY.2.2).trans u1,
    (card_le_A_one y (by omega) (by omega) hBoundY.2.2).trans u1, hFiniteType.2.1.trans (by omega), ft'.2.1.trans (by omega), (projectiveNumerator.nm.nm _ M Y hSizeY hBoundY).r,
    (projectiveNumerator.nm.nm _ M Y hRangeAux4 hBoundY).r, (projectiveNumerator.nm.nm _ M Y hSympSize hBoundY).r⟩ (fun i k => (Finsupp.le_degree k _).trans ((hFiniteType.2.2.1 i).trans (by omega)))
    (fun i k => (Finsupp.le_degree k _).trans ((ft'.2.2.1 i).trans (by omega))) H hGraphRel G2
  exact complexInvariant_congr_mono this fin (admissible_extension_of_bases x normalize_permutation_endpoints base_ad_cube_mul_vec 𝒟 otherMono blockSumEmbedding hDoubledProp hπ unitaryLieAlgebra ((S.C _).base M lv.1 base_ad_cube_mul_vec).1 ((S.C _).base M lv.1 base_ad_cube_mul_vec).1
    ((S.C _).base M lv.1 base_ad_cube_mul_vec).1 slotDegree w hAdmissibleForm)

end MixedShimura3.T
