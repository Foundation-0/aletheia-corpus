/- Reading edition
Combines local estimates for reordered coordinates to derive the alternative between
normalized orders zero or eight and uniform bounds with an edge or local condition in each
direction.
-/

import P.Arithmetic.W.WeightedDifferentialIntegrality
import P.Arithmetic.P.PlaceOrdersAndZeroCriteria

noncomputable section
namespace ArithmeticCore.QuadrilateralBound.WeightedWronskian
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples Equiv

section
variable {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [CharZero F] [Algebra K F]
  {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {L Θ : Γ} {d : S.Dir} {q : F → F} {T : Set F}
  {v : Valuation F Γ}
local notation "ι" => algebraMap K F

theorem local_block_bounds_and_orders (hY : DirectionalOrderEstimates) (s : DiophantineExamples.NondegenerateSolution D u) (hC : IsCurveFunctionField K F) (hA : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e)
    (hn : UniformValuationHypotheses u S L Θ) (E : agreesWithPlaceOn S q T d v) (hx : fourthPowerComparisonSet D (S.δ d) u ⊆ T) (hRatioMem16 : ∀ i j, u i / u j ∈ T) :
    (∀ m c, (S.w d (selectedColumn u m 0) = S.w d (selectedColumn u m 1) → v ((firstPairLogDeriv D (selectedColumn u m) + ι c) ^ 7) ≤ 1) ∧
      (FirstPairBelowLast (S.w d) (selectedColumn u m) → v (weightedSeventhPower D (selectedColumn u m) (ι c)) ≤ 1) ∧ (S.w d (selectedColumn u m 0) < S.w d (selectedColumn u m 1) →
        v (weightedCorrectedFourthPower D (selectedColumn u m) (ι c)) ≤ 1 ∧ (v (weightedCorrectedFourthPower D (selectedColumn u m) (ι c)) = 1 → ∀ i, normalizedCoordOrder v u i = 0 ∨ normalizedCoordOrder v u i = 8) ∧
        (secondaryOrder (S.w d (selectedColumn u m 0 / selectedColumn u m 1)) = 8 → lam D (selectedColumn u m) ∈ T →
          v (differentialForm D (selectedColumn u m) 1 - quadraticCorrection D (selectedColumn u m) (ι c) - hNonneg7 D (selectedColumn u m)) < v (hNonneg7 D (selectedColumn u m))))) ∧
    ((¬ ∃ m, S.w d (selectedColumn u m 0) < S.w d (selectedColumn u m 1)) → v (weightedFourthPower D u) ≤ 1 ∧ ∀ i, normalizedCoordOrder v u i = 0) := by
  obtain ⟨hVal, ⟨t, ht⟩, h3, h4, hGrowthScale⟩ := E
  have hE : ∀ g ∈ v.valuationSubring, D g ∈ v.valuationSubring := fun g hg => by simpa using smul_derivation_mem_valuationSubring hVal h3 1 g hg
  have hYApplied := hY K F D u s S L Θ hn hA d q ⟨v, hVal, ⟨t, ht⟩, h3, h4, fun g hg => hGrowthScale g (hx hg)⟩
  have O := hn.2.2.2.2.2.2 d
  have z := paired_maxima_of_add_lt_sup s O.2.1
  have un : ∀ i j, secondaryOrder (S.w d (u i / u j)) = 0 → v (u i / u j) = 1 := fun i j h =>
    valuation_eq_one_of_order_eq_zero hVal (div_ne_zero (s.ne i) (s.ne j)) ((hGrowthScale _ (hRatioMem16 i j)).1.symm.trans h)
  have hEqWeightRatioOne : ∀ i j, S.w d (u i) = S.w d (u j) → v (u i / u j) = 1 := fun i j h =>
    un i j (by rw [valuation_div_eq_one_of_eq (s.ne j) h, valuation_order_one5])
  have hSecondJointOfDom : ∀ p, (∀ i, v (u i / u p) ≤ 1) → ∀ i, normalizedCoordOrder v u i = secondaryOrder (v (u i / u p)) := fun p h i => by
    rw [DiophantineExamples.normalizedCoordOrder, ← valuation_eq_max_iff.2 fun j => (div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 (s.ne p)))).1 (map_div₀ v _ _ ▸ h j),
      valuation_order_div3 (s.ne i) (s.ne p)]
  have hSecondJointOfMax : ∀ p, S.w d (u p) = maxCoordValuation (S.w d) u → ∀ i, normalizedCoordOrder v u i = secondaryOrder (v (u i / u p)) := fun p h =>
    hSecondJointOfDom p fun i => (hGrowthScale _ (hRatioMem16 i p)).2 (valuation_div_le_one_of_le (h ▸ z.le i))
  refine ⟨fun m c => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · exact (pow_mem (add_mem (log_deriv_mem_of_valuation_one hE (hEqWeightRatioOne _ _ h)) (algebra_map_mem_valuation_subring2 hVal c)) 7 : _ ∈ v.valuationSubring)
  · obtain ⟨-, e2, hValFactor⟩ := (z.selectedColumn m).small (h.1.trans_le ((z.selectedColumn m).le 3))
    exact weighted_seventh_power_le_one hVal ht hE (reindex_preserves_sum_and_fourth s m).1 (algebra_map_mem_valuation_subring2 hVal c) (hEqWeightRatioOne _ _ (e2.trans hValFactor.symm)) fun i => by
      have := hA v hVal ⟨t, ht⟩ (blockPermutation m i)
      rwa [hSecondJointOfMax _ hValFactor] at this
  · obtain ⟨-, e2, hValFactor⟩ := (z.selectedColumn m).pair_maxima_of_strict_lt h
    obtain ⟨m1, -, hLamEq12, -⟩ := strict_reindex_local_properties s O h
    have n := (reindex_preserves_sum_and_fourth s m).1
    have h1 : v (selectedColumn u m 1 / selectedColumn u m 3) = 1 := un _ _ (hYApplied _ m1).1
    have h2 : v (selectedColumn u m 2 / selectedColumn u m 3) = 1 := hEqWeightRatioOne _ _ (e2.trans hValFactor.symm)
    have o : ∀ j, normalizedCoordOrder v u (blockPermutation m j) = secondaryOrder (v (selectedColumn u m j / selectedColumn u m 3)) := fun j => hSecondJointOfMax _ hValFactor _
    have hSecondJointBlock : normalizedCoordOrder v u (blockPermutation m 0) = secondaryOrder (v (selectedColumn u m 0 / selectedColumn u m 1)) := by
      rw [o, ← div_mul_div_cancel₀ (n 1), map_mul, h1, mul_one]
    obtain ⟨a1, a2, a3⟩ := corrected_fourth_bound_and_order_cases hVal ht hE n (algebra_map_mem_valuation_subring2 hVal c) h1 h2 (hSecondJointBlock ▸ hA v hVal ⟨t, ht⟩ (blockPermutation m 0))
    refine ⟨a1, fun y i => ?_, fun y hl => a3 ((hGrowthScale _ (hRatioMem16 _ _)).1.symm.trans y) ?_ ?_⟩
    · obtain ⟨j, rfl⟩ := reindex_surjective m i
      fin_cases j
      · exact hSecondJointBlock.symm ▸ a2 y
      · exact .inl ((o 1).trans (by rw [h1, valuation_order_one5]))
      · exact .inl ((o 2).trans (by rw [h2, valuation_order_one5]))
      · exact .inl ((o 3).trans (by rw [div_self (n 3), map_one, valuation_order_one5]))
    · exact valuation_eq_one_of_order_eq_zero hVal (fun e => hn.1 (by rw [← hLamEq12, e, map_zero])) (by rw [← (hGrowthScale _ hl).1, hLamEq12, hn.2.1])
    · exact GaussNorm.PlaceOrders.exists_const_sub_lt_one_of_nontrivial_place hC hVal (fun e => by simp [e, valuation_order_zero3] at ht)
        (uniformizer_and_log_deriv_bounds (E := D) (m := 1) hVal ht hE (fun e => by simp [e, valuation_order_zero3] at ht) ht).1 h1.le
  · obtain ⟨a, e0, e2⟩ := pairwise_eq_of_no_strict_reindex h
    have h1 : v (u 1 / u 3) = 1 := un _ _ (hYApplied u (by simp [a])).1
    have h0 := hEqWeightRatioOne _ _ e0
    have h2 := hEqWeightRatioOne _ _ e2
    have al : ∀ i, v (u i / u 3) = 1 := fun i => by
      fin_cases i
      exacts [(by rw [← div_mul_div_cancel₀ (s.ne 1), map_mul, h0, h1, mul_one] : v (u 0 / u 3) = 1), h1, h2,
        hEqWeightRatioOne 3 3 rfl]
    refine ⟨(weighted_fourth_powers_mem hE (log_deriv_mem_of_valuation_one hE h1) (log_deriv_mem_of_valuation_one hE h0) (zero_mem _) (by simpa using natCast_inv_mem_valuationSubring hVal 7) ?_).1,
      fun i => by rw [hSecondJointOfDom 3 fun j => (al j).le, al, valuation_order_one5]⟩
    show v _ ≤ 1
    rw [wt, map_mul, map_div₀ v (_ ^ 2), map_pow, map_pow, h0, h1, h2]; simp
end

theorem _root_.ArithmeticCore.QuadrilateralBound.order_dichotomy_of_local_estimates : OrderDichotomyFromLocalInput := by
  intro hY K F _ _ _ _ _ D u s hC hA k
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let κ := fun m => algebraMap K F (signedKappa k m)
  refine ⟨{2, weightedFourthPower D u} ∪ Set.range (fun p : Fin 4 × Fin 4 => u p.1 / u p.2) ∪ ⋃ m, {g | g ∈ blockTestList D (selectedColumn u m) (κ m)},
    ((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_iUnion fun m => List.finite_toSet _), ?_⟩
  rintro B T C L Θ hB hT hN ⟨x0, d0, v0, hStandardEnv, z0, hTraceLift⟩
  have hRealPartMem : ∀ e, weightedFourthPower D u ∈ directionTestSet C e := fun e => (hT _ _).2 (.inl (.inl (.inr rfl)))
  have hRatioMem16 : ∀ e i j, u i / u j ∈ directionTestSet C e := fun e i j => (hT _ _).2 (.inl (.inr ⟨(i, j), rfl⟩))
  have hJetMemSubspace : ∀ e m (j : Fin 6), (blockTestList D (selectedColumn u m) (κ m)).get j ∈ directionTestSet C e := fun e m j =>
    (hT _ _).2 (.inr (Set.mem_iUnion.2 ⟨m, List.get_mem _ _⟩))
  have hUMemB : ∀ i, u i ∈ B := fun i => hB (.inl (.inl ⟨i, rfl⟩))
  have dir := C.nonempty_dir s fun g hg => hB (.inl hg)
  obtain ⟨hNonneg, hCoordAux, hCoeffNe, hCoordFour, hCoordFive, -⟩ := (hN x0).1
  have hDefectData := fun x => (hN x).1.2.2.2.2.2.1
  have hModularRelation := fun e : VertexDirection C => (hN e.1).1.2.2.2.2.2.2 e.2
  have hAuxHeightBound := fun x => paired_maxima_of_add_lt_sup s (hDefectData x).2.1
  have hTopGram := fun e => paired_maxima_of_add_lt_sup s (hModularRelation e).2.1
  have n := fun m => (reindex_preserves_sum_and_fourth s m).1
  obtain ⟨τ, c0, c1⟩ : ∃ τ, (∀ x, (C.S x).projectedUnitValuation 2 = τ) ∧ ∀ e, W C e 2 = τ := by
    have a := base_valuation_algebra_map_eq C 2 (fun e => by rw [map_ofNat]; exact (hT _ _).2 (.inl (.inl (.inl rfl)))) x0
    have b := fun e : VertexDirection C => direction_eq_base_on_constants (C.S e.1) e.2 2
    simp only [map_ofNat] at a b
    exact ⟨_, a, fun e => (b e).trans (a _)⟩
  have hTauLtOne : τ < 1 := c0 x0 ▸ (two_small_all_dirs (C.S x0)).1
  have hTauNeZero : τ ≠ 0 := c0 x0 ▸ (Valuation.ne_zero_iff _).2 two_ne_zero
  have hTauOrdZero : secondaryOrder τ = 0 := c0 x0 ▸ (C.S x0).real2 2
  have hMonomialNeZero : ∀ a b c : ℕ, τ ^ a * Θ ^ b * L ^ c ≠ 0 := fun a b c => by simp [hTauNeZero, hCoeffNe, hNonneg]
  have hTwoMonoOrdZero : ∀ a b : ℕ, secondaryOrder (τ ^ a * Θ ^ b) = 0 := fun a b => by
    rw [valuation_order_mul29 (pow_ne_zero _ hTauNeZero) (pow_ne_zero _ hCoeffNe), valuation_order_pow16 hTauNeZero, valuation_order_pow16 hCoeffNe, hTauOrdZero, hCoordFour]; simp
  have hMonoOrdZero : ∀ a b c : ℕ, secondaryOrder (τ ^ a * Θ ^ b * L ^ c) = 0 := fun a b c => by
    rw [valuation_order_mul29 (by simp [hTauNeZero, hCoeffNe]) (pow_ne_zero _ hNonneg), valuation_order_pow16 hNonneg, hTwoMonoOrdZero, hCoordAux]; simp
  have cross : ∀ e e', C.Edge e e' → ∀ i j, W C e' (u i) < W C e' (u j) ↔ W C e (u i) < W C e (u j) :=
    fun e e' he i j => by rw [← not_le, ← not_le, valuation_le_iff_across_edge C he (s.ne i) (hRatioMem16 e j i)]
  have hEdgeIff : ∀ e e', C.Edge e e' → ∀ m, FirstPairBelowLast (W C e') (selectedColumn u m) ↔ FirstPairBelowLast (W C e) (selectedColumn u m) :=
    fun e e' he m => and_congr (cross e e' he _ _) (cross e e' he _ _)
  have en := fun (e : VertexDirection C) v (E : agreesWithPlaceOn (C.S e.1) (C.q e.1 e.2) (directionTestSet C e) e.2 v) =>
    local_block_bounds_and_orders hY s hC hA (hN e.1).1 E (hT _ _).1 (hRatioMem16 e)
  have hSubspaceMemAlg : ∀ (e : VertexDirection C) m g, g ∈ directionTestSet C e → (∀ R : Subalgebra K F, (firstPairLogDeriv D (selectedColumn u m) + κ m) ^ 7 ∈ R ∧
      weightedSeventhPower D (selectedColumn u m) (κ m) ∈ R ∧ weightedFourthPower D (selectedColumn u m) ∈ R ∧ weightedCorrectedFourthPower D (selectedColumn u m) (κ m) ∈ R → g ∈ R) →
      (∀ v, agreesWithPlaceOn (C.S e.1) (C.q e.1 e.2) (directionTestSet C e) e.2 v → v g ≤ 1) → (∃ e', C.Edge e e') ∨ 0 ≤ secondaryOrder (W C e g) := by
    intro e m g hg hf he
    rcases C.kinds e.1 e.2 with h | ⟨R, r1, r2⟩ | ⟨v, E⟩
    · exact .inl h
    · exact .inr (r2 g (hf R (weighted_forms_mem_subalgebra (fun g h => (r2 g h).1) (fun i => r1 _ (hUMemB _)) (R.algebraMap_mem _)))).2.2.2
    · exact .inr (((valuation_le_one_iff_order_nonneg2 E.1).1 (he v E)).trans_eq (E.2.2.2.2 g hg).1.symm)
  have hCancelDichotomy : ∀ x d m, FirstPairBelowLast ((C.S x).w d) (selectedColumn u m) → (∀ d', FirstPairBelowLast ((C.S x).w d') (selectedColumn u m)) ∨
      ∀ i, (C.S x).projectedUnitValuation (u i) = maxCoordValuation (C.S x).projectedUnitValuation u := fun x d m h => by
    refine (Classical.em (FirstPairBelowLast (C.S x).projectedUnitValuation (selectedColumn u m))).imp (fun a d' => ⟨DirectionalValuationSystem.direction_lt_of_base_lt9 _ d' a.1, DirectionalValuationSystem.direction_lt_of_base_lt9 _ d' a.2⟩) fun a i => ?_
    obtain ⟨j, rfl⟩ := reindex_surjective m i
    refine ((hAuxHeightBound x).selectedColumn m).all a (((hAuxHeightBound x).selectedColumn m).ex.elim (fun e => le_antisymm (((hAuxHeightBound x).selectedColumn m).le 3) ?_) id) j
    exact e ▸ DirectionalValuationSystem.base_indicator_le_of_direction_le _ d h.2.le
  have g1 : firstPairLogDeriv D (selectedColumn u 2) + κ 2 - (firstPairLogDeriv D (selectedColumn u 1) + κ 1) = sumLogDerivRatios D u := by
    show logDeriv2 D (u 2 / u 3) + κ 1 - (logDeriv2 D (u 1 / u 0) + κ 1) = _
    rw [sumLogDerivRatios, log_deriv_div4 (s.ne 1) (s.ne 0), log_deriv_div4 (s.ne 0) (s.ne 1)]; ring
  have hAllMaxCase : ∀ x, (∀ i, (C.S x).projectedUnitValuation (u i) = maxCoordValuation (C.S x).projectedUnitValuation u) →
      (C.S x).projectedUnitValuation (1 * sumLogDerivRatios D u ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 ∧ (C.S x).projectedUnitValuation (1 * (-sumLogDerivRatios D u) ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 :=
    fun x h => by
      rw [one_mul, one_mul, map_pow, map_pow, Valuation.map_neg, and_self, ← c0 x]
      refine (hN x).2 ?_
      rw [pairMaxRatio, h, h, h, h, max_self, min_self, div_self (h 0 ▸ (Valuation.ne_zero_iff _).2 (s.ne 0))]
  have hFirstLtMax : W C ⟨x0, d0⟩ (u 0) < maxCoordValuation (W C ⟨x0, d0⟩) u := ((hTopGram ⟨x0, d0⟩).le 0).lt_of_ne fun e => z0.ne (valuation_eq_max_iff.2 fun j =>
    (div_le_one₀ (zero_lt_iff.2 (v0.ne_zero_iff.2 (s.ne 0)))).1 (map_div₀ v0 _ _ ▸
      (hStandardEnv.2.2.2.2 _ (hRatioMem16 ⟨x0, d0⟩ j 0)).2 (valuation_div_le_one_of_le (((hTopGram ⟨x0, d0⟩).le j).trans e.ge))))
  obtain ⟨A1, A2, hSmallRest⟩ := (hTopGram ⟨x0, d0⟩).small hFirstLtMax
  have hNotCancelBlock : ¬ FirstPairBelowLast (W C ⟨x0, d0⟩) (selectedColumn u 2) := fun h => h.1.not_ge (A1.le.trans A2.ge)
  have I : ∀ e, W C e (if FirstPairBelowLast (W C e) (selectedColumn u 2) then (firstPairLogDeriv D (selectedColumn u 1) + κ 1) ^ 7 else (firstPairLogDeriv D (selectedColumn u 2) + κ 2) ^ 7) ≤
      τ ^ 7 * Θ ^ 4 * L ^ 7 := by
    refine (directional_maximum_dichotomy C _ (hMonomialNeZero _ _ _) (hMonoOrdZero _ _ _) (fun e => .inr ?_) (fun e e' he => if_congr (hEdgeIff e e' he 2) rfl rfl)
      (fun x d d' h => ?_) fun e => ?_).resolve_right fun h => ?_
    · split_ifs
      exacts [hJetMemSubspace e 1 2, hJetMemSubspace e 2 2]
    · by_cases a : FirstPairBelowLast (W C ⟨x, d⟩) (selectedColumn u 2) <;> by_cases b : FirstPairBelowLast (W C ⟨x, d'⟩) (selectedColumn u 2) <;>
        simp only [a, b, if_true, if_false] at h ⊢
      · rw [sub_self, map_zero]; exact zero_le'.trans_lt h
      · have := (hAllMaxCase x ((hCancelDichotomy x d 2 a).resolve_left fun y => b (y d'))).1
        rw [← g1] at this
        have := scaled_pow_sub_lt_of_sub_pow_lt (C.S x).projectedUnitValuation (this.trans_lt (by rwa [one_mul]))
        rwa [one_mul, one_mul] at this
      · have := (hAllMaxCase x ((hCancelDichotomy x d' 2 b).resolve_left fun y => a (y d))).2
        rw [← g1, neg_sub] at this
        have := scaled_pow_sub_lt_of_sub_pow_lt (C.S x).projectedUnitValuation (this.trans_lt (by rwa [one_mul]))
        rwa [one_mul, one_mul] at this
      · rw [sub_self, map_zero]; exact zero_le'.trans_lt h
    · split_ifs with a
      · have := ((hTopGram e).selectedColumn 2).small (a.1.trans_le ((hTopGram e).le 1))
        exact hSubspaceMemAlg e 1 _ (hJetMemSubspace e 1 2) (fun _ h => h.1) fun v E => ((en e v E).1 1 _).1 (this.2.2.trans this.2.1.symm)
      · refine hSubspaceMemAlg e 2 _ (hJetMemSubspace e 2 2) (fun _ h => h.1) fun v E => ((en e v E).1 2 _).1 ?_
        have := (hTopGram e).ex.elim (fun y => ((hTopGram e).selectedColumn 2).all a y 1) id
        exact ((hTopGram e).t2.2 this).trans this.symm
    · obtain ⟨h1, h2⟩ := h ⟨x0, d0⟩
      simp only [if_neg hNotCancelBlock] at h1 h2
      have hSeventhPowNeZero : (firstPairLogDeriv D (selectedColumn u 2) + κ 2) ^ 7 ≠ 0 := fun e => by rw [e, map_zero] at h1; exact not_lt_zero' h1
      have hStdEnvApplied := valuation_eq_one_of_order_eq_zero hStandardEnv.1 hSeventhPowNeZero ((hStandardEnv.2.2.2.2 _ (hJetMemSubspace ⟨x0, d0⟩ 2 2)).1.symm.trans h2)
      have y2 := valuation_eq_one_of_order_eq_zero hStandardEnv.1 (div_ne_zero (s.ne 2) (s.ne 3)) ((hStandardEnv.2.2.2.2 _ (hRatioMem16 ⟨x0, d0⟩ 2 3)).1.symm.trans
        (by rw [valuation_div_eq_one_of_eq (s.ne 3) (A2.trans hSmallRest.symm), valuation_order_one5]))
      rw [map_div₀, div_eq_one_iff_eq (v0.ne_zero_iff.2 (s.ne 3))] at y2
      have hTraceY := hTraceLift y2
      rw [sub_eq_add_neg, ← map_neg] at hTraceY
      rw [map_pow] at hStdEnvApplied
      exact (pow_lt_one₀ zero_le' hTraceY (by norm_num)).ne hStdEnvApplied
  have U : ∀ x, (∀ i, (C.S x).projectedUnitValuation (u i) = maxCoordValuation (C.S x).projectedUnitValuation u) → ∀ m,
      (C.S x).projectedUnitValuation (firstPairLogDeriv D (selectedColumn u m) + κ m) ^ 7 ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 := fun x h => by
    obtain ⟨d⟩ := dir x
    have a := base_le_of_direction_le (C.S x) d (hMonoOrdZero _ _ _) (I ⟨x, d⟩)
    have b : (C.S x).projectedUnitValuation (1 * (firstPairLogDeriv D (selectedColumn u 1) + κ 1) ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 ∧
        (C.S x).projectedUnitValuation (1 * (firstPairLogDeriv D (selectedColumn u 2) + κ 2) ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 := by
      split_ifs at a <;> rw [← one_mul (_ ^ 7 : F)] at a
      · exact ⟨a, by rw [sub_eq_iff_eq_add.1 g1]; exact (valuation_weighted_add_pow_le _ _ _ _ 7).trans (max_le (hAllMaxCase x h).1 a)⟩
      · refine ⟨?_, a⟩
        rw [show firstPairLogDeriv D (selectedColumn u 1) + κ 1 = -sumLogDerivRatios D u + (firstPairLogDeriv D (selectedColumn u 2) + κ 2) by rw [← g1]; ring]
        exact (valuation_weighted_add_pow_le _ _ _ _ 7).trans (max_le (hAllMaxCase x h).2 a)
    rw [one_mul, one_mul, map_pow, map_pow] at b
    have r : ∀ i j, logDeriv2 D (u i / u j) + algebraMap K F k = -(logDeriv2 D (u j / u i) + algebraMap K F (-k)) := fun i j => by
      rw [log_deriv_div4 (s.ne i) (s.ne j), log_deriv_div4 (s.ne j) (s.ne i), map_neg]; ring
    intro m
    fin_cases m
    exacts [(congrArg (· ^ 7) ((congrArg _ (r 0 1)).trans (Valuation.map_neg _ _))).trans_le b.1, b.1, b.2,
      (congrArg (· ^ 7) ((congrArg _ (r 3 2)).trans (Valuation.map_neg _ _))).trans_le b.2]
  have II : ∀ m e, FirstPairBelowLast (W C e) (selectedColumn u m) → W C e (weightedSeventhPower D (selectedColumn u m) (κ m)) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 := fun m => by
    rcases directional_maximum_dichotomy C (fun e => if FirstPairBelowLast (W C e) (selectedColumn u m) then weightedSeventhPower D (selectedColumn u m) (κ m) else 0) (hMonomialNeZero 7 4 7) (hMonoOrdZero _ _ _)
      (fun e => by split_ifs; exacts [.inr (hJetMemSubspace e m 3), .inl rfl]) (fun e e' he => if_congr (hEdgeIff e e' he m) rfl rfl)
      (fun x d d' h => by
        have a : FirstPairBelowLast ((C.S x).w d) (selectedColumn u m) := by_contra fun a => by
          rw [if_neg a, map_zero] at h; exact not_lt_zero' h
        rw [if_pos a] at h ⊢
        rcases hCancelDichotomy x d m a with y | y
        · rw [if_pos (y d'), sub_self, map_zero]; exact zero_le'.trans_lt h
        · have e : ∀ i, (C.S x).projectedUnitValuation (selectedColumn u m i / selectedColumn u m 3) = 1 := fun i => valuation_div_eq_one_of_eq (n m 3) ((y _).trans (y _).symm)
          rw [weightedSeventhPower, map_mul, map_div₀ _ (_ * _), map_mul, map_pow, e, e, e, mul_one, div_one, one_mul] at h
          exact absurd h (U x y m).not_gt)
      (fun e => by
        split_ifs with a
        · exact hSubspaceMemAlg e m _ (hJetMemSubspace e m 3) (fun _ h => h.2.1) fun v E => ((en e v E).1 m _).2.1 a
        · exact .inr (by rw [map_zero, valuation_order_zero3])) with h | h
    · exact fun e a => by simpa only [if_pos a] using h e
    have a : ∀ x d, (C.S x).w d (selectedColumn u m 2) = maxCoordValuation ((C.S x).w d) u ∧ (C.S x).w d (selectedColumn u m 3) = maxCoordValuation ((C.S x).w d) u :=
      fun x d => (((hTopGram ⟨x, d⟩).selectedColumn m).small (LT.lt.trans_le (by_contra fun a => by
        have := (h ⟨x, d⟩).1
        rw [if_neg fun y : FirstPairBelowLast _ _ => a y.1, map_zero] at this
        exact not_lt_zero' this) (((hTopGram ⟨x, d⟩).selectedColumn m).le 3))).2
    obtain ⟨i, j, hm⟩ := s.exists_nondegenerate_index
    obtain ⟨i, rfl⟩ := reindex_surjective m i
    obtain ⟨j, rfl⟩ := reindex_surjective m j
    rcases exists_nonzero_cross_ratio_deriv (n m) ⟨i, j, hm⟩ with y | y | y <;> obtain ⟨x, d, y⟩ := C.full _ (hUMemB _) _ (hUMemB _) y
    exacts [absurd y (((hTopGram ⟨x, d⟩).le _).trans (a x d).1.ge).not_gt,
      absurd y (((hTopGram ⟨x, d⟩).le _).trans (a x d).2.ge).not_gt, absurd y (((hTopGram ⟨x, d⟩).le _).trans (a x d).2.ge).not_gt]
  have hKappaLeL : ∀ m e, W C e (κ m) ≤ L := by
    have hLamNe12 : ∀ {g}, W C ⟨x0, d0⟩ g = L → g ≠ 0 := fun h e => hNonneg (by rw [← h, e, map_zero])
    have t1 := (c1 ⟨x0, d0⟩).trans_lt hTauLtOne
    have a : W C ⟨x0, d0⟩ (logDeriv2 D (u 2 / u 3)) ≤ L := by
      by_cases y : W C ⟨x0, d0⟩ (u 1) < W C ⟨x0, d0⟩ (u 0)
      · obtain ⟨-, -, hLamEq12, hBoundRest2⟩ := strict_reindex_local_properties s (hModularRelation ⟨x0, d0⟩) (m := 1) y
        exact (log_deriv_ratio_le_lam (n 1) (reindex_preserves_sum_and_fourth s 1).2.1 t1 ((hTopGram ⟨x0, d0⟩).selectedColumn 1) y.le hSmallRest (hLamNe12 hLamEq12) hCoordFive.le hBoundRest2).trans_eq hLamEq12
      · obtain ⟨hLamEq12, -, hBoundRest2, -⟩ := hModularRelation ⟨x0, d0⟩
        rw [show orderWithinPairs ((C.S x0).w d0) u = u by
          unfold orderWithinPairs; rw [if_neg y, if_neg (A2.trans hSmallRest.symm).not_gt]; rfl] at hLamEq12 hBoundRest2
        exact (log_deriv_ratio_le_lam s.ne (reindex_preserves_sum_and_fourth s 0).2.1 t1 (hTopGram ⟨x0, d0⟩) (not_lt.1 y) hSmallRest (hLamNe12 hLamEq12) hCoordFive.le hBoundRest2).trans_eq hLamEq12
    have b := I ⟨x0, d0⟩
    rw [if_neg hNotCancelBlock, map_pow] at b
    have c := (W C ⟨x0, d0⟩).map_sub_le (le_of_seventh_pow_le (b.trans (drop (mul_comm _ _) (mul_le_one'
      (pow_le_one₀ zero_le' hTauLtOne.le) (pow_le_one₀ zero_le' hCoordFive.le))))) a
    rw [show firstPairLogDeriv D (selectedColumn u 2) + κ 2 - logDeriv2 D (u 2 / u 3) = κ 2 from add_sub_cancel_left _ _] at c
    intro m e
    have f : W C e (κ 2) ≤ L := ((direction_eq_base_on_constants _ e.2 _).trans ((base_valuation_algebra_map_eq C _ (fun e => hJetMemSubspace e 2 0) x0 e.1).trans
      (direction_eq_base_on_constants _ d0 _).symm)).trans_le c
    have f' : W C e (algebraMap K F k) ≤ L := by rw [← Valuation.map_neg, ← map_neg]; exact f
    fin_cases m
    exacts [f', f, f, f']
  obtain ⟨f, f1, f2⟩ : ∃ f : VertexDirection C → F, (∀ e m, W C e (selectedColumn u m 0) < W C e (selectedColumn u m 1) → f e = weightedCorrectedFourthPower D (selectedColumn u m) (κ m)) ∧
      ∀ e, (¬ ∃ m, W C e (selectedColumn u m 0) < W C e (selectedColumn u m 1)) → f e = weightedFourthPower D u :=
    ⟨fun e => if h : ∃ m, W C e (selectedColumn u m 0) < W C e (selectedColumn u m 1) then weightedCorrectedFourthPower D (selectedColumn u h.choose) (κ h.choose) else weightedFourthPower D u,
      fun e m h => by
        have y : ∃ m, W C e (selectedColumn u m 0) < W C e (selectedColumn u m 1) := ⟨m, h⟩
        simp only [dif_pos y, (hTopGram e).ordered_block_unique y.choose_spec h], fun e h => dif_neg h⟩
  have mid : ∀ x d, (¬ ∃ m, (C.S x).projectedUnitValuation (selectedColumn u m 0) < (C.S x).projectedUnitValuation (selectedColumn u m 1)) → ∃ a y r, f ⟨x, d⟩ = a * y ^ 4 ∧
      weightedFourthPower D u = a * (y + r) ^ 4 ∧ (C.S x).projectedUnitValuation (a * r ^ 4) ≤ τ ^ 12 * Θ ^ 2 * L ^ 12 := fun x d h => by
    by_cases y : ∃ m, (C.S x).w d (selectedColumn u m 0) < (C.S x).w d (selectedColumn u m 1)
    swap
    · exact ⟨_, _, 0, f2 ⟨x, d⟩ y, by rw [add_zero]; rfl, by simp⟩
    obtain ⟨m, y⟩ := y
    obtain ⟨e1, e2, hValFactor⟩ := ((hTopGram ⟨x, d⟩).selectedColumn m).pair_maxima_of_strict_lt y
    obtain ⟨-, -, hLamEq12, hBoundRest2⟩ := strict_reindex_local_properties s (hModularRelation ⟨x, d⟩) y
    refine ⟨_, _, quadraticCorrection D (selectedColumn u m) (κ m), f1 ⟨x, d⟩ m y, by rw [sub_add_cancel]; exact (reindex_preserves_sum_and_fourth s m).2.2.symm, ?_⟩
    rw [← c0 x]
    exact weighted_correction_fourth_power_le (n m) (two_small_all_dirs _).1 ((DirectionalValuationSystem.base_indicator_le_of_direction_le _ d y.le).eq_of_not_lt fun a => h ⟨m, a⟩)
      (le_antisymm (DirectionalValuationSystem.base_indicator_le_of_direction_le _ d (e2.trans hValFactor.symm).le) (DirectionalValuationSystem.base_indicator_le_of_direction_le _ d (e2.trans hValFactor.symm).ge)) hCoeffNe hCoordFive.le
      (le_base_of_le_direction _ d hCoordFour (hBoundRest2 (hValFactor.trans ((hTopGram ⟨x, d⟩).selectedColumn m).sup_eq2.symm)).1) (base_le_of_direction_le _ d hCoordAux hLamEq12.le)
      (by rw [c0 x]; exact base_le_of_direction_le _ d (hMonoOrdZero _ _ _) (II m ⟨x, d⟩ ⟨(y.trans e1).trans_eq hValFactor.symm, e1.trans_eq hValFactor.symm⟩))
  have hFMemSubspace : ∀ e, f e ∈ directionTestSet C e := fun e => (Classical.em _).elim (fun ⟨m, y⟩ => f1 e m y ▸ hJetMemSubspace e m 4) fun y => f2 e y ▸ hRealPartMem e
  refine (directional_maximum_dichotomy C f (hMonomialNeZero 12 2 12) (hMonoOrdZero _ _ _) (fun e => .inr (hFMemSubspace e)) (fun e e' he => ?_) (fun x d d' h => ?_)
    fun e => ?_).symm.imp (fun h x d v E => ?_) fun h x => ?_
  · exact (Classical.em _).elim (fun ⟨m, y⟩ => (f1 e' m ((cross e e' he _ _).2 y)).trans (f1 e m y).symm) fun y =>
      (f2 e' fun ⟨m, a⟩ => y ⟨m, (cross e e' he _ _).1 a⟩).trans (f2 e y).symm
  · by_cases y : ∃ m, (C.S x).projectedUnitValuation (selectedColumn u m 0) < (C.S x).projectedUnitValuation (selectedColumn u m 1)
    · obtain ⟨m, y⟩ := y
      rw [f1 ⟨x, d'⟩ m (DirectionalValuationSystem.direction_lt_of_base_lt9 _ d' y), ← f1 ⟨x, d⟩ m (DirectionalValuationSystem.direction_lt_of_base_lt9 _ d y), sub_self, map_zero]
      exact zero_le'.trans_lt h
    obtain ⟨a, z, r, e1, e2, hValFactor⟩ := mid x d y
    obtain ⟨a', z', r', hAlgProj, hCentralizerBounds, hTwistedNeZero⟩ := mid x d' y
    have hScaledPowSub := scaled_pow_sub_lt_of_sub_pow_lt (C.S x).projectedUnitValuation (a := a) (x := z) (y := z + r) (n := 4)
      (by rw [add_sub_cancel_left, ← e1]; exact hValFactor.trans_lt h)
    rw [← e1, ← e2] at hScaledPowSub
    have hValEq := Valuation.map_eq_of_sub_lt _ hScaledPowSub
    have hScaledPowSubRev := scaled_pow_sub_lt_of_sub_pow_lt (C.S x).projectedUnitValuation (a := a') (x := z' + r') (y := z') (n := 4)
      (by rw [sub_add_cancel_left, Even.neg_pow (by decide), ← hCentralizerBounds, hValEq]; exact hTwistedNeZero.trans_lt h)
    rw [← hAlgProj, ← hCentralizerBounds, hValEq] at hScaledPowSubRev
    rw [← sub_add_sub_cancel _ (weightedFourthPower D u)]
    exact Valuation.map_add_lt _ hScaledPowSubRev hScaledPowSub
  · by_cases y : ∃ m, W C e (selectedColumn u m 0) < W C e (selectedColumn u m 1)
    · obtain ⟨m, y⟩ := y
      rw [f1 e m y]
      exact hSubspaceMemAlg e m _ (hJetMemSubspace e m 4) (fun _ h => h.2.2.2) fun v E => (((en e v E).1 m _).2.2 y).1
    · rw [f2 e y]
      exact hSubspaceMemAlg e 0 _ (hRealPartMem e) (fun _ h => (reindex_preserves_sum_and_fourth s 0).2.2 ▸ h.2.2.1) fun v E => ((en e v E).2 y).1
  · by_cases y : ∃ m, (C.S x).w d (selectedColumn u m 0) < (C.S x).w d (selectedColumn u m 1)
    · obtain ⟨m, y⟩ := y
      refine (((en ⟨x, d⟩ v E).1 m _).2.2 y).2.1 (f1 ⟨x, d⟩ m y ▸ valuation_eq_one_of_order_eq_zero E.1 (fun e => ?_)
        ((E.2.2.2.2 _ (hFMemSubspace ⟨x, d⟩)).1.symm.trans (h ⟨x, d⟩).2))
      have := (h ⟨x, d⟩).1
      rw [e, map_zero] at this
      exact not_lt_zero' this
    · exact fun i => .inl (((en ⟨x, d⟩ v E).2 y).2 i)
  have st : ∀ d m, (C.S x).w d (selectedColumn u m 0) < (C.S x).w d (selectedColumn u m 1) → derivativeFourthPowerValue D ((C.S x).w d) (selectedColumn u m) ≤ τ ^ 4 * Θ ^ 2 :=
    fun d m y => by
      obtain ⟨-, -, hLamEq12, hBoundRest2⟩ := strict_reindex_local_properties s (hModularRelation ⟨x, d⟩) y
      rw [← c1 ⟨x, d⟩]
      exact local_bound_of_corrected_fourth_bound (n m) ((two_small_all_dirs _).2 d) ((hTopGram ⟨x, d⟩).selectedColumn m) y hNonneg hLamEq12 hCoordFive.le hBoundRest2 (hKappaLeL m ⟨x, d⟩)
        (by rw [c1 ⟨x, d⟩, ← f1 ⟨x, d⟩ m y]; exact h ⟨x, d⟩)
  have hOneCaseBound : ∀ w δ, One D w δ u L Θ → (¬ ∃ m, w (selectedColumn u m 0) < w (selectedColumn u m 1)) → w (weightedFourthPower D u) ≤ τ ^ 12 * Θ ^ 2 * L ^ 12 →
      orderedPairBound D w u ≤ τ ^ 4 * Θ ^ 2 := fun w δ o y b => by
    obtain ⟨a, e0, e2⟩ := pairwise_eq_of_no_strict_reindex y
    have l := o.1
    rw [a] at l
    have e := scaled_local_value_eq_weighted_fourth (w := w) s.ne fun e => hNonneg (by rw [← l, e, map_zero])
    rw [if_neg e0.not_lt, l] at e
    rw [orderedPairBound, if_pos e2, a]
    exact (cancel_mul_bound (pow_ne_zero 12 hNonneg) (e.trans_le b)).trans
      (mul_le_mul' (pow_le_pow_of_le_one zero_le' hTauLtOne.le (by norm_num)) le_rfl)
  refine ⟨⟨?_, fun d => ?_⟩, fun d => (C.kinds x d).imp_right fun hKind2 b hb hbCond => ?_⟩
  · obtain ⟨d⟩ := dir x
    rw [c0 x]
    by_cases y : ∃ m, (C.S x).projectedUnitValuation (selectedColumn u m 0) < (C.S x).projectedUnitValuation (selectedColumn u m 1)
    · obtain ⟨m, y⟩ := y
      have a := st d m (DirectionalValuationSystem.direction_lt_of_base_lt9 _ d y)
      rw [derivativeFourthPowerValue, if_pos (DirectionalValuationSystem.direction_lt_of_base_lt9 _ d y)] at a
      rw [(strict_reindex_local_properties s (hDefectData x) y).2.1, derivativeFourthPowerValue, if_pos y]
      exact base_le_of_direction_le _ d (hTwoMonoOrdZero _ _) a
    · obtain ⟨a, z, r, e1, e2, hValFactor⟩ := mid x d y
      exact hOneCaseBound _ _ (hDefectData x) y (e2 ▸ (valuation_weighted_add_pow_le _ _ _ _ 4).trans (max_le (e1 ▸ base_le_of_direction_le _ d (hMonoOrdZero _ _ _) (h ⟨x, d⟩)) hValFactor))
  · rw [c0 x]
    by_cases y : ∃ m, (C.S x).w d (selectedColumn u m 0) < (C.S x).w d (selectedColumn u m 1)
    · obtain ⟨m, y⟩ := y
      rw [(strict_reindex_local_properties s (hModularRelation ⟨x, d⟩) y).2.1]
      exact st d m y
    · exact hOneCaseBound _ _ (hModularRelation ⟨x, d⟩) y (f2 ⟨x, d⟩ y ▸ h ⟨x, d⟩)
  obtain ⟨m, y, rfl⟩ := (hTopGram ⟨x, d⟩).exists_ordered_coordinate_block hb fun e => by
    by_cases hDimMem : b 1 = 0
    · simp [hDimMem, valuation_order_zero3] at hbCond
    · rw [valuation_div_eq_one_of_eq hDimMem e, valuation_order_one5] at hbCond; omega
  rcases hKind2 with hKind2 | ⟨v, E⟩
  · rw [valuation_order_div3 (n m 0) (n m 1), boundary_order_zero hKind2 (a := selectedColumn u m 0) (hUMemB _), boundary_order_zero hKind2 (a := selectedColumn u m 1) (hUMemB _)] at hbCond
    omega
  have a := (((en ⟨x, d⟩ v E).1 m (signedKappa k m)).2.2 y).2.2 hbCond (hJetMemSubspace ⟨x, d⟩ m 1)
  have b : (C.S x).w d (differentialForm D (selectedColumn u m) 1 - quadraticCorrection D (selectedColumn u m) (κ m)) = (C.S x).w d (hNonneg7 D (selectedColumn u m)) := by
    by_cases e : differentialForm D (selectedColumn u m) 1 - quadraticCorrection D (selectedColumn u m) (κ m) - hNonneg7 D (selectedColumn u m) = 0
    · rw [sub_eq_zero.1 e]
    refine Valuation.map_eq_of_sub_lt _ (not_le.1 fun c => a.not_ge ?_)
    have : v (_ / _) ≤ 1 := (E.2.2.2.2 _ (hJetMemSubspace ⟨x, d⟩ m 5)).2 (valuation_div_le_one_of_le c)
    rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 e))] at this
  obtain ⟨-, e2, hValFactor⟩ := ((hTopGram ⟨x, d⟩).selectedColumn m).pair_maxima_of_strict_lt y
  have hLamEq12 := (strict_reindex_local_properties s (hModularRelation ⟨x, d⟩) y).2.2.1
  have hLamNe12 : lam D (selectedColumn u m) ≠ 0 := fun e => hNonneg (by rw [← hLamEq12, e, map_zero])
  have c := h ⟨x, d⟩
  have n1 := n m 1
  have hSampleTwo := n m 2
  have hSampleThree := n m 3
  rw [f1 ⟨x, d⟩ m y, weightedCorrectedFourthPower, map_mul, map_pow, b, ← map_pow, ← map_mul, show wt (selectedColumn u m) * hNonneg7 D (selectedColumn u m) ^ 4 =
    selectedColumn u m 0 * selectedColumn u m 1 * (normalizedLogDerivRatio D (selectedColumn u m) ^ 2 / 8) ^ 4 / selectedColumn u m 3 ^ 2 * lam D (selectedColumn u m) ^ 12 /
      (7 ^ 4 * (selectedColumn u m 2 / selectedColumn u m 3) ^ 3) by rw [wt, hNonneg7, normalizedLogDerivRatio, firstPairLogDeriv]; field_simp; ring, map_div₀ _ (_ * _ ^ 12),
    map_mul, map_mul, map_pow, map_pow, map_pow, hLamEq12, (valuation_seven_and_six_div_seven ((two_small_all_dirs _).2 d)).1, valuation_div_eq_one_of_eq hSampleThree (e2.trans hValFactor.symm),
    one_pow, one_pow, mul_one, div_one] at c
  rw [show (8 : F) = 2 ^ 3 by norm_num] at c ⊢
  rw [map_pow (C.S x).projectedUnitValuation, c0 x, ← pow_mul]
  exact cancel_mul_bound (pow_ne_zero 12 hNonneg) c

end ArithmeticCore.QuadrilateralBound.WeightedWronskian
