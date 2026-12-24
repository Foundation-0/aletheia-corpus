/- Reading edition
Combines integrality, values at places, partial fraction identities, and Lagrange-type
evaluations to express trace polynomials of η times the branch product in terms of reduced
residues.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val.WeightedRootTrace

open Module ValuedFunctionFields IntermediateField Polynomial
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aeval_prod_linear_factors (X : Frame k K) {s : ℕ} (b : Fin s → k) :
    aeval X.x (∏ j, (Polynomial.X - C (b j))) = exists_conjugating X b := by
  simp [exists_conjugating, map_prod]

variable [IsCurveFunctionField k K]

theorem upperTail_of_mem_R2_2 (hC : FunctionFieldInputs) (X : Frame k K) {η : K} (hη : η ∈ X.R 2 0) (y : Place5 k K) :
    y.OrderAtLeast3 (-(2 * X.K y)) η := by
  have h := (hC.spaceMono k K _ η).mp hη y
  simpa [Frame.R] using h

theorem prod_integral_val_prod (hC : FunctionFieldInputs) (y : Place5 k K) {ι : Type} (t : Finset ι) (f : ι → K)
    (h : ∀ i ∈ t, y.OrderAtLeast3 0 (f i)) : y.OrderAtLeast3 0 (∏ i ∈ t, f i) ∧ y.val (∏ i ∈ t, f i) = ∏ i ∈ t, y.val (f i) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨by simpa using y.ordGe_zero_algebraMap hC.valZero (1 : k), by simpa using y.val_one2 hC⟩
  | insert j t hj ih =>
    have hj' := h j (Finset.mem_insert_self j t)
    obtain ⟨ih1, ih2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    refine ⟨by simpa using y.bounded_mul67 hC.existence3 hj' ih1, ?_⟩
    rw [y.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul hj' ih1, ih2]

theorem integral_sub_algebraMap (hC : FunctionFieldInputs) (X : Frame k K) (y : Place5 k K) (hy : y.OrderAtLeast3 0 X.x) (a : k) :
    y.OrderAtLeast3 0 (X.x - algebraMap k K a) :=
  y.bounded_sub8 hC.existence3 hC.dualSpan hy (y.ordGe_zero_algebraMap hC.valZero a)

theorem integral_mul_branch_sq (hC : FunctionFieldInputs) (hO : FrameOrderProperties) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (hB : GoodReductionData X b) {η : K} (hη : η ∈ X.R 2 0) (y : Place5 k K) (hy : y.OrderAtLeast3 0 X.x) :
    y.OrderAtLeast3 0 (η * exists_conjugating X b ^ 2) := by
  obtain ⟨-, -, -, -, hy'⟩ := hO k K X s b hB
  have h1 : y.OrderAtLeast3 1 (X.x - algebraMap k K (y.val X.x)) := y.sub_val_upperTail_one hC hy
  obtain ⟨-, -, hK, hTail28, -⟩ := (hy' y).2 (y.val X.x) h1
  have hAtY := upperTail_of_mem_R2_2 hC X hη y
  by_cases hc : y.val X.x ∈ Set.range b
  · obtain ⟨i, hi⟩ := hc
    have hsplit : exists_conjugating X b = (X.x - algebraMap k K (b i)) *
        ∏ j ∈ Finset.univ.erase i, (X.x - algebraMap k K (b j)) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have he : y.OrderAtLeast3 (y.order3 (X.x - algebraMap k K (b i))) (X.x - algebraMap k K (b i)) := Or.inr le_rfl
    have hProdEq := (prod_integral_val_prod hC y (Finset.univ.erase i) (fun j => X.x - algebraMap k K (b j))
      fun j _ => integral_sub_algebraMap hC X y hy (b j)).1
    have hGe2 := y.bounded_mul67 hC.existence3 he hProdEq
    rw [← hsplit] at hGe2
    have hDerivPair2 := y.bounded_mul67 hC.existence3 hGe2 hGe2
    rw [← pow_two] at hDerivPair2
    have hValEq := y.bounded_mul67 hC.existence3 hAtY hDerivPair2
    rw [hK, ← hi] at hValEq
    exact y.bounded_mono232 (by omega) hValEq
  · have hK0 := hTail28 hc
    rw [hK0] at hAtY
    have hGe2 : y.OrderAtLeast3 0 (exists_conjugating X b) := (prod_integral_val_prod hC y Finset.univ (fun j => X.x - algebraMap k K (b j))
      fun j _ => integral_sub_algebraMap hC X y hy (b j)).1
    have hDerivPair2 := y.bounded_mul67 hC.existence3 hGe2 hGe2
    rw [← pow_two] at hDerivPair2
    simpa using y.bounded_mul67 hC.existence3 hAtY hDerivPair2

theorem val_mul_branch_sq_at (hC : FunctionFieldInputs) (hO : FrameOrderProperties) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (hB : GoodReductionData X b) {η : K} (hη : η ∈ X.R 2 0) {c : k} (hc : c ∉ Set.range b) (y : Place5 k K)
    (hy : y.OrderAtLeast3 1 (X.x - algebraMap k K c)) :
    y.val (η * exists_conjugating X b ^ 2) = y.val η * (∏ j, (c - b j)) ^ 2 := by
  obtain ⟨-, -, -, -, hy'⟩ := hO k K X s b hB
  obtain ⟨hx, hxv, -, hTail28, -⟩ := (hy' y).2 c hy
  have hAtY := upperTail_of_mem_R2_2 hC X hη y
  rw [hTail28 hc] at hAtY
  have hUpperEta : y.OrderAtLeast3 0 η := by simpa using hAtY
  obtain ⟨hd, hValProd⟩ : y.OrderAtLeast3 0 (exists_conjugating X b) ∧ y.val (exists_conjugating X b) = ∏ j, y.val (X.x - algebraMap k K (b j)) :=
    prod_integral_val_prod hC y Finset.univ (fun j => X.x - algebraMap k K (b j))
    fun j _ => integral_sub_algebraMap hC X y hx (b j)
  have hValProdC : y.val (exists_conjugating X b) = ∏ j, (c - b j) := by
    rw [hValProd]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [y.val_sub18 hC hx (y.ordGe_zero_algebraMap hC.valZero (b j)), hxv,
      y.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]
  rw [y.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul hUpperEta (y.regular_pow3 hC hd 2),
    y.val_pow2 hC hd, hValProdC]

theorem partial_fraction_mul_sq {s : ℕ} (b r : Fin s → k) {c : k} (hc : c ∉ Set.range b) :
    (∑ i, r i / (c - b i)) * (∏ j, (c - b j)) ^ 2 =
      (∑ i, r i * ∏ j ∈ Finset.univ.erase i, (c - b j)) * ∏ j, (c - b j) := by
  rw [pow_two, ← mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : c - b i ≠ 0 := sub_ne_zero.mpr fun h => hc ⟨i, h.symm⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  field_simp

theorem lagrangeSum_eval_node {s : ℕ} (b r : Fin s → k) (i : Fin s) :
    (partialFractionNumerator b r).eval (b i) = r i * ∏ j ∈ Finset.univ.erase i, (b i - b j) := by
  simp only [partialFractionNumerator, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [Finset.sum_eq_single i]
  · intro l _ hl
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hl h.symm, Finset.mem_univ i⟩) (sub_self _),
      mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem trace_polynomial_and_pairing_identities (hC : FunctionFieldInputs) (hO : FrameOrderProperties) (hTraceDegree : TracePolynomialDegreeBound) (hTraceEval : TracePolynomialEvalSum) (hRS : ResidueSumRelations)
    (X : Frame k K) {s : ℕ} (b : Fin s → k) (hB : GoodReductionData X b) {η : K} (hη : η ∈ X.R 2 0) :
    TracePolyRepresents X (η * exists_conjugating X b) ∧
      translateWitt X (η * exists_conjugating X b) = partialFractionNumerator b (fun i => fiberResidueSum X (b i) η) ∧
      translateWitt X (η * exists_conjugating X b ^ 2) = partialFractionNumerator b (fun i => fiberResidueSum X (b i) η) * ∏ j, (Polynomial.X - C (b j)) ∧
      ∀ u, pair2 X b u η = ∑ i, u i * fiberResidueSum X (b i) η := by
  have : IsAlgClosed k := IsCurveFunctionField.isAlgClosed2 (F := K)
  obtain ⟨hT, -, -, -, -⟩ := hO k K X s b hB
  set r : Fin s → k := fun i => fiberResidueSum X (b i) η with hr
  set P : k[X] := ∏ j, (Polynomial.X - C (b j)) with hP
  have hreg : ∀ y : Place5 k K, y.OrderAtLeast3 0 X.x → y.OrderAtLeast3 0 (η * exists_conjugating X b ^ 2) :=
    integral_mul_branch_sq hC hO X b hB hη
  have key : translateWitt X (η * exists_conjugating X b ^ 2) = partialFractionNumerator b r * P := by
    apply eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.finite_range b).infinite_compl
    intro c hc
    have hc' : c ∉ Set.range b := hc
    show (translateWitt X (η * exists_conjugating X b ^ 2)).eval c = (partialFractionNumerator b r * P).eval c
    rw [hTraceEval k K X s b hB _ hreg c hc']
    have hSumEq : (∑ᶠ (y : Place5 k K) (_ : y.OrderAtLeast3 1 (X.x - algebraMap k K c)), y.val (η * exists_conjugating X b ^ 2)) =
        ∑ᶠ (y : Place5 k K) (_ : y.OrderAtLeast3 1 (X.x - algebraMap k K c)), y.val η * (∏ j, (c - b j)) ^ 2 :=
      finsum_congr fun y => finsum_congr fun hy => val_mul_branch_sq_at hC hO X b hB hη hc' y hy
    rw [hSumEq]
    have hm : (∑ᶠ (y : Place5 k K) (_ : y.OrderAtLeast3 1 (X.x - algebraMap k K c)), y.val η) * (∏ j, (c - b j)) ^ 2 =
        ∑ᶠ (y : Place5 k K) (_ : y.OrderAtLeast3 1 (X.x - algebraMap k K c)), y.val η * (∏ j, (c - b j)) ^ 2 := by
      rw [finsum_mul]
      refine finsum_congr fun y => ?_
      rw [finsum_eq_if, finsum_eq_if]
      split_ifs <;> simp
    rw [← hm, ((hRS k K X s b hB η hη).2 c hc'), partial_fraction_mul_sq b r hc']
    simp [hP, partialFractionNumerator, eval_finsetSum, eval_prod]
  have hinj : Function.Injective (aeval (R := k) (AdjoinSimple.gen k X.x)) := by
    rw [← transcendental_iff_injective,
      ← transcendental_algebraMap_iff (algebraMap k⟮X.x⟯ K).injective, AdjoinSimple.algebraMap_gen]
    exact hT
  have hd : algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P) = exists_conjugating X b := by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, hP, aeval_prod_linear_factors]
  have hAevalNe : aeval (AdjoinSimple.gen k X.x) P ≠ 0 := by
    intro h
    have hP0 : P ≠ 0 := (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (b j)).ne_zero
    exact hP0 (hinj (h.trans (map_zero _).symm))
  have hRegular : TracePolyRepresents X (η * exists_conjugating X b ^ 2) := (hTraceDegree k K X _ hreg).1
  have hTraceSq : Algebra.trace k⟮X.x⟯ K (η * exists_conjugating X b ^ 2) =
      aeval (AdjoinSimple.gen k X.x) P * Algebra.trace k⟮X.x⟯ K (η * exists_conjugating X b) := by
    rw [← hd, show η * (algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P)) ^ 2 =
      algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P) *
        (η * algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P)) by ring,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
  have hTraceEq : Algebra.trace k⟮X.x⟯ K (η * exists_conjugating X b) = aeval (AdjoinSimple.gen k X.x) (partialFractionNumerator b r) := by
    have h := hRegular
    rw [TracePolyRepresents, key, map_mul, hTraceSq] at h
    apply mul_left_cancel₀ hAevalNe
    rw [← h, mul_comm]
  have hEpsilonSpec : TracePolyRepresents X (η * exists_conjugating X b) := Classical.epsilon_spec (p := fun p =>
    aeval (AdjoinSimple.gen k X.x) p = Algebra.trace k⟮X.x⟯ K (η * exists_conjugating X b)) ⟨partialFractionNumerator b r, hTraceEq.symm⟩
  have hTranslateEq : translateWitt X (η * exists_conjugating X b) = partialFractionNumerator b r := hinj (by rw [hEpsilonSpec, hTraceEq])
  refine ⟨hEpsilonSpec, hTranslateEq, key, fun u => ?_⟩
  simp only [pair2, hTranslateEq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hQ : ∏ j ∈ Finset.univ.erase i, (b i - b j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun h => Finset.ne_of_mem_erase hj (hB.inj h).symm
  rw [lagrangeSum_eval_node, mul_div_assoc, mul_div_assoc, div_self hQ, mul_one]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val.WeightedRootTrace

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

theorem trace_polynomial_identities_reduction : TracePolynomialIdentitiesReduction := by
  intro hC hO hTraceDegree hTraceEval hRS k K _ _ _ _ X s b hB η hη
  exact WeightedRootTrace.trace_polynomial_and_pairing_identities hC hO hTraceDegree hTraceEval hRS X b hB hη

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
