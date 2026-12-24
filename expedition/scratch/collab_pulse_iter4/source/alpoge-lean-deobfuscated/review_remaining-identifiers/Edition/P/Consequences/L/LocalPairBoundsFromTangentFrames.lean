/- Reading edition
Constructs tangent vectors and place-dependent coordinate frames for an enlarged
polynomial system, then combines determinant calculations and the product formula to
establish the local pair bound alternative.
-/

module
public import P.Consequences.A.ArithmeticToTorusMomentEstimates
public import P.Consequences.V.ValuationOrdersAndWeightedSizes

@[expose] public section

noncomputable section
namespace ArithmeticResults.TorusEigenfunctions
open Finset NumberField IsDedekindDomain Height Module MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

variable {K : Type} [Field K] {k : ℕ}

private def extendedPoint (s a : K) (t : Fin k → K) : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) → K
  | .inl o => o.elim s t
  | .inr none => a
  | .inr (some (.inl j)) => t j - 1
  | .inr (some (.inr j)) => a * t j - 1

private def baseCoordinateEmbedding (k : ℕ) : Fin 2 → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) := ![.inl none, .inr none]

private def extendedEquations (f : MvPolynomial (Fin 2) ℤ) :
    Option (Fin k ⊕ Fin k) → MvPolynomial (Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) ℤ
  | none => rename (baseCoordinateEmbedding k) f
  | some (.inl j) => X (.inr (some (.inl j))) - X (.inl (some j)) + 1
  | some (.inr j) => X (.inr (some (.inr j))) - X (.inr none) * X (.inl (some j)) + 1

private def implicitDerivative (f : MvPolynomial (Fin 2) ℤ) (s a : K) : K :=
  -aeval ![s, a] (pderiv 0 f) / aeval ![s, a] (pderiv 1 f)

private def extendedTangentVectors (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K) :
    Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) → K
  | i, .inl o => if i = o then 1 else 0
  | i, .inr none => if i = none then implicitDerivative f s a else 0
  | i, .inr (some (.inl j)) => if i = some j then 1 else 0
  | i, .inr (some (.inr j)) => t j * (if i = none then implicitDerivative f s a else 0) + a * if i = some j then 1 else 0

private def IsCoordinateSelection (I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) : Prop :=
  I none = .inl none ∧ ∀ j, I (some j) = .inl (some j) ∨ I (some j) = .inr (some (.inl j)) ∨
    I (some j) = .inr (some (.inr j))

open Classical in
private def localCoordinateSelection [NumberField K] (Q : Finset (HeightOneSpectrum (𝓞 K))) (a : K) (t : Fin k → K)
    (p : HeightOneSpectrum (𝓞 K)) : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)
  | none => .inl none
  | some j =>
    if p ∈ Q ∧ 0 < valuationOrder2 (p.valuation K) (t j - 1) ∧ valuationOrder2 (p.valuation K) (a * t j - 1) ≤ valuationOrder2 (p.valuation K) (t j - 1)
    then .inr (some (.inl j))
    else if p ∈ Q ∧ 0 < valuationOrder2 (p.valuation K) (a * t j - 1) then .inr (some (.inr j)) else .inl (some j)

private theorem base_coordinate_embedding_injective : Function.Injective (baseCoordinateEmbedding k) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [baseCoordinateEmbedding]

private theorem extended_point_comp_embedding (s a : K) (t : Fin k → K) : extendedPoint s a t ∘ baseCoordinateEmbedding k = ![s, a] := by
  funext i
  fin_cases i <;> rfl

private theorem aeval_pderiv_rename_base (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K)
    (l : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) :
    aeval (extendedPoint s a t) (pderiv l (rename (baseCoordinateEmbedding k) f)) =
      if l = .inl none then aeval ![s, a] (pderiv 0 f) else
        if l = .inr none then aeval ![s, a] (pderiv 1 f) else 0 := by
  by_cases h0 : l = .inl none
  · subst h0
    simp only [↓reduceIte]
    rw [show (Sum.inl none : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) = baseCoordinateEmbedding k 0 from rfl,
      pderiv_rename base_coordinate_embedding_injective, aeval_rename, extended_point_comp_embedding]
  by_cases h1 : l = .inr none
  · subst h1
    simp only [reduceCtorEq, ↓reduceIte]
    rw [show (Sum.inr none : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) = baseCoordinateEmbedding k 1 from rfl,
      pderiv_rename base_coordinate_embedding_injective, aeval_rename, extended_point_comp_embedding]
  simp only [h0, h1, ↓reduceIte]
  rw [pderiv_eq_zero_of_notMem_vars, map_zero]
  intro hl
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ f hl)
  fin_cases i
  · exact h0 rfl
  · exact h1 rfl

private theorem extended_vectors_tangent {f : MvPolynomial (Fin 2) ℤ} {s a : K} {t : Fin k → K} (hf : aeval ![s, a] f = 0)
    (hf' : aeval ![s, a] (pderiv 1 f) ≠ 0) :
    IsTangentData (extendedEquations f) (extendedPoint s a t) (extendedTangentVectors f s a t) := by
  refine ⟨?_, ?_, fun _ _ => rfl, ?_⟩
  · rintro (_ | _ | _)
    · simp only [extendedEquations]
      rw [aeval_rename, extended_point_comp_embedding, hf]
    all_goals simp [extendedEquations, extendedPoint]
  · let e := Equiv.optionEquivSumPUnit.{0} (Fin k ⊕ Fin k)
    let M := Matrix.of fun i j : Option (Fin k ⊕ Fin k) =>
      aeval (extendedPoint s a t) (pderiv (.inr j) (extendedEquations f i))
    have hM : Matrix.reindex e e M = Matrix.fromBlocks 1 (Matrix.of fun i (_ : PUnit) => M (some i) none) 0
        (Matrix.of fun _ _ => aeval ![s, a] (pderiv 1 f)) := by
      ext (i | i) (j | j)
      · rcases i with i | i <;> rcases j with j | j <;>
          simp [e, M, extendedEquations, Matrix.one_apply, Pi.single_apply]
      · simp [e, M]
      · simp [e, M, extendedEquations, aeval_pderiv_rename_base]
      · simp [e, M, extendedEquations, aeval_pderiv_rename_base]
    change M.det ≠ 0
    rw [← Matrix.det_reindex_self e, hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_unique]
    exact hf'
  · rintro i (_ | j | j)
    · simp only [extendedEquations, aeval_pderiv_rename_base]
      simp [Fintype.sum_sum_type, extendedTangentVectors]
      split_ifs
      · rw [implicitDerivative, div_mul_cancel₀ _ hf', add_neg_cancel]
      · simp
    · simp [extendedEquations, extendedTangentVectors, Fintype.sum_sum_type, Pi.single_apply]
    · simp [extendedEquations, extendedTangentVectors, Fintype.sum_sum_type, Pi.single_apply]
      rcases i with _ | i
      · simp [extendedPoint, mul_comm]
      · by_cases h : j = i
        · subst h
          simp [extendedPoint]
        · simp [h, Ne.symm h]

private theorem extended_equations_bounded (sizes : PolynomialBoundProperties) {g : ℕ} {f : MvPolynomial (Fin 2) ℤ} (hf : Bounded2 g f)
    (hg : 3 * k + 2 ≤ g) (i : Option (Fin k ⊕ Fin k)) : Bounded2 g (extendedEquations (k := k) f i) := by
  let V := Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)
  have mono : ∀ {m n : ℕ} {P : MvPolynomial V ℤ}, m ≤ n → Bounded2 m P → Bounded2 n P :=
    fun h => (sizes V V _ _ _ 0).1 h
  have hX : ∀ l : V, Bounded2 1 (X l : MvPolynomial V ℤ) := (sizes V V 0 0 0 0).2.2.1
  have hBoundedOne : ∀ m, Bounded2 m (1 : MvPolynomial V ℤ) := fun m => by
    simpa using (sizes V V m 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hneg : ∀ {m} {P : MvPolynomial V ℤ}, Bounded2 m P → Bounded2 m (-P) := fun h => (sizes V V _ 0 _ 0).2.2.2.2.1 h
  have hBoundedAdd : ∀ {m} {P Q : MvPolynomial V ℤ}, Bounded2 m P → Bounded2 m Q → Bounded2 (m + 1) (P + Q) :=
    fun h h' => (sizes V V _ 0 _ _).2.2.2.2.2.1 h h'
  have hmul : ∀ {m n} {P Q : MvPolynomial V ℤ}, Bounded2 m P → Bounded2 n Q → Bounded2 (m + n) (P * Q) :=
    fun h h' => (sizes V V _ _ _ _).2.2.2.2.2.2.1 h h'
  rcases i with _ | j | j
  · exact (sizes (Fin 2) V g g f f).2.2.2.2.2.2.2.2.2.1 hf _
  · have hk : 0 < k := j.pos
    simp only [extendedEquations, sub_eq_add_neg]
    exact mono (by omega) (hBoundedAdd (hBoundedAdd (hX _) (hneg (hX _))) (hBoundedOne 2))
  · have hk : 0 < k := j.pos
    simp only [extendedEquations, sub_eq_add_neg]
    exact mono (by omega) (hBoundedAdd (hBoundedAdd (mono (by norm_num) (hX _)) (hneg (hmul (hX _) (hX _)))) (hBoundedOne 3))

private theorem det_option_eq_diagonal_prod {R : Type} [CommRing R] (M : Matrix (Option (Fin k)) (Option (Fin k)) R)
    (h0 : ∀ i, M (some i) none = 0) (h1 : ∀ i j, i ≠ j → M (some i) (some j) = 0) :
    M.det = M none none * ∏ j, M (some j) (some j) := by
  rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv k) M, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, finSuccEquiv_zero, finSuccEquiv_succ, h0,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
  rw [← Matrix.det_diagonal]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.diagonal_apply_ne _ hij, h1 i j hij]

private theorem log_det_eq_prod_of_coordinate_selection (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K)
    {I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)} (hI : IsCoordinateSelection I) :
    tangentLogMinor (extendedPoint s a t) (extendedTangentVectors f s a t) I =
      s⁻¹ * ∏ j, extendedTangentVectors f s a t (some j) (I (some j)) / extendedPoint s a t (I (some j)) := by
  obtain ⟨hI0, hI⟩ := hI
  rw [tangentLogMinor, det_option_eq_diagonal_prod]
  · simp [hI0, extendedTangentVectors, extendedPoint]
  · intro i
    simp [hI0, extendedTangentVectors]
  · intro i j hij
    have hij' : (some i : Option (Fin k)) ≠ some j := by simpa using hij
    rcases hI j with h | h | h <;> simp [h, extendedTangentVectors, hij']

private theorem frame_diagonal_ratio_ne_zero (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K} (ha : a ≠ 0)
    (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) {I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)}
    (hI : IsCoordinateSelection I) (j : Fin k) : extendedTangentVectors f s a t (some j) (I (some j)) / extendedPoint s a t (I (some j)) ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := ht j
  rcases hI.2 j with h | h | h <;> simp [h, extendedTangentVectors, extendedPoint, ha, h0, sub_ne_zero.2 h1, sub_ne_zero.2 h2]

private theorem log_abs_eq_neg_order_mul_log_norm [NumberField K] (w : FinitePlace K) {y : K} (hy : y ≠ 0) :
    Real.log (w y) = -(valuationOrder2 (w.maximalIdeal.valuation K) y : ℝ) * logNorm2 w.maximalIdeal := by
  have hWitness : w.maximalIdeal.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hWitness,
    NNReal.coe_zpow, Real.log_zpow, NNReal.coe_natCast, valuationOrder2, Int.cast_neg, neg_neg, logNorm2, WithZero.toAdd_unzero_eq_log hWitness]

private theorem log_product_formula [NumberField K] {x : K} (hx : x ≠ 0) :
    ∑ v : InfinitePlace K, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace K, Real.log (w x) = 0 := by
  have h := prod_abs_eq_one hx
  have hLogEq := congrArg Real.log h
  rw [Real.log_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h), Real.log_one,
    Real.log_prod fun v _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx).ne',
    Real.log_finprod fun w => FinitePlace.pos_iff.2 hx] at hLogEq
  simpa [Real.log_pow] using hLogEq

private theorem finite_abs_eq_one_of_valuation_eq_one [NumberField K] (w : FinitePlace K) {y : K} (hy : y ≠ 0)
    (h : w.maximalIdeal.valuation K y = 1) : w y = 1 := by
  have hLogBound28 := log_abs_eq_neg_order_mul_log_norm w hy
  rw [(valuation_order_eq_zero_iff _ hy).2 h] at hLogBound28
  simp only [Int.cast_zero, neg_zero, zero_mul] at hLogBound28
  exact Real.eq_one_of_pos_of_log_eq_zero (FinitePlace.pos_iff.2 hy) hLogBound28

private theorem log_frame_factor_eq_pair_score [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (ha : a ≠ 0) (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) (Q : Finset (HeightOneSpectrum (𝓞 K)))
    (w : FinitePlace K) (hw : w.maximalIdeal ∈ Q) (j : Fin k) :
    Real.log (w (t j * (extendedTangentVectors f s a t (some j) (localCoordinateSelection Q a t w.maximalIdeal (some j)) /
        extendedPoint s a t (localCoordinateSelection Q a t w.maximalIdeal (some j))))) =
      (localPairScore (w.maximalIdeal.valuation K) (t j) (a * t j) : ℝ) * logNorm2 w.maximalIdeal := by
  obtain ⟨hTNe, hTNeOne, hATNeOne⟩ := ht j
  have hTSubNe : t j - 1 ≠ 0 := sub_ne_zero.2 hTNeOne
  have hSubOneNe : a * t j - 1 ≠ 0 := sub_ne_zero.2 hATNeOne
  have hATNe : a * t j ≠ 0 := mul_ne_zero ha hTNe
  simp only [localCoordinateSelection]
  split_ifs with h1 h2 <;> set v := w.maximalIdeal.valuation K with hWitness <;>
    have hValOne : valuationOrder2 v 1 = 0 := (valuation_order_eq_zero_iff v one_ne_zero).2 (map_one v)
  · have hz : t j * (extendedTangentVectors f s a t (some j) (.inr (some (.inl j))) /
        extendedPoint s a t (.inr (some (.inl j)))) = t j * (t j - 1)⁻¹ := by
      simp [extendedTangentVectors, extendedPoint]
    have hValZero6 : valuationOrder2 v (t j) = 0 := by
      have := (valuation_order_add_of_lt v one_ne_zero hTSubNe (hValOne ▸ h1.2.1)).2
      rwa [add_sub_cancel, hValOne] at this
    rw [hz, log_abs_eq_neg_order_mul_log_norm w (mul_ne_zero hTNe (inv_ne_zero hTSubNe)),
      order_mul7 v hTNe (inv_ne_zero hTSubNe), valuation_order_inv, hValZero6]
    have hc : localPairScore v (t j) (a * t j) = valuationOrder2 v (t j - 1) := by
      simp only [localPairScore, max_def]; split_ifs <;> omega
    rw [hc]; push_cast; ring
  · have hz : t j * (extendedTangentVectors f s a t (some j) (.inr (some (.inr j))) /
        extendedPoint s a t (.inr (some (.inr j)))) = (a * t j) * (a * t j - 1)⁻¹ := by
      simp [extendedTangentVectors, extendedPoint]; ring
    have hValZero6 : valuationOrder2 v (a * t j) = 0 := by
      have := (valuation_order_add_of_lt v one_ne_zero hSubOneNe (hValOne ▸ h2.2)).2
      rwa [add_sub_cancel, hValOne] at this
    rw [hz, log_abs_eq_neg_order_mul_log_norm w (mul_ne_zero hATNe (inv_ne_zero hSubOneNe)),
      order_mul7 v hATNe (inv_ne_zero hSubOneNe), valuation_order_inv, hValZero6]
    have hc : localPairScore v (t j) (a * t j) = valuationOrder2 v (a * t j - 1) := by
      have := h2.2
      simp only [hw, true_and, not_and, not_le] at h1
      simp only [localPairScore, max_def]; split_ifs <;> omega
    rw [hc]; push_cast; ring
  · have hz : t j * (extendedTangentVectors f s a t (some j) (.inl (some j)) / extendedPoint s a t (.inl (some j))) = 1 := by
      simp [extendedTangentVectors, extendedPoint, hTNe]
    have hc : localPairScore v (t j) (a * t j) = 0 := by
      simp only [hw, true_and, not_and, not_le, not_lt] at h1 h2
      simp only [localPairScore, max_def]; split_ifs <;> omega
    rw [hz, hc, map_one, Real.log_one]; simp

open Classical in
private theorem local_pair_sum_le_frame_logs [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (hs : s ≠ 0) (ha : a ≠ 0) (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) (Q : Finset (HeightOneSpectrum (𝓞 K)))
    (w : FinitePlace K) (hw : w.maximalIdeal ∈ Q) :
    (((∑ j, localPairScore (w.maximalIdeal.valuation K) (t j) (a * t j)) -
      if w.maximalIdeal.valuation K s ≠ 1 ∨ ∃ j, w.maximalIdeal.valuation K (t j) ≠ 1 ∨
        localPairScore (w.maximalIdeal.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) : ℝ) * logNorm2 w.maximalIdeal ≤
      ∑ j, Real.log (w (t j * (extendedTangentVectors f s a t (some j) (localCoordinateSelection Q a t w.maximalIdeal (some j)) /
        extendedPoint s a t (localCoordinateSelection Q a t w.maximalIdeal (some j))))) -
      if ∃ i, w (extendedPoint s a t (localCoordinateSelection Q a t w.maximalIdeal i)) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  rw [Finset.sum_congr rfl fun j _ => log_frame_factor_eq_pair_score f ha ht Q w hw j, ← Finset.sum_mul]
  have hL : 0 ≤ logNorm2 w.maximalIdeal := Real.log_natCast_nonneg _
  have hind : (if ∃ i, w (extendedPoint s a t (localCoordinateSelection Q a t w.maximalIdeal i)) ≠ 1 then
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ((if w.maximalIdeal.valuation K s ≠ 1 ∨ ∃ j, w.maximalIdeal.valuation K (t j) ≠ 1 ∨
        localPairScore (w.maximalIdeal.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) : ℝ) *
        logNorm2 w.maximalIdeal := by
    split_ifs with hex hδ
    · simp [logNorm2]
    · exfalso
      refine hδ ?_
      obtain ⟨i, hi⟩ := hex
      rcases i with _ | j
      · exact Or.inl fun h => hi (finite_abs_eq_one_of_valuation_eq_one w hs h)
      · refine Or.inr ⟨j, ?_⟩
        simp only [localCoordinateSelection] at hi
        split_ifs at hi with h1 h2
        · exact Or.inr (ne_of_gt (lt_of_lt_of_le h1.2.1 (le_max_of_le_right (le_max_left _ _))))
        · exact Or.inr (ne_of_gt (lt_of_lt_of_le h2.2 (le_max_of_le_right (le_max_right _ _))))
        · exact Or.inl fun h => hi (finite_abs_eq_one_of_valuation_eq_one w (ht j).1 h)
    · simp only [Int.cast_one, one_mul]; exact hL
    · simp
  push_cast at hind ⊢
  rw [sub_mul]
  linarith

open Classical in
private theorem frame_contribution_eq_zero_outside [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (hs : s ≠ 0) (ht : ∀ j, t j ≠ 0) (Q : Finset (HeightOneSpectrum (𝓞 K))) (w : FinitePlace K)
    (hw : w.maximalIdeal ∉ Q) (hs1 : w.maximalIdeal.valuation K s = 1)
    (hValOne35 : ∀ j, w.maximalIdeal.valuation K (t j) = 1) :
    ∑ j, Real.log (w (t j * (extendedTangentVectors f s a t (some j) (localCoordinateSelection Q a t w.maximalIdeal (some j)) /
        extendedPoint s a t (localCoordinateSelection Q a t w.maximalIdeal (some j))))) -
      (if ∃ i, w (extendedPoint s a t (localCoordinateSelection Q a t w.maximalIdeal i)) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) = 0 := by
  have hI : ∀ j, localCoordinateSelection Q a t w.maximalIdeal (some j) = .inl (some j) := fun j => by simp [localCoordinateSelection, hw]
  have hex : ¬ ∃ i, w (extendedPoint s a t (localCoordinateSelection Q a t w.maximalIdeal i)) ≠ 1 := by
    rintro ⟨i, hi⟩
    rcases i with _ | j
    · exact hi (finite_abs_eq_one_of_valuation_eq_one w hs hs1)
    · rw [hI j] at hi
      exact hi (finite_abs_eq_one_of_valuation_eq_one w (ht j) (hValOne35 j))
  simp only [hex, ↓reduceIte, sub_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hI j]
  simp [extendedTangentVectors, extendedPoint, ht j]

private theorem place_selection_is_frame [NumberField K] (Q : Finset (HeightOneSpectrum (𝓞 K))) (a : K) (t : Fin k → K)
    (p : HeightOneSpectrum (𝓞 K)) : IsCoordinateSelection (localCoordinateSelection Q a t p) := by
  refine ⟨rfl, fun j => ?_⟩
  simp only [localCoordinateSelection]
  split_ifs <;> simp

private theorem inl_is_frame : IsCoordinateSelection (k := k) Sum.inl := ⟨rfl, fun _ => .inl rfl⟩

theorem local_pair_bound_from_frames : LocalPairBoundFromFrames := by
  intro sizes G frames g k f hg hf K _ _ hK s a t hTSpec hf1 hs ha ht
  classical
  have hcard : Fintype.card (Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega
  obtain h | h := frames g (Option (Fin k)) (Option (Fin k ⊕ Fin k)) (extendedEquations f) hcard
    (extended_equations_bounded sizes hf hg) K hK (extendedPoint s a t) (extendedTangentVectors f s a t) (extended_vectors_tangent hTSpec hf1)
  · exact .inl h
  right
  intro Q hQ
  set x := extendedPoint s a t
  set v := extendedTangentVectors f s a t
  have htne : ∀ j, t j ≠ 0 := fun j => (ht j).1
  have hProdNe : ∏ j, t j ≠ 0 := prod_ne_zero_iff.2 fun j _ => htne j
  set P : K := (s * ∏ j, t j)⁻¹ with hPEq
  have hP : P ≠ 0 := inv_ne_zero (mul_ne_zero hs hProdNe)
  set z : (Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) → Fin k → K :=
    fun I j => t j * (v (some j) (I (some j)) / x (I (some j)))
  have hFrameEq : ∀ I, IsCoordinateSelection I → tangentLogMinor x v I = P * ∏ j, z I j := by
    intro I hI
    rw [log_det_eq_prod_of_coordinate_selection f s a t hI, hPEq, prod_mul_distrib]
    field_simp
    rfl
  have hz : ∀ I, IsCoordinateSelection I → ∀ j, z I j ≠ 0 := fun I hI j =>
    mul_ne_zero (htne j) (frame_diagonal_ratio_ne_zero f ha ht hI j)
  have hFrameNe : ∀ I, IsCoordinateSelection I → tangentLogMinor x v I ≠ 0 := fun I hI => by
    rw [hFrameEq I hI]
    exact mul_ne_zero hP (prod_ne_zero_iff.2 fun j _ => hz I hI j)
  have key := h (fun _ => Sum.inl) (fun w => localCoordinateSelection Q a t w.maximalIdeal) (fun _ => hFrameNe _ inl_is_frame)
    (fun w => hFrameNe _ (place_selection_is_frame Q a t w.maximalIdeal))
  have hsum : ∑ l, logHeight₁ (x l) = pairHeightBudget s a t := by
    simp only [x, Fintype.sum_sum_type, Fintype.sum_option, extendedPoint, Option.elim, pairHeightBudget, sum_add_distrib]
    ring
  rw [hsum] at key
  refine le_trans ?_ (key.trans_eq (by ring))
  have hinf : tangentLogMinor x v Sum.inl = P := by
    rw [hFrameEq _ inl_is_frame]
    refine (mul_eq_left₀ hP).2 (prod_eq_one fun j _ => ?_)
    simp only [z, v, x, extendedTangentVectors, extendedPoint, Option.elim, ite_true]
    field_simp [htne j]
  set Y : FinitePlace K → ℝ := fun w =>
    (∑ j, Real.log (w (z (localCoordinateSelection Q a t w.maximalIdeal) j))) -
      @ite ℝ (∃ i, w (x (localCoordinateSelection Q a t w.maximalIdeal i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with hY
  have hfin : ∀ w : FinitePlace K, Real.log (w (tangentLogMinor x v (localCoordinateSelection Q a t w.maximalIdeal))) -
      @ite ℝ (∃ i, w (x (localCoordinateSelection Q a t w.maximalIdeal i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 = Real.log (w P) + Y w := by
    intro w
    have hI := place_selection_is_frame Q a t w.maximalIdeal
    rw [hFrameEq _ hI, map_mul, map_prod, Real.log_mul ((FinitePlace.pos_iff).2 hP).ne'
      (prod_ne_zero_iff.2 fun j _ => ((FinitePlace.pos_iff).2 (hz _ hI j)).ne'),
      Real.log_prod fun j _ => ((FinitePlace.pos_iff).2 (hz _ hI j)).ne', hY]
    ring
  have hSupportSub2 : Function.support Y ⊆ (Q.image FinitePlace.mk : Set (FinitePlace K)) := by
    intro w hw
    by_contra hn
    have hMaxNotMem : w.maximalIdeal ∉ Q := fun hm => hn (by
      rw [coe_image]; exact ⟨_, hm, FinitePlace.mk_maximalIdeal w⟩)
    obtain ⟨hs1, hValOne35⟩ := hQ _ hMaxNotMem
    exact hw ((congrArg₂ _ rfl (by split_ifs <;> rfl)).trans (frame_contribution_eq_zero_outside f hs htne Q w hMaxNotMem hs1 hValOne35))
  have hLogSupportFinite2 : (Function.support fun w : FinitePlace K => Real.log (w P)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hP).subset fun w hw => ?_
    intro h1
    exact hw (by simp only [h1, Real.log_one])
  unfold ArithmeticCore.V.placeLogSum
  beta_reduce
  rw [hinf, finsum_congr hfin, finsum_add_distrib hLogSupportFinite2 ((Q.image FinitePlace.mk).finite_toSet.subset hSupportSub2),
    ← add_assoc, log_product_formula hP, zero_add, finsum_eq_sum_of_support_subset Y hSupportSub2,
    sum_image fun p _ q _ h => FinitePlace.mk_eq_iff.1 h]
  refine sum_le_sum fun p hp => ?_
  have := local_pair_sum_le_frame_logs f hs ha ht Q (FinitePlace.mk p) (by rwa [FinitePlace.maximalIdeal_mk])
  simp only [FinitePlace.maximalIdeal_mk] at this
  refine this.trans_eq ?_
  simp only [hY, FinitePlace.maximalIdeal_mk]
  exact congrArg₂ _ rfl (by split_ifs <;> rfl)

end ArithmeticResults.TorusEigenfunctions
