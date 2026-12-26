/- Reading edition
Proves elimination results by induction on the number of coordinates, using option-sum
reindexing, augmented identity matrices, row support counts and zero-block insertion
identities to absorb injective integer matrix maps.
-/

module
public import P.Auxiliary.M.MatrixActionMembershipLemmas

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Foundations
open ArithmeticModel
variable {A : ArithmeticModel} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem nonempty_option_fin_equiv_of_card {n : ℕ} (h : Fintype.card ι = n + 1) : Nonempty (Option (Fin n) ≃ ι) :=
  ⟨(finSuccEquiv n).symm.trans (Fintype.equivFinOfCardEq h).symm⟩

private theorem exists_elimination_of_card_eq (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.Elimination2 ι S (fun _ => 0) 0 X 0 := by
  induction n with
  | zero =>
    intro ι _ hι S
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
    exact ⟨0, Elimination2.nil ι S _ _⟩
  | succ n ih =>
    intro ι _ hι S
    obtain ⟨e⟩ := nonempty_option_fin_equiv_of_card hι
    obtain ⟨X, hX⟩ := ih (Fin n) (Fintype.card_fin n) (mapIntMatrix (eliminationMatrix e 0) S)
    have hX' : A.Elimination2 (Fin n) (mapIntMatrix (eliminationMatrix e 0) S) (fun j => (fun _ => (0 : ℝ)) (e (some j)))
        (fun j => (0 : ι → ℕ) (e (some j)) + if (0 : Fin n → ℤ) j = 0 then 0 else 1) X 0 := by
      convert hX using 1
      funext j
      simp
    have hs := Elimination2.step e 0 S (fun _ => (0 : ℝ)) 0 X 0 (fun j hj => absurd rfl hj) hX'
    exact ⟨_, by convert hs using 1; simp⟩

theorem self2 (α : ℝ) (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.Elimination2 ι S (fun _ => α) 0 X (α * FiniteRankModel.size2 S) := by
  intro ι _ hι S
  obtain ⟨X, hX⟩ := exists_elimination_of_card_eq (A := A) n ι hι S
  exact ⟨X, by simpa using hX.shift α⟩

def rowSupportCount (g : Matrix κ ι ℤ) (k : κ) : ℕ := ∑ i, if g k i = 0 then 0 else 1

open Classical in
def augmentIdentity {ι κ : Type} (g : Matrix κ ι ℤ) : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols g (1 : Matrix κ κ ℤ)

def optionSumEquiv {ι ι' : Type} (e : Option ι' ≃ ι) (κ : Type) : Option (ι' ⊕ κ) ≃ ι ⊕ κ where
  toFun o := o.elim (.inl (e none)) (Sum.map (fun i => e (some i)) id)
  invFun := Sum.elim (fun i => (e.symm i).map .inl) fun k => some (.inr k)
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · obtain ⟨o, rfl⟩ := e.surjective i
      cases o <;> simp
    · simp

omit [Fintype ι] in
theorem augmentIdentity_factor_column (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) :
    augmentIdentity (g.submatrix id fun i => e (some i)) *
      eliminationMatrix (optionSumEquiv e κ) (Sum.elim 0 fun k => -g k (e none)) = augmentIdentity g := by
  classical
  ext k x
  rcases x with i | k'
  · obtain ⟨o, rfl⟩ := e.surjective i
    cases o <;> simp [augmentIdentity, eliminationMatrix, optionSumEquiv, Matrix.mul_apply, Matrix.one_apply]
  · simp [augmentIdentity, eliminationMatrix, optionSumEquiv, Matrix.mul_apply, Matrix.one_apply]

omit [Fintype κ] in
theorem rowSupportCount_split_column (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) (k : κ) :
    rowSupportCount g k = (if g k (e none) = 0 then 0 else 1) + rowSupportCount (g.submatrix id fun i => e (some i)) k := by
  unfold rowSupportCount
  rw [← Equiv.sum_comp e, Fintype.sum_option]
  rfl

theorem augmentIdentity_estimate_induction {b : κ → ℝ} {X : ℝ≥0∞} {y : ℝ} (n : ℕ) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ (g : Matrix κ ι ℤ) (S : A.M.Sub (ι ⊕ κ)) (a : ι → ℝ)
      (c : κ → ℕ), (∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) →
      FiniteRankModel.size2 (mapIntMatrix (augmentIdentity g) S) = FiniteRankModel.size2 S →
      A.Elimination2 κ (mapIntMatrix (augmentIdentity g) S) b (fun k => c k + rowSupportCount g k) X y →
      ∃ X', X + A.globalMapDefect (augmentIdentity g) S ≤ X' ∧ A.Elimination2 (ι ⊕ κ) S (Sum.elim a b) (Sum.elim 0 c) X' y := by
  classical
  induction n with
  | zero =>
    intro ι _ hι g S a c _ _ h
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
    have ht : augmentIdentity g = equivMatrix ℤ (Equiv.emptySum ι κ).symm.symm := by
      ext k j
      rcases j with i | k'
      · exact isEmptyElim i
      · simp [augmentIdentity, equivMatrix, Matrix.one_apply, eq_comm]
    obtain ⟨h0, h1⟩ := defect_zero_of_reindex (Equiv.emptySum ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert h1 using 1
    · funext j
      rcases j with i | k
      · exact isEmptyElim i
      · rfl
    · funext j
      rcases j with i | k
      · exact isEmptyElim i
      · simp [rowSupportCount]
  | succ n ih =>
    intro ι _ hι g S a c hab hlg h
    obtain ⟨e⟩ := nonempty_option_fin_equiv_of_card hι
    have hAugmentProp : mapIntMatrix (augmentIdentity (g.submatrix id fun i => e (some i)))
        (mapIntMatrix (eliminationMatrix (optionSumEquiv e κ) (Sum.elim 0 fun k => -g k (e none))) S) = mapIntMatrix (augmentIdentity g) S := by
      rw [intMap_intMap, augmentIdentity_factor_column]
    have hAugmentCastAux := dim_map_le (intMatrixCast ℚ (augmentIdentity (g.submatrix id fun i => e (some i))))
      (mapIntMatrix (eliminationMatrix (optionSumEquiv e κ) (Sum.elim 0 fun k => -g k (e none))) S)
    have hExtendedCastAux := dim_map_le (intMatrixCast ℚ (eliminationMatrix (optionSumEquiv e κ) (Sum.elim 0 fun k => -g k (e none)))) S
    have hDimEq10 : FiniteRankModel.size2 (mapIntMatrix (eliminationMatrix (optionSumEquiv e κ) (Sum.elim 0 fun k => -g k (e none))) S) = FiniteRankModel.size2 S := by
      change FiniteRankModel.size2 (mapIntMatrix _ _) ≤ _ at hAugmentCastAux
      rw [hAugmentProp, hlg] at hAugmentCastAux
      exact le_antisymm hExtendedCastAux hAugmentCastAux
    have hElim4 : A.Elimination2 κ (mapIntMatrix (augmentIdentity (g.submatrix id fun i => e (some i)))
        (mapIntMatrix (eliminationMatrix (optionSumEquiv e κ) (Sum.elim 0 fun k => -g k (e none))) S)) b
        (fun k => (c k + if g k (e none) = 0 then 0 else 1) + rowSupportCount (g.submatrix id fun i => e (some i)) k) X y := by
      rw [hAugmentProp]
      convert h using 1
      funext k
      rw [rowSupportCount_split_column e g k]
      ring
    obtain ⟨X₁, hX₁, h₁⟩ := ih (Fin n) (Fintype.card_fin n) (g.submatrix id fun i => e (some i))
      (mapIntMatrix (eliminationMatrix (optionSumEquiv e κ) (Sum.elim 0 fun k => -g k (e none))) S) (fun i => a (e (some i)))
      (fun k => c k + if g k (e none) = 0 then 0 else 1)
      (fun k i hki => hab k _ hki) (by rw [hAugmentProp, hlg, hDimEq10]) hElim4
    have hNonzeroEntry : ∀ j, (Sum.elim (0 : Fin n → ℤ) fun k => -g k (e none)) j ≠ 0 →
        Real.log |((Sum.elim (0 : Fin n → ℤ) fun k => -g k (e none)) j : ℝ)| ≤
          Sum.elim a b (optionSumEquiv e κ none) - Sum.elim a b (optionSumEquiv e κ (some j)) := by
      rintro (i | k) hj
      · simp at hj
      · have hk : g k (e none) ≠ 0 := by simpa using hj
        simpa [optionSumEquiv, abs_neg] using hab k (e none) hk
    have hsub : A.Elimination2 (Fin n ⊕ κ) (mapIntMatrix (eliminationMatrix (optionSumEquiv e κ) (Sum.elim 0 fun k => -g k (e none))) S)
        (fun j => Sum.elim a b (optionSumEquiv e κ (some j)))
        (fun j => Sum.elim (0 : ι → ℕ) c (optionSumEquiv e κ (some j)) +
          if (Sum.elim (0 : Fin n → ℤ) fun k => -g k (e none)) j = 0 then 0 else 1) X₁ y := by
      convert h₁ using 1
      · funext j
        rcases j with i | k <;> simp [optionSumEquiv]
      · funext j
        rcases j with i | k <;> simp [optionSumEquiv]
    have hs := Elimination2.step (optionSumEquiv e κ) _ S (Sum.elim a b) (Sum.elim 0 c) X₁ y hNonzeroEntry hsub
    refine ⟨A.globalMapDefect (eliminationMatrix (optionSumEquiv e κ) (Sum.elim 0 fun k => -g k (e none))) S + X₁, ?_, ?_⟩
    · calc X + A.globalMapDefect (augmentIdentity g) S
          = X + A.globalMapDefect (augmentIdentity (g.submatrix id fun i => e (some i)) *
              eliminationMatrix (optionSumEquiv e κ) (Sum.elim 0 fun k => -g k (e none))) S := by rw [augmentIdentity_factor_column]
        _ ≤ X + (A.globalMapDefect (augmentIdentity (g.submatrix id fun i => e (some i)))
              (mapIntMatrix (eliminationMatrix (optionSumEquiv e κ) (Sum.elim 0 fun k => -g k (e none))) S) +
            A.globalMapDefect (eliminationMatrix (optionSumEquiv e κ) (Sum.elim 0 fun k => -g k (e none))) S) := by
          gcongr
          exact defect_mul_le _ _ _
        _ ≤ X₁ + A.globalMapDefect (eliminationMatrix (optionSumEquiv e κ) (Sum.elim 0 fun k => -g k (e none))) S := by
          rw [← add_assoc]
          gcongr
        _ = _ := add_comm _ _
    · convert hs using 1
      rw [hDimEq10]
      simp [optionSumEquiv]

open Classical in
def insertZeroBlock (ι κ μ : Type) : Matrix (ι ⊕ (κ ⊕ μ)) (ι ⊕ μ) ℤ := Matrix.fromBlocks 1 0 0 (inclRight κ μ)

omit [Fintype κ] in
theorem arithmeticAction_insertZeroBlock (x : ι ⊕ μ → A.M.W) : act2 A.M.W (intMatrixCast ℚ (insertZeroBlock ι κ μ)) x =
    Sum.elim (fun i => x (.inl i)) (Sum.elim (fun _ => 0) fun m => x (.inr m)) := by
  classical
  funext j
  rcases j with i | k | m <;>
    simp [AuxiliaryTheory.arithmeticAction_apply, insertZeroBlock, intMatrixCast, inclRight, Fintype.sum_sum_type, Matrix.one_apply]

theorem transpose_mul_insertZeroBlock [DecidableEq ι] [DecidableEq μ] : (insertZeroBlock ι κ μ).transpose * insertZeroBlock ι κ μ = 1 := by
  ext a b
  rcases a with i | m <;> rcases b with i' | m' <;>
    simp [Matrix.mul_apply, insertZeroBlock, inclRight, Matrix.one_apply, Fintype.sum_sum_type] <;>
    simp [eq_comm]

theorem augmentIdentity_mul_insertZeroBlock [DecidableEq μ] (g : Matrix κ ι ℤ) :
    augmentIdentity (Matrix.fromRows g (0 : Matrix μ ι ℤ)) * insertZeroBlock ι κ μ = Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ) := by
  classical
  ext a b
  rcases a with k | m <;> rcases b with i | m' <;>
    simp [augmentIdentity, insertZeroBlock, inclRight, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem map_insertZeroBlock_directSum (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    mapIntMatrix (insertZeroBlock ι κ μ) (blockSum2 S S') = blockSum2 S (blockSum2 (⊥ : A.M.Sub κ) S') := by
  apply sub_ext
  intro x
  simp only [mem_map2, mem_prod2, mem_bot2, arithmeticAction_insertZeroBlock]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, rfl, h2⟩
  · rintro ⟨h1, h0, h2⟩
    refine ⟨Sum.elim (fun i => x (.inl i)) (fun m => x (.inr (.inr m))), ⟨h1, h2⟩, ?_⟩
    funext j
    rcases j with i | k | m
    · rfl
    · exact (congrFun h0 k).symm
    · rfl

omit [Fintype κ] in
private theorem arithmetic_action_from_blocks_one [DecidableEq μ] (g : Matrix κ ι ℤ) (z : ι ⊕ μ → A.M.W) :
    act2 A.M.W (intMatrixCast ℚ (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ))) z =
      Sum.elim (act2 A.M.W (intMatrixCast ℚ g) fun i => z (.inl i)) fun m => z (.inr m) := by
  funext j
  rcases j with k | m <;> simp [AuxiliaryTheory.arithmeticAction_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem map_blockDiagonal_directSum [DecidableEq μ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    mapIntMatrix (Matrix.fromBlocks g 0 0 1) (blockSum2 S S') = blockSum2 (mapIntMatrix g S) S' := by
  apply sub_ext
  intro x
  simp only [mem_map2, mem_prod2, arithmetic_action_from_blocks_one]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨_, h1, rfl⟩, h2⟩
  · rintro ⟨⟨w, hw, hwx⟩, h2⟩
    refine ⟨Sum.elim w (fun m => x (.inr m)), ⟨hw, h2⟩, ?_⟩
    funext j
    rcases j with k | m
    · exact congrFun hwx k
    · rfl

private theorem arithmetic_action_equiv_matrix {ι κ : Type} [Fintype ι] (e : ι ≃ κ) (x : ι → A.M.W) :
    act2 A.M.W (equivMatrix ℚ e) x = fun k => x (e.symm k) := by
  funext k
  rw [AuxiliaryTheory.arithmeticAction_apply, Finset.sum_eq_single (e.symm k)]
  · simp [equivMatrix]
  · intro i _ hi
    have hk : e i ≠ k := fun h => hi (by rw [← h]; simp)
    simp [equivMatrix, hk]
  · simp

theorem perm_matrix_sumAssoc_directSum (S : A.M.Sub ι) (T : A.M.Sub κ) (S' : A.M.Sub μ) :
    perm_matrix (Equiv.sumAssoc ι κ μ).symm (blockSum2 S (blockSum2 T S')) = blockSum2 (blockSum2 S T) S' := by
  apply sub_ext
  intro x
  simp only [mem_map2, mem_prod2, arithmetic_action_equiv_matrix]
  constructor
  · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun j => x ((Equiv.sumAssoc ι κ μ).symm j), ⟨h1, h2, h3⟩, ?_⟩
    funext j
    simp

theorem sum_log_rowSupportCount_fromRows_zero (g : Matrix κ ι ℤ) :
    ∑ j : κ ⊕ μ, Real.log (1 + rowSupportCount (Matrix.fromRows g (0 : Matrix μ ι ℤ)) j) = logRowSupport g := by
  simp [logRowSupport, rowSupportCount, Fintype.sum_sum_type, Finset.card_filter]
  congr!

theorem binomialRowFactor {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.Elimination2 (κ ⊕ μ) (blockSum2 (mapIntMatrix g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.globalMapDefect g S ≤ X' ∧ y - logRowSupport g ≤ y' ∧
      A.Elimination2 ((ι ⊕ κ) ⊕ μ) (blockSum2 (blockSum2 S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := by
  classical
  have hsplit : (insertZeroBlock ι κ μ).transpose * insertZeroBlock ι κ μ = 1 := transpose_mul_insertZeroBlock
  have hMulVecInjective2 : Function.Injective (insertZeroBlock ι κ μ).mulVec := by
    intro x x' hx
    have := congrArg (insertZeroBlock ι κ μ).transpose.mulVec hx
    simpa [Matrix.mulVec_mulVec, hsplit] using this
  have hinj : Function.Injective (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ)).mulVec := by
    intro x x' hx
    have h1 : g.mulVec (fun i => x (.inl i)) = g.mulVec (fun i => x' (.inl i)) := by
      funext k
      have := congrFun hx (.inl k)
      simpa [Matrix.fromBlocks_mulVec, Function.comp_def] using this
    funext j
    rcases j with i | m
    · exact congrFun (hg h1) i
    · have := congrFun hx (.inr m)
      simpa [Matrix.fromBlocks_mulVec, Function.comp_def] using this
  have hA : mapIntMatrix (augmentIdentity (Matrix.fromRows g (0 : Matrix μ ι ℤ))) (blockSum2 S (blockSum2 (⊥ : A.M.Sub κ) S')) =
      mapIntMatrix (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ)) (blockSum2 S S') := by
    rw [← map_insertZeroBlock_directSum, intMap_intMap, augmentIdentity_mul_insertZeroBlock]
  have hlg : FiniteRankModel.size2 (mapIntMatrix (augmentIdentity (Matrix.fromRows g (0 : Matrix μ ι ℤ))) (blockSum2 S (blockSum2 (⊥ : A.M.Sub κ) S'))) =
      FiniteRankModel.size2 (blockSum2 S (blockSum2 (⊥ : A.M.Sub κ) S')) := by
    rw [hA, dim_intMap_of_injective hinj, ← map_insertZeroBlock_directSum, dim_intMap_of_injective hMulVecInjective2]
  have hfb : A.globalMapDefect (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ)) (blockSum2 S S') = A.globalMapDefect g S := by
    unfold ArithmeticModel.globalMapDefect
    congr 1
    funext ℓ
    rw [extendedLocalDefect_blockDiagonal, extendedLocalDefect_of_left_inverse ℓ (s := 1) (Matrix.one_mul (1 : Matrix μ μ ℤ)), add_zero]
  have hAugmentLe : A.globalMapDefect g S ≤
      A.globalMapDefect (augmentIdentity (Matrix.fromRows g (0 : Matrix μ ι ℤ))) (blockSum2 S (blockSum2 (⊥ : A.M.Sub κ) S')) := by
    rw [← hfb, ← augmentIdentity_mul_insertZeroBlock, ← map_insertZeroBlock_directSum]
    exact (defect_mul_le _ _ _).trans_eq (by rw [defect_eq_zero_of_left_inv hsplit, add_zero])
  obtain ⟨y₁, hy₁, h₁⟩ := h.count2 (rowSupportCount (Matrix.fromRows g (0 : Matrix μ ι ℤ)))
  have hab' : ∀ j i, Matrix.fromRows g (0 : Matrix μ ι ℤ) j i ≠ 0 →
      Real.log |((Matrix.fromRows g (0 : Matrix μ ι ℤ) j i : ℤ) : ℝ)| ≤ a i - Sum.elim b a' j := by
    rintro (k | m) i hki
    · simpa using hab k i (by simpa using hki)
    · simp at hki
  obtain ⟨X', hX', hElim4⟩ := augmentIdentity_estimate_induction (b := Sum.elim b a') (X := X) (y := y₁) (Fintype.card ι) ι rfl
    (Matrix.fromRows g (0 : Matrix μ ι ℤ)) (blockSum2 S (blockSum2 (⊥ : A.M.Sub κ) S')) a 0 hab' hlg
    (by rw [hA, map_blockDiagonal_directSum]; exact h₁)
  have hp := hElim4.perm_matrix (Equiv.sumAssoc ι κ μ).symm
  rw [perm_matrix_sumAssoc_directSum] at hp
  refine ⟨X', y₁, (add_le_add le_rfl hAugmentLe).trans hX', ?_, ?_⟩
  · rw [← sum_log_rowSupportCount_fromRows_zero g (μ := μ)]
    exact hy₁
  · convert hp using 1
    · funext j
      rcases j with (i | k) | m <;> rfl
    · funext j
      rcases j with (i | k) | m <;> rfl

end Foundations
end AuxiliaryTheory
