/- Reading edition
Combines valuation comparisons, pair permutations and fourth-power estimates to show that
without label symmetry every base maximizer retains its value in every direction.
-/

import P.Arithmetic.Q.QuadrilateralProofDependencies

noncomputable section

namespace ArithmeticCore.QuadrilateralBound

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples
open Equiv

namespace maximizer_persists_without_symmetry

theorem lt_of_dim_lt2 {a b : Γ} (hb : b ≠ 0) (h : size2 a < size2 b) : a < b := by
  by_cases ha : a = 0
  · subst ha; exact zero_lt_iff.2 hb
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
    unfold size2 at h
    simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
    rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
    exact Prod.Lex.lt_iff.2 (Or.inl h)

theorem eq_of_dim_eq_order_eq3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : size2 a = size2 b) (h2 : secondaryOrder a = secondaryOrder b) :
    a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold size2 at h1
  unfold secondaryOrder at h2
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at h1 h2
  have h : ofLex (Multiplicative.toAdd x) = ofLex (Multiplicative.toAdd y) := Prod.ext h1 h2
  exact congrArg _ (Multiplicative.toAdd.injective (ofLex.injective h))

theorem order_eq_zero_of_all_nonneg2 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem p K F D) (g : F) (h : ∀ d, 0 ≤ secondaryOrder (S.w d g)) (d : S.Dir) : secondaryOrder (S.w d g) = 0 := by
  have hsum := S.sum g
  rw [finsum_eq_sum_of_support_subset_of_finite _ (s := {d | secondaryOrder (S.w d g) ≠ 0})
    (fun x hx => hx) (S.fin g)] at hsum
  by_contra hd
  exact hd ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).1 hsum d (by simpa using hd))

theorem w_add_eq_of_dim_base_lt {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem p K F D) (d : S.Dir) {g e : F} (hg : g ≠ 0) (h : size2 (S.projectedUnitValuation e) < size2 (S.projectedUnitValuation g)) :
    S.w d (g + e) = S.w d g := by
  apply Valuation.map_eq_of_sub_lt
  rw [add_sub_cancel_left]
  apply lt_of_dim_lt2 ((Valuation.ne_zero_iff _).2 hg)
  rw [S.size, S.size]
  exact h

theorem sort_pairs_exchange_pairs {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    orderWithinPairs w (swapPairs3 u) = swapPairs3 (orderWithinPairs w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h3 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [orderWithinPairs, swapPairs3, h1, h3, Equiv.swap_apply_def]

theorem dim_one12 : size2 (1 : Γ) = 0 := by
  have h : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h]; unfold size2
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem valuationOrder_one2 : secondaryOrder (1 : Γ) = 0 := by
  have h : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h]; unfold secondaryOrder
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem dim_lt_of_lt_of_order_eq2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : secondaryOrder a = secondaryOrder b) (h : a < b) :
    size2 a < size2 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold size2
  unfold secondaryOrder at h1
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at h1 ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact h
  · exact absurd h1 (ne_of_lt h)

theorem dim_neg_of_valuationOrder_eq_zero_of_lt_one {a : Γ} (ha : a ≠ 0) (ho : secondaryOrder a = 0) (h : a < 1) : size2 a < 0 := by
  have h' := dim_lt_of_lt_of_order_eq2 ha one_ne_zero (by rw [ho, valuationOrder_one2]) h
  rwa [dim_one12] at h'

theorem exists_common_maximizer {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hm : ¬ HasNonconstantReduction u S) :
    ∃ i, S.projectedUnitValuation (u i) = maxCoordValuation S.projectedUnitValuation u ∧ ∀ d, maxCoordValuation (S.w d) u = S.w d (u i) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.projectedUnitValuation (u i))
  have hi' : S.projectedUnitValuation (u i) = maxCoordValuation S.projectedUnitValuation u := hi.symm
  refine ⟨i, hi', fun d => le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.le_sup (f :=
    fun i => S.w d (u i)) (Finset.mem_univ i))⟩
  have hui : S.projectedUnitValuation (u i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu i)
  by_cases hj : S.projectedUnitValuation (u j) = maxCoordValuation S.projectedUnitValuation u
  · simp only [HasNonconstantReduction, not_exists, not_and, not_forall, not_not] at hm
    obtain ⟨c, hc⟩ := hm i j hi'
    set q := u j / u i with hq
    have hqVal : S.projectedUnitValuation q = 1 := by
      rw [hq, map_div₀, hj, ← hi', div_self hui]
    have hc1 : S.projectedUnitValuation (algebraMap K F c) = 1 := by
      rw [← hqVal]; apply Valuation.map_eq_of_sub_lt
      rw [Valuation.map_sub_swap, hqVal]; exact hc
    have hdc : S.w d (algebraMap K F c) = 1 := by
      apply eq_of_dim_eq_order_eq3 _ one_ne_zero
      · rw [S.size, hc1]
      · rw [S.const, valuationOrder_one2]
      · intro h0
        have := S.size d (algebraMap K F c)
        rw [h0, hc1, dim_one12] at this
        rw [(Valuation.zero_iff _).1 h0, map_zero] at hc1
        exact zero_ne_one hc1
    have hValOne42 : S.w d q = 1 := by
      rw [← hdc]
      by_cases hqc : q - algebraMap K F c = 0
      · rw [sub_eq_zero.1 hqc]
      · apply Valuation.map_eq_of_sub_lt
        rw [Valuation.map_sub_swap]
        apply lt_of_dim_lt2 (by rw [hdc]; exact one_ne_zero)
        rw [S.size, S.size, hc1, dim_one12]
        have h0 := dim_lt_of_lt_of_order_eq2 ((Valuation.ne_zero_iff _).2 hqc) one_ne_zero
          (by rw [S.real2, valuationOrder_one2]) hc
        rw [Valuation.map_sub_swap]
        rwa [dim_one12] at h0
    have : u j = q * u i := by rw [hq, div_mul_cancel₀ _ (hu i)]
    rw [this, map_mul, hValOne42, one_mul]
  · have hlt : S.projectedUnitValuation (u j) < S.projectedUnitValuation (u i) := by
      rw [hi']; exact lt_of_le_of_ne (Finset.le_sup (f := fun i => S.projectedUnitValuation (u i))
        (Finset.mem_univ j)) hj
    apply le_of_lt
    apply lt_of_dim_lt2 ((Valuation.ne_zero_iff _).2 (hu i))
    rw [S.size, S.size]
    exact dim_lt_of_lt_of_order_eq2 ((Valuation.ne_zero_iff _).2 (hu j)) hui (by rw [S.real2, S.real2]) hlt

theorem order_antitone_of_dim_eq {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : size2 a = size2 b) (h : a ≤ b) :
    secondaryOrder b ≤ secondaryOrder a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold size2 at h1
  unfold secondaryOrder
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h1 ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact absurd h1 (ne_of_lt h)
  · exact neg_le_neg h

theorem direction_eq_base_of_all_le {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {G : F} (hG : G ≠ 0)
    (h : ∀ d, S.w d G ≤ S.projectedUnitValuation G) (d : S.Dir) : S.w d G = S.projectedUnitValuation G := by
  have hNonzero : ∀ d, S.w d G ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 hG
  have h0 : S.projectedUnitValuation G ≠ 0 := (Valuation.ne_zero_iff _).2 hG
  have hOrderGNonneg : ∀ d, 0 ≤ secondaryOrder (S.w d G) := fun d => by
    have := order_antitone_of_dim_eq (hNonzero d) h0 (S.size d G) (h d)
    rwa [S.real2] at this
  exact eq_of_dim_eq_order_eq3 (hNonzero d) h0 (S.size d G) (by rw [order_eq_zero_of_all_nonneg2 S G hOrderGNonneg d, S.real2])

theorem max_val_le_of_range_subset {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (h : ∀ i, ∃ j, a i = b j) : maxCoordValuation w a ≤ maxCoordValuation w b := by
  unfold maxCoordValuation
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨j, hj⟩ := h i
  rw [hj]
  exact Finset.le_sup (f := fun j => w (b j)) (Finset.mem_univ j)

theorem max_val_comp_two_perms {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ τ : Perm (Fin 4)) : maxCoordValuation w (u ∘ σ ∘ τ) = maxCoordValuation w u := by
  apply le_antisymm
  · exact max_val_le_of_range_subset w _ _ fun i => ⟨σ (τ i), rfl⟩
  · exact max_val_le_of_range_subset w _ _ fun i => ⟨τ.symm (σ.symm i), by simp⟩

theorem max_val_sorted_candidate {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hb : b ∈ [u, swapPairs3 u]) :
    maxCoordValuation w (orderWithinPairs w b) = maxCoordValuation w u := by
  have hs : maxCoordValuation w (orderWithinPairs w b) = maxCoordValuation w b := max_val_comp_two_perms w b _ _
  rw [hs]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · rfl
  · apply le_antisymm
    · apply max_val_le_of_range_subset
      intro i
      fin_cases i <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    · apply max_val_le_of_range_subset
      intro i
      fin_cases i <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩

theorem direction_eq_of_base_maximizers {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hm : ¬ HasNonconstantReduction u S) {i j : Fin 4}
    (hi : S.projectedUnitValuation (u i) = maxCoordValuation S.projectedUnitValuation u) (hj : S.projectedUnitValuation (u j) = maxCoordValuation S.projectedUnitValuation u) (d : S.Dir) :
    S.w d (u j) = S.w d (u i) := by
  have hui : S.projectedUnitValuation (u i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu i)
  simp only [HasNonconstantReduction, not_exists, not_and, not_forall, not_not] at hm
  obtain ⟨c, hc⟩ := hm i j hi
  set q := u j / u i with hq
  have hqVal : S.projectedUnitValuation q = 1 := by
    rw [hq, map_div₀, hj, ← hi, div_self hui]
  have hc1 : S.projectedUnitValuation (algebraMap K F c) = 1 := by
    rw [← hqVal]; apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, hqVal]; exact hc
  have hdc : S.w d (algebraMap K F c) = 1 := by
    apply eq_of_dim_eq_order_eq3 _ one_ne_zero
    · rw [S.size, hc1]
    · rw [S.const, valuationOrder_one2]
    · intro h0
      have := S.size d (algebraMap K F c)
      rw [h0, hc1, dim_one12] at this
      rw [(Valuation.zero_iff _).1 h0, map_zero] at hc1
      exact zero_ne_one hc1
  have hValOne42 : S.w d q = 1 := by
    rw [← hdc]
    by_cases hqc : q - algebraMap K F c = 0
    · rw [sub_eq_zero.1 hqc]
    · apply Valuation.map_eq_of_sub_lt
      rw [Valuation.map_sub_swap]
      apply lt_of_dim_lt2 (by rw [hdc]; exact one_ne_zero)
      rw [S.size, S.size, hc1, dim_one12]
      have h0 := dim_lt_of_lt_of_order_eq2 ((Valuation.ne_zero_iff _).2 hqc) one_ne_zero
        (by rw [S.real2, valuationOrder_one2]) hc
      rw [Valuation.map_sub_swap]
      rwa [dim_one12] at h0
  have : u j = q * u i := by rw [hq, div_mul_cancel₀ _ (hu i)]
  rw [this, map_mul, hValOne42, one_mul]

theorem direction_lt_of_base_lt4 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (d : S.Dir) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : S.projectedUnitValuation x < S.projectedUnitValuation y) : S.w d x < S.w d y := by
  apply lt_of_dim_lt2 ((Valuation.ne_zero_iff _).2 hy)
  rw [S.size, S.size]
  exact dim_lt_of_lt_of_order_eq2 ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)
    (by rw [S.real2, S.real2]) h

theorem both_eq_of_sum_lt_of_either_eq {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hxy : w (x + y) < N) (h : w y = N ∨ w x = N) :
    w x = N ∧ w y = N := by
  by_contra hNonzero
  have hd : w x ≠ w y := by
    intro heq
    rcases h with h | h
    · exact hNonzero ⟨heq.trans h, h⟩
    · exact hNonzero ⟨h, heq.symm.trans h⟩
  have hm := (Valuation.map_add_of_distinct_val _ hd) ▸ hxy
  rcases h with h | h
  · exact (lt_of_le_of_lt (le_max_right _ _) hm).ne h
  · exact (lt_of_le_of_lt (le_max_left _ _) hm).ne h

theorem sort_eq_or_swap_first_of_last_max {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) {L Θ : Γ}
    (hN : UniformValuationHypotheses u S L Θ) (hDataZ : UniformFourthPowerBound u S Θ) (hY : DeltaMaximumBounds u S Θ) (hM : ¬ HasNonconstantReduction u S) {b : Fin 4 → F}
    (hb : b ∈ [u, swapPairs3 u]) (hmax : orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b = maxSwappedBound D S.projectedUnitValuation S.δ0 u) (d : S.Dir)
        (h3 : S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 3) = maxCoordValuation S.projectedUnitValuation u) :
    orderWithinPairs (S.w d) b = orderWithinPairs S.projectedUnitValuation b ∨ (S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) = S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) ∧
      S.w d (orderWithinPairs S.projectedUnitValuation b 1) < S.w d (orderWithinPairs S.projectedUnitValuation b 0) ∧
      orderWithinPairs (S.w d) b = orderWithinPairs S.projectedUnitValuation b ∘ (Equiv.swap (0 : Fin 4) 1 : Perm (Fin 4))) := by
  have hnb : ∀ k, b k ≠ 0 := by
    intro k
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne k
    · rw [List.mem_singleton.1 h]; fin_cases k <;> simp [swapPairs3, hu.ne]
  have hPairSumLt : S.projectedUnitValuation (u 0 + u 1) < maxCoordValuation S.projectedUnitValuation u := hN.2.2.2.2.2.1.2.1
  have hLastMax : S.projectedUnitValuation (b 3) = maxCoordValuation S.projectedUnitValuation u ∨ S.projectedUnitValuation (b 2) = maxCoordValuation S.projectedUnitValuation u := by
    unfold orderWithinPairs at h3
    by_cases h1 : S.projectedUnitValuation (b 1) < S.projectedUnitValuation (b 0) <;> by_cases h2 : S.projectedUnitValuation (b 3) < S.projectedUnitValuation (b 2) <;>
      simp [h1, h2, Equiv.swap_apply_def] at h3 <;> tauto
  have key : S.projectedUnitValuation (b 2) = S.projectedUnitValuation (b 3) ∧ S.w d (b 2) = S.w d (b 3) := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h] at hLastMax ⊢
      have hsum : u 2 + u 3 = -(u 0 + u 1) := by
        have := hu.eq
        rw [Fin.sum_univ_four] at this
        linear_combination this
      obtain ⟨h2, h3⟩ := both_eq_of_sum_lt_of_either_eq S.projectedUnitValuation
        (by rw [hsum, Valuation.map_neg]; exact hPairSumLt) hLastMax
      exact ⟨h2.trans h3.symm, (direction_eq_of_base_maximizers S u hu.ne hM h2 h3 d).symm⟩
    · rw [List.mem_singleton.1 h] at hLastMax ⊢
      have hFirstPairAttainsMax : S.projectedUnitValuation (u 1) = maxCoordValuation S.projectedUnitValuation u ∨ S.projectedUnitValuation (u 0) = maxCoordValuation S.projectedUnitValuation u := hLastMax
      obtain ⟨h0, h1⟩ := both_eq_of_sum_lt_of_either_eq S.projectedUnitValuation hPairSumLt hFirstPairAttainsMax
      exact ⟨h0.trans h1.symm, (direction_eq_of_base_maximizers S u hu.ne hM h0 h1 d).symm⟩
  have hNotLt11 : ¬ S.projectedUnitValuation (b 3) < S.projectedUnitValuation (b 2) := by rw [key.1]; exact lt_irrefl _
  have hNotBThreeLtBTwo : ¬ S.w d (b 3) < S.w d (b 2) := by rw [key.2]; exact lt_irrefl _
  by_cases hA : S.projectedUnitValuation (b 1) < S.projectedUnitValuation (b 0)
  · left
    unfold orderWithinPairs
    simp only [hA, direction_lt_of_base_lt4 S d (hnb 1) (hnb 0) hA, hNotLt11, hNotBThreeLtBTwo, ↓reduceIte]
  · by_cases hB : S.projectedUnitValuation (b 0) < S.projectedUnitValuation (b 1)
    · left
      unfold orderWithinPairs
      simp only [hA, lt_asymm (direction_lt_of_base_lt4 S d (hnb 0) (hnb 1) hB), hNotLt11, hNotBThreeLtBTwo, ↓reduceIte]
    · have hVal01_3 : S.projectedUnitValuation (b 0) = S.projectedUnitValuation (b 1) := le_antisymm (not_lt.1 hA) (not_lt.1 hB)
      by_cases hLtSwapped : S.w d (b 1) < S.w d (b 0)
      · right
        unfold orderWithinPairs
        simp only [hA, hLtSwapped, hNotLt11, hNotBThreeLtBTwo, ↓reduceIte, Equiv.Perm.coe_one, Function.comp_id,
          Function.comp_apply, id, and_true]
        exact hVal01_3
      · left
        unfold orderWithinPairs
        simp only [hA, hLtSwapped, hNotLt11, hNotBThreeLtBTwo, ↓reduceIte]

theorem mul_fourth_val_eq_of_dim_sub_lt {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem p K F D) (d : S.Dir) (x Y yApprox2 : F) (hx : x ≠ 0) (hPointYNe : yApprox2 ≠ 0)
    (h : size2 (S.projectedUnitValuation (Y - yApprox2)) < size2 (S.projectedUnitValuation yApprox2)) : S.w d (x * Y ^ 4) = S.w d (x * yApprox2 ^ 4) := by
  by_cases h0 : Y - yApprox2 = 0
  · rw [sub_eq_zero.1 h0]
  have hBaseBoundNeZero : S.projectedUnitValuation yApprox2 ≠ 0 := (Valuation.ne_zero_iff _).2 hPointYNe
  have hlt : S.projectedUnitValuation (Y - yApprox2) < S.projectedUnitValuation yApprox2 := lt_of_dim_lt2 hBaseBoundNeZero h
  have hY : S.projectedUnitValuation Y = S.projectedUnitValuation yApprox2 := Valuation.map_eq_of_sub_lt _ hlt
  have hCubicSumLeCube : S.projectedUnitValuation (Y ^ 3 + Y ^ 2 * yApprox2 + Y * yApprox2 ^ 2 + yApprox2 ^ 3) ≤ S.projectedUnitValuation yApprox2 ^ 3 := by
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_ <;>
      simp only [map_mul, map_pow, hY] <;>
      first
        | exact le_rfl
        | exact le_of_eq (pow_succ _ 2).symm
        | exact le_of_eq (pow_succ' _ 2).symm
  have he : x * Y ^ 4 =
      x * yApprox2 ^ 4 + x * ((Y - yApprox2) * (Y ^ 3 + Y ^ 2 * yApprox2 + Y * yApprox2 ^ 2 + yApprox2 ^ 3)) := by
    ring
  rw [he]
  have hg : x * yApprox2 ^ 4 ≠ 0 := mul_ne_zero hx (pow_ne_zero 4 hPointYNe)
  by_cases he0 : x * ((Y - yApprox2) * (Y ^ 3 + Y ^ 2 * yApprox2 + Y * yApprox2 ^ 2 + yApprox2 ^ 3)) = 0
  · rw [he0, add_zero]
  apply w_add_eq_of_dim_base_lt S d hg
  apply dim_lt_of_lt_of_order_eq2 ((Valuation.ne_zero_iff _).2 he0) ((Valuation.ne_zero_iff _).2 hg)
    (by rw [S.real2, S.real2])
  rw [map_mul, map_mul, map_mul, map_pow]
  have hx0 : 0 < S.projectedUnitValuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  apply mul_lt_mul_of_pos_left _ hx0
  calc S.projectedUnitValuation (Y - yApprox2) * S.projectedUnitValuation (Y ^ 3 + Y ^ 2 * yApprox2 + Y * yApprox2 ^ 2 + yApprox2 ^ 3)
        ≤ S.projectedUnitValuation (Y - yApprox2) * S.projectedUnitValuation yApprox2 ^ 3 := by gcongr
    _ < S.projectedUnitValuation yApprox2 * S.projectedUnitValuation yApprox2 ^ 3 := mul_lt_mul_of_pos_right hlt (pow_pos (zero_lt_iff.2 hBaseBoundNeZero) 3)
    _ = S.projectedUnitValuation yApprox2 ^ 4 := (pow_succ' _ 3).symm


theorem dim_mul3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a * b) = size2 a + size2 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold size2
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem dim_inv7 {a : Γ} (ha : a ≠ 0) : size2 a⁻¹ = -size2 a := by
  have h := dim_mul3 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, dim_one12] at h
  linarith

theorem dim_div3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a / b) = size2 a - size2 b := by
  rw [div_eq_mul_inv, dim_mul3 ha (inv_ne_zero hb), dim_inv7 hb]
  ring

theorem dim_pow3 {a : Γ} (ha : a ≠ 0) (n : ℕ) : size2 (a ^ n) = n * size2 a := by
  induction n with
  | zero => simp [dim_one12]
  | succ n ih =>
    rw [pow_succ, dim_mul3 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem order_mul_eq_zero2 {a b : Γ} (ha : secondaryOrder a = 0) (hb : secondaryOrder b = 0) : secondaryOrder (a * b) = 0 := by
  by_cases h0 : a = 0
  · rw [h0, zero_mul]; exact ha ▸ h0 ▸ rfl
  by_cases h1 : b = 0
  · rw [h1, mul_zero]; exact hb ▸ h1 ▸ rfl
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 h1
  rw [← WithZero.coe_mul]
  unfold secondaryOrder at ha hb ⊢
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at ha hb ⊢
  show -((ofLex (Multiplicative.toAdd x)).2 + (ofLex (Multiplicative.toAdd y)).2) = 0
  linarith

theorem order_inv_eq_zero2 {a : Γ} (ha : secondaryOrder a = 0) : secondaryOrder a⁻¹ = 0 := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero]; exact ha ▸ h0 ▸ rfl
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h0
  rw [← WithZero.coe_inv]
  unfold secondaryOrder at ha ⊢
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at ha ⊢
  show -(-(ofLex (Multiplicative.toAdd x)).2) = 0
  linarith

theorem order_div_eq_zero2 {a b : Γ} (ha : secondaryOrder a = 0) (hb : secondaryOrder b = 0) : secondaryOrder (a / b) = 0 := by
  rw [div_eq_mul_inv]; exact order_mul_eq_zero2 ha (order_inv_eq_zero2 hb)

theorem order_pow_eq_zero2 {a : Γ} (ha : secondaryOrder a = 0) (n : ℕ) : secondaryOrder (a ^ n) = 0 := by
  induction n with
  | zero => simpa using valuationOrder_one2
  | succ n ih => rw [pow_succ]; exact order_mul_eq_zero2 ih ha

theorem le_iff_dim_le_of_order_zero3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hOrderA3 : secondaryOrder a = 0) (hOrderB3 : secondaryOrder b = 0) :
    a ≤ b ↔ size2 a ≤ size2 b := by
  constructor
  · intro h
    rcases eq_or_lt_of_le h with h | h
    · rw [h]
    · exact le_of_lt (dim_lt_of_lt_of_order_eq2 ha hb (hOrderA3.trans hOrderB3.symm) h)
  · intro h
    by_contra h'
    have := dim_lt_of_lt_of_order_eq2 hb ha (hOrderB3.trans hOrderA3.symm) (not_le.1 h')
    linarith

theorem lt_iff_dim_lt_of_order_zero2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hOrderA3 : secondaryOrder a = 0) (hOrderB3 : secondaryOrder b = 0) :
    a < b ↔ size2 a < size2 b := by
  rw [← not_le, ← not_le, le_iff_dim_le_of_order_zero3 hb ha hOrderB3 hOrderA3]

theorem point_y_sub_eq_error_terms {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (deltaDir δ0 : F → F) (φ c : F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0)
    (hl : lam D a ≠ 0) (h2 : (2 : F) ≠ 0) :
    mixedQuadraticCorrection D deltaDir a c - mixedQuadraticCorrection D δ0 a c =
      (deltaDir (normalizedLogDerivRatio D a) - δ0 (normalizedLogDerivRatio D a) - φ * D (normalizedLogDerivRatio D a)) -
      (deltaDir (a 1 / a 3) - δ0 (a 1 / a 3) - φ * D (a 1 / a 3)) / (a 1 / a 3) *
        (D (normalizedLogDerivRatio D a) / lam D a) +
      c * normalizedLogDerivRatio D a * ((deltaDir (a 0 / a 1) - δ0 (a 0 / a 1) - φ * D (a 0 / a 1)) / (a 0 / a 1) -
        (deltaDir (a 1 / a 3) - δ0 (a 1 / a 3) - φ * D (a 1 / a 3)) / (a 1 / a 3) * normalizedLogDerivRatio D a) := by
  have hg : a 0 / a 1 ≠ 0 := div_ne_zero h0 h1
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero h1 h3
  have hT : D (a 0 / a 1) = normalizedLogDerivRatio D a * lam D a * (a 0 / a 1) := by
    unfold normalizedLogDerivRatio; rw [div_mul_cancel₀ _ hl]; unfold logDeriv2; field_simp
  have hL : D (a 1 / a 3) = lam D a * (a 1 / a 3) := by
    unfold lam logDeriv2; field_simp
  unfold mixedQuadraticCorrection normalizedHalfSymbol halfSymbol symbol
  rw [hT, hL]
  generalize D (normalizedLogDerivRatio D a) = X at *
  generalize normalizedLogDerivRatio D a = T at *
  generalize lam D a = l at *
  generalize a 0 / a 1 = g at *
  generalize a 1 / a 3 = h at *
  field_simp
  ring

theorem point_y_sub_val_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (deltaDir δ0 : F → F) (φ c : F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0)
    (h3 : a 3 ≠ 0) (h2 : (2 : F) ≠ 0) (he : ∀ g, w (deltaDir g - δ0 g - φ * D g) ≤ w 2 * w g)
    (hc : w c ≤ 1) (ht : w (normalizedLogDerivRatio D a) ≤ 1) :
    w (mixedQuadraticCorrection D deltaDir a c - mixedQuadraticCorrection D δ0 a c) ≤ w 2 * max (w (normalizedLogDerivRatio D a)) (w (D (normalizedLogDerivRatio D a) / lam D a)) := by
  by_cases hl : lam D a = 0
  · have hT : normalizedLogDerivRatio D a = 0 := by unfold normalizedLogDerivRatio; rw [hl, div_zero]
    have hd : mixedQuadraticCorrection D deltaDir a c - mixedQuadraticCorrection D δ0 a c = deltaDir 0 - δ0 0 - φ * D 0 := by
      unfold mixedQuadraticCorrection; rw [hT, hl]; simp
    rw [hd]
    refine le_trans (he 0) ?_
    rw [map_zero, mul_zero]
    exact zero_le
  rw [point_y_sub_eq_error_terms D deltaDir δ0 φ c a h0 h1 h3 hl h2]
  have hE : ∀ g, g ≠ 0 → w ((deltaDir g - δ0 g - φ * D g) / g) ≤ w 2 := by
    intro g hg
    have hw : w g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    rw [map_div₀, div_eq_mul_inv]
    calc w (deltaDir g - δ0 g - φ * D g) * (w g)⁻¹ ≤ w 2 * w g * (w g)⁻¹ :=
          mul_le_mul' (he g) le_rfl
      _ = w 2 := mul_inv_cancel_right₀ hw _
  have hERatioOneThree := hE _ (div_ne_zero h1 h3)
  have hERatioZeroOne := hE _ (div_ne_zero h0 h1)
  set M := max (w (normalizedLogDerivRatio D a)) (w (D (normalizedLogDerivRatio D a) / lam D a)) with hM
  have hTermLeM : w (normalizedLogDerivRatio D a) ≤ M := le_max_left _ _
  have hLeMaxRight2 : w (D (normalizedLogDerivRatio D a) / lam D a) ≤ M := le_max_right _ _
  apply Valuation.map_add_le
  · apply Valuation.map_sub_le
    · exact le_trans (he _) (mul_le_mul' le_rfl hTermLeM)
    · rw [map_mul]; exact mul_le_mul' hERatioOneThree hLeMaxRight2
  · have hRatioZeroOneError : w ((deltaDir (a 0 / a 1) - δ0 (a 0 / a 1) - φ * D (a 0 / a 1)) / (a 0 / a 1) -
        (deltaDir (a 1 / a 3) - δ0 (a 1 / a 3) - φ * D (a 1 / a 3)) / (a 1 / a 3) * normalizedLogDerivRatio D a) ≤ w 2 := by
      apply Valuation.map_sub_le _ hERatioZeroOne
      rw [map_mul]
      calc _ ≤ w 2 * 1 := mul_le_mul' hERatioOneThree ht
        _ = w 2 := mul_one _
    rw [map_mul, map_mul]
    calc w c * w (normalizedLogDerivRatio D a) * _ ≤ 1 * M * w 2 := mul_le_mul' (mul_le_mul' hc hTermLeM) hRatioZeroOneError
      _ = w 2 * M := by rw [one_mul, mul_comm]

theorem sorted_first_val_le_second {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (orderWithinPairs w b 0) ≤ w (orderWithinPairs w b 1) := by
  unfold orderWithinPairs
  split_ifs with h1 h2 <;> simp [Equiv.swap_apply_def] <;>
    first | exact le_of_lt h1 | exact not_lt.1 h1

theorem sort_pairs_preserves_last_sum {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    orderWithinPairs w b 2 + orderWithinPairs w b 3 = b 2 + b 3 := by
  unfold orderWithinPairs
  split_ifs <;> simp [Equiv.swap_apply_def] <;> ring

theorem point_y_error_dim_lt_of_last_max {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) {L Θ : Γ}
    (hN : UniformValuationHypotheses u S L Θ) (hDataZ : UniformFourthPowerBound u S Θ) (hY : DeltaMaximumBounds u S Θ) (hM : ¬ HasNonconstantReduction u S) {b : Fin 4 → F}
    (hb : b ∈ [u, swapPairs3 u]) (hmax : orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b = maxSwappedBound D S.projectedUnitValuation S.δ0 u) (d : S.Dir)
        (h3 : S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 3) = maxCoordValuation S.projectedUnitValuation u) (hz : orderedPairBound D S.projectedUnitValuation u = derivativeFourthPowerValue D S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b))
    (ht : S.projectedUnitValuation (normalizedLogDerivRatio D (orderWithinPairs S.projectedUnitValuation b)) ≤ 1) (c : F) (hc : c = 0 ∨ c = 1 / 7) (hNonzero : mixedQuadraticCorrection D (S.δ d)
        (orderWithinPairs S.projectedUnitValuation b) c ≠ mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) c) :
    size2 (S.projectedUnitValuation (mixedQuadraticCorrection D (S.δ d) (orderWithinPairs S.projectedUnitValuation b) c - mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) c)) <
      size2 (S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b)
               (if S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) then 1 / 7 else 0))) := by
  have hb' : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [swapPairs3, hu.ne]
  have hbs : S.projectedUnitValuation (b 2 + b 3) = S.projectedUnitValuation (u 0 + u 1) := by
    rcases List.mem_cons.1 hb with h | h
    · have h4 := hu.eq
      rw [Fin.sum_univ_four] at h4
      have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination h4
      rw [h, this, Valuation.map_neg]
    · rw [List.mem_singleton.1 h]; simp [swapPairs3]
  have hSupBound7 := sort_pairs_preserves_last_sum S.projectedUnitValuation b
  have hPairSumLt := sorted_first_val_le_second S.projectedUnitValuation b
  have hMaxEqReindexedThree : maxCoordValuation S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b) = S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 3) := (max_val_sorted_candidate S.projectedUnitValuation u b hb).trans h3.symm
  obtain ⟨-, hTwoLtOne2, hFilterBound, hFiltLast⟩ := hN.2.2.2.2.2.1
  have hFiltration4 : LocalRadiusBounds D S.projectedUnitValuation S.δ0 (orderWithinPairs S.projectedUnitValuation b) Θ := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hFilterBound
    · rw [List.mem_singleton.1 h, sort_pairs_exchange_pairs]; exact hFiltLast
  have hLowerBound49 : S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≤ hTripleLeQuadruple D S.projectedUnitValuation S.δ0 (orderWithinPairs S.projectedUnitValuation b) := by
    have := hY.1; rw [← hmax] at this; exact this
  have hUpper46 : derivativeFourthPowerValue D S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b) ≤ S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 := by rw [← hz]; exact hDataZ.1
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have hTwoLt7 : S.projectedUnitValuation 2 < 1 := by have := S.small; simpa using this
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hθ := hN.2.2.1
  have hThetaOrderZero := hN.2.2.2.1
  have hThetaLtOne := hN.2.2.2.2.1
  set a := orderWithinPairs S.projectedUnitValuation b with haDef
  have ha : ∀ i, a i ≠ 0 := fun i => hb' _
  obtain ⟨-, -, hc3, -, -⟩ := hFiltration4 hMaxEqReindexedThree.symm
  have h13 : S.projectedUnitValuation (a 1) ≤ S.projectedUnitValuation (a 3) := by
    rw [← hMaxEqReindexedThree]; exact Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ 1)
  have hBaseTwoEqThree : S.projectedUnitValuation (a 2) = S.projectedUnitValuation (a 3) := by
    have hs : S.projectedUnitValuation (a 2 + a 3) < S.projectedUnitValuation (a 3) := by rw [hSupBound7, hbs, h3]; exact hTwoLtOne2
    have he : a 2 = (a 2 + a 3) - a 3 := by ring
    conv_lhs => rw [he]
    exact Valuation.map_sub_eq_of_lt_right _ hs
  have hBaseThreeOne : S.projectedUnitValuation (3 : F) = 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num]; exact Valuation.map_one_add_of_lt _ hTwoLt7
  have hBaseSevenOne : S.projectedUnitValuation (7 : F) = 1 := by
    rw [show (7 : F) = 1 + 2 * 3 by norm_num]
    apply Valuation.map_one_add_of_lt
    rw [map_mul, hBaseThreeOne, mul_one]; exact hTwoLt7
  have hBaseCLeOne : S.projectedUnitValuation c ≤ 1 := by
    rcases hc with h | h <;> rw [h]
    · simp
    · rw [map_div₀, map_one, hBaseSevenOne, div_one]
  have he : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := hφ
  have hB := point_y_sub_val_le D S.projectedUnitValuation (S.δ d) S.δ0 φ c a (ha 0) (ha 1) (ha 3) hTwoNe2 he hBaseCLeOne ht
  set c' : F := if S.projectedUnitValuation (a 0) < S.projectedUnitValuation (a 1) then 1 / 7 else 1 with hc'
  have hBaseModifiedCLeOne : S.projectedUnitValuation c' ≤ 1 := by
    rw [hc']; split_ifs
    · rw [map_div₀, map_one, hBaseSevenOne, div_one]
    · rw [map_one]
  have hQ : S.projectedUnitValuation (D (normalizedLogDerivRatio D a) / lam D a) ≤ max (S.projectedUnitValuation (quadraticCorrection2 D a c')) (S.projectedUnitValuation (normalizedLogDerivRatio D a)) := by
    have hq : D (normalizedLogDerivRatio D a) / lam D a = quadraticCorrection2 D a c' - normalizedLogDerivRatio D a - c' * normalizedLogDerivRatio D a ^ 2 := by unfold quadraticCorrection2; ring
    rw [hq]
    apply Valuation.map_sub_le _ (Valuation.map_sub_le _ (le_max_left _ _) (le_max_right _ _))
    rw [map_mul, map_pow, pow_two]
    calc S.projectedUnitValuation c' * (S.projectedUnitValuation (normalizedLogDerivRatio D a) * S.projectedUnitValuation (normalizedLogDerivRatio D a)) ≤ 1 * (S.projectedUnitValuation (normalizedLogDerivRatio D a) * 1) :=
          mul_le_mul' hBaseModifiedCLeOne (mul_le_mul' le_rfl ht)
      _ = S.projectedUnitValuation (normalizedLogDerivRatio D a) := by rw [one_mul, mul_one]
      _ ≤ _ := le_max_right _ _

  set c0 : F := if S.projectedUnitValuation (a 0) < S.projectedUnitValuation (a 1) then 1 / 7 else 0 with hc0
  have hThetaSqBound2 : S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≤
      S.projectedUnitValuation (a 0) * S.projectedUnitValuation (a 1) * S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 a c0) ^ 4 / S.projectedUnitValuation (a 3) ^ 2 := by
    have := hLowerBound49; unfold hTripleLeQuadruple at this; rw [hMaxEqReindexedThree, map_mul, map_mul, map_pow] at this; exact this
  have hBaseTwoNeZero : S.projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).2 hTwoNe2
  have hwa : ∀ i, S.projectedUnitValuation (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (ha i)
  have hYNeZero3 : mixedQuadraticCorrection D S.δ0 a c0 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_pow (by norm_num), mul_zero, zero_div] at hThetaSqBound2
    exact mul_ne_zero (pow_ne_zero _ hBaseTwoNeZero) (pow_ne_zero _ hθ) (le_antisymm hThetaSqBound2 zero_le)
  have hwy : S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 a c0) ≠ 0 := (Valuation.ne_zero_iff _).2 hYNeZero3
  have hDimComparison := (le_iff_dim_le_of_order_zero3 (by simp [hBaseTwoNeZero, hθ]) (by simp [hwa, hwy])
    (order_mul_eq_zero2 (order_pow_eq_zero2 (S.real2 _) _) (order_pow_eq_zero2 hThetaOrderZero _))
    (order_div_eq_zero2 (order_mul_eq_zero2 (order_mul_eq_zero2 (S.real2 _) (S.real2 _))
      (order_pow_eq_zero2 (S.real2 _) _)) (order_pow_eq_zero2 (S.real2 _) _))).1 hThetaSqBound2
  rw [dim_mul3 (pow_ne_zero _ hBaseTwoNeZero) (pow_ne_zero _ hθ), dim_pow3 hBaseTwoNeZero,
    dim_pow3 hθ, dim_div3 (by simp [hwa, hwy]) (pow_ne_zero _ (hwa 3)),
    dim_mul3 (by simp [hwa]) (pow_ne_zero _ hwy), dim_mul3 (hwa 0) (hwa 1),
    dim_pow3 hwy, dim_pow3 (hwa 3)] at hDimComparison
  have hDimTwoNeg2 : size2 (S.projectedUnitValuation 2) < 0 := by
    have := (lt_iff_dim_lt_of_order_zero2 hBaseTwoNeZero one_ne_zero (S.real2 _) valuationOrder_one2).1 hTwoLt7
    rwa [dim_one12] at this
  have hDimThetaNeg2 : size2 Θ < 0 := dim_neg_of_valuationOrder_eq_zero_of_lt_one hθ hThetaOrderZero hThetaLtOne
  have hDimZeroLeOne : size2 (S.projectedUnitValuation (a 0)) ≤ size2 (S.projectedUnitValuation (a 1)) :=
    (le_iff_dim_le_of_order_zero3 (hwa 0) (hwa 1) (S.real2 _) (S.real2 _)).1 hPairSumLt
  have hDimOneLeThree : size2 (S.projectedUnitValuation (a 1)) ≤ size2 (S.projectedUnitValuation (a 3)) :=
    (le_iff_dim_le_of_order_zero3 (hwa 1) (hwa 3) (S.real2 _) (S.real2 _)).1 h13
  have hK2 : S.projectedUnitValuation 2 * S.projectedUnitValuation (quadraticCorrection2 D a c') < S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 a c0) := by
    by_cases hZero : quadraticCorrection2 D a c' = 0
    · rw [hZero, map_zero, mul_zero]; exact zero_lt_iff.2 hwy
    have hwz : S.projectedUnitValuation (quadraticCorrection2 D a c') ≠ 0 := (Valuation.ne_zero_iff _).2 hZero
    have hZ' : S.projectedUnitValuation (a 0) * S.projectedUnitValuation (a 1) * S.projectedUnitValuation (a 3) * S.projectedUnitValuation (quadraticCorrection2 D a c') ^ 4 / S.projectedUnitValuation (a 3) ^ 3 ≤
        S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 := by
      have := hUpper46; unfold derivativeFourthPowerValue at this
      rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, hBaseTwoEqThree] at this
      exact this
    have hDimProductComparison := (le_iff_dim_le_of_order_zero3 (by simp [hwa, hwz])
      (mul_ne_zero (pow_ne_zero _ hBaseTwoNeZero) (pow_ne_zero _ hθ))
      (order_div_eq_zero2 (order_mul_eq_zero2 (order_mul_eq_zero2 (order_mul_eq_zero2 (S.real2 _)
        (S.real2 _)) (S.real2 _)) (order_pow_eq_zero2 (S.real2 _) _)) (order_pow_eq_zero2 (S.real2 _) _))
      (order_mul_eq_zero2 (order_pow_eq_zero2 (S.real2 _) _)
        (order_pow_eq_zero2 hThetaOrderZero _))).1 hZ'
    rw [dim_div3 (by simp [hwa, hwz]) (pow_ne_zero _ (hwa 3)),
      dim_mul3 (by simp [hwa]) (pow_ne_zero _ hwz),
      dim_mul3 (by simp [hwa]) (hwa 3), dim_mul3 (hwa 0) (hwa 1),
      dim_pow3 hwz, dim_pow3 (hwa 3),
      dim_mul3 (pow_ne_zero _ hBaseTwoNeZero) (pow_ne_zero _ hθ),
      dim_pow3 hBaseTwoNeZero, dim_pow3 hθ] at hDimProductComparison
    rw [lt_iff_dim_lt_of_order_zero2 (mul_ne_zero hBaseTwoNeZero hwz) hwy (order_mul_eq_zero2 (S.real2 _) (S.real2 _))
      (S.real2 _), dim_mul3 hBaseTwoNeZero hwz]
    push_cast at hDimComparison hDimProductComparison
    nlinarith
  have hK1 : S.projectedUnitValuation 2 * S.projectedUnitValuation (normalizedLogDerivRatio D a) < S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 a c0) := by
    by_cases hTermZero5 : normalizedLogDerivRatio D a = 0
    · rw [hTermZero5, map_zero, mul_zero]; exact zero_lt_iff.2 hwy
    have hwt : S.projectedUnitValuation (normalizedLogDerivRatio D a) ≠ 0 := (Valuation.ne_zero_iff _).2 hTermZero5
    have hDimNonpos2 : size2 (S.projectedUnitValuation (normalizedLogDerivRatio D a)) ≤ 0 := by
      have := (le_iff_dim_le_of_order_zero3 hwt one_ne_zero (S.real2 _) valuationOrder_one2).1 ht
      rwa [dim_one12] at this
    rw [map_mul, map_div₀, map_pow, map_div₀] at hc3
    have hL : size2 (S.projectedUnitValuation (a 0) / S.projectedUnitValuation (a 1) * S.projectedUnitValuation (normalizedLogDerivRatio D a) ^ 7) =
        size2 (S.projectedUnitValuation (a 0)) - size2 (S.projectedUnitValuation (a 1)) + 7 * size2 (S.projectedUnitValuation (normalizedLogDerivRatio D a)) := by
      rw [dim_mul3 (div_ne_zero (hwa 0) (hwa 1)) (pow_ne_zero _ hwt),
        dim_div3 (hwa 0) (hwa 1), dim_pow3 hwt]
      push_cast; ring
    have hRatioTermPowOrderZero : secondaryOrder (S.projectedUnitValuation (a 0) / S.projectedUnitValuation (a 1) * S.projectedUnitValuation (normalizedLogDerivRatio D a) ^ 7) = 0 :=
      order_mul_eq_zero2 (order_div_eq_zero2 (S.real2 _) (S.real2 _)) (order_pow_eq_zero2 (S.real2 _) _)
    have hRatioTermPowNeZero : S.projectedUnitValuation (a 0) / S.projectedUnitValuation (a 1) * S.projectedUnitValuation (normalizedLogDerivRatio D a) ^ 7 ≠ 0 :=
      mul_ne_zero (div_ne_zero (hwa 0) (hwa 1)) (pow_ne_zero _ hwt)
    have hRatioTermDimBound : size2 (S.projectedUnitValuation (a 0)) - size2 (S.projectedUnitValuation (a 1)) + 7 * size2 (S.projectedUnitValuation (normalizedLogDerivRatio D a)) ≤
        7 * size2 (S.projectedUnitValuation 2) + 4 * size2 Θ - 3 * (size2 (S.projectedUnitValuation (a 1)) - size2 (S.projectedUnitValuation (a 3))) ∨
        size2 (S.projectedUnitValuation (a 0)) - size2 (S.projectedUnitValuation (a 1)) + 7 * size2 (S.projectedUnitValuation (normalizedLogDerivRatio D a)) ≤ 7 * size2 Θ := by
      rcases le_max_iff.1 hc3 with h | h
      · left
        have hx : S.projectedUnitValuation (a 1) / S.projectedUnitValuation (a 3) ≠ 0 := div_ne_zero (hwa 1) (hwa 3)
        have hr : S.projectedUnitValuation 2 ^ 7 * Θ ^ 4 / (S.projectedUnitValuation (a 1) / S.projectedUnitValuation (a 3)) ^ 3 ≠ 0 :=
          div_ne_zero (mul_ne_zero (pow_ne_zero _ hBaseTwoNeZero) (pow_ne_zero _ hθ)) (pow_ne_zero _ hx)
        have hg := (le_iff_dim_le_of_order_zero3 hRatioTermPowNeZero hr hRatioTermPowOrderZero (order_div_eq_zero2 (order_mul_eq_zero2
          (order_pow_eq_zero2 (S.real2 _) _) (order_pow_eq_zero2 hThetaOrderZero _))
          (order_pow_eq_zero2 (order_div_eq_zero2 (S.real2 _) (S.real2 _)) _))).1 h
        rw [hL, dim_div3 (mul_ne_zero (pow_ne_zero _ hBaseTwoNeZero) (pow_ne_zero _ hθ))
          (pow_ne_zero _ hx), dim_mul3 (pow_ne_zero _ hBaseTwoNeZero) (pow_ne_zero _ hθ),
          dim_pow3 hBaseTwoNeZero, dim_pow3 hθ, dim_pow3 hx,
          dim_div3 (hwa 1) (hwa 3)] at hg
        push_cast at hg
        linarith
      · right
        have hg := (le_iff_dim_le_of_order_zero3 hRatioTermPowNeZero (pow_ne_zero _ hθ) hRatioTermPowOrderZero (order_pow_eq_zero2 hThetaOrderZero _)).1 h
        rw [hL, dim_pow3 hθ] at hg
        push_cast at hg
        linarith
    rw [lt_iff_dim_lt_of_order_zero2 (mul_ne_zero hBaseTwoNeZero hwt) hwy (order_mul_eq_zero2 (S.real2 _) (S.real2 _))
      (S.real2 _), dim_mul3 hBaseTwoNeZero hwt]
    push_cast at hDimComparison
    rcases hRatioTermDimBound with h | h <;> nlinarith
  have hlt : ∀ x, x ≤ max (S.projectedUnitValuation (quadraticCorrection2 D a c')) (S.projectedUnitValuation (normalizedLogDerivRatio D a)) →
      S.projectedUnitValuation 2 * x < S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 a c0) := fun x hx => by
    rcases le_max_iff.1 hx with h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hK2
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hK1
  have hdiff := lt_of_le_of_lt hB (hlt _ (max_le (le_max_right _ _) hQ))
  exact dim_lt_of_lt_of_order_eq2 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 hNonzero)) hwy
    (by rw [S.real2, S.real2]) hdiff

theorem candidate_entries_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) {b : Fin 4 → F} (hb : b ∈ [u, swapPairs3 u]) :
    ∀ j, b j ≠ 0 := by
  rcases List.mem_cons.1 hb with h | h
  · rw [h]; exact hu.ne
  · rw [List.mem_singleton.1 h]
    intro j
    fin_cases j <;> simp [swapPairs3, hu.ne]

theorem weighted_y_val_eq_of_small_error {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) {L Θ : Γ}
    (hN : UniformValuationHypotheses u S L Θ) (hDataZ : UniformFourthPowerBound u S Θ) (hY : DeltaMaximumBounds u S Θ) (hM : ¬ HasNonconstantReduction u S) {b : Fin 4 → F}
    (hb : b ∈ [u, swapPairs3 u]) (hmax : orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b = maxSwappedBound D S.projectedUnitValuation S.δ0 u) (d : S.Dir)
        (h3 : S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 3) = maxCoordValuation S.projectedUnitValuation u) (hz : orderedPairBound D S.projectedUnitValuation u = derivativeFourthPowerValue D S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b))
    (hs : orderWithinPairs (S.w d) b = orderWithinPairs S.projectedUnitValuation b)
        (hc : (S.w d (orderWithinPairs S.projectedUnitValuation b 0) < S.w d (orderWithinPairs S.projectedUnitValuation b 1) ↔ S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b
        1)))
    (ht : S.projectedUnitValuation (normalizedLogDerivRatio D (orderWithinPairs S.projectedUnitValuation b)) ≤ 1) :
    S.w d (orderWithinPairs (S.w d) b 0 * orderWithinPairs (S.w d) b 1 * mixedQuadraticCorrection D (S.δ d) (orderWithinPairs (S.w d) b)
      (if S.w d (orderWithinPairs (S.w d) b 0) < S.w d (orderWithinPairs (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (orderWithinPairs S.projectedUnitValuation b 0 * orderWithinPairs S.projectedUnitValuation b 1 * mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b)
      (if S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) then 1 / 7 else 0) ^ 4) := by
  have hB : ∀ j, orderWithinPairs S.projectedUnitValuation b j ≠ 0 := fun j => by unfold orderWithinPairs; exact candidate_entries_ne_zero hu hb _
  rw [hs]
  have hif : (if S.w d (orderWithinPairs S.projectedUnitValuation b 0) < S.w d (orderWithinPairs S.projectedUnitValuation b 1) then (1 / 7 : F) else 0) =
      (if S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) then (1 / 7 : F) else 0) := by
    exact if_congr hc rfl rfl
  rw [hif]
  have hc' : (if S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) then (1 / 7 : F) else 0) = 0 ∨
      (if S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) then (1 / 7 : F) else 0) = 1 / 7 := by
    split_ifs <;> simp
  by_cases hPointYEq : mixedQuadraticCorrection D (S.δ d) (orderWithinPairs S.projectedUnitValuation b)
      (if S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) then (1 / 7 : F) else 0) =
      mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) (if S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) then (1 / 7 : F) else 0)
  · rw [hPointYEq]
  have hD := point_y_error_dim_lt_of_last_max hu S hN hDataZ hY hM hb hmax d h3 hz ht _ hc' hPointYEq
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hPointYNe : mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b)
      (if S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) then (1 / 7 : F) else 0) ≠ 0 := by
    intro h0
    have h1 := hY.1
    rw [← hmax] at h1
    unfold orderedDeltaFourthPowerValue hTripleLeQuadruple at h1
    rw [h0] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, map_zero,
      zero_div] at h1
    have h2 : S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hTwoNe2)) (pow_ne_zero _ hN.2.2.1)
    exact h2 (le_antisymm h1 zero_le)
  exact mul_fourth_val_eq_of_dim_sub_lt S d _ _ _ (mul_ne_zero (hB 0) (hB 1)) hPointYNe hD

theorem dim_mul_of_ne_zero {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a * b) = size2 a + size2 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold size2
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem dim_pow_of_ne_zero2 {a : Γ} (ha : a ≠ 0) (n : ℕ) : size2 (a ^ n) = n * size2 a := by
  induction n with
  | zero => simp [dim_one12]
  | succ n ih =>
    rw [pow_succ, dim_mul_of_ne_zero (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem dim_div_of_ne_zero {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a / b) = size2 a - size2 b := by
  have h := dim_mul_of_ne_zero (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem dim_le_of_le6 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : size2 a ≤ size2 b := by
  by_contra h'
  exact absurd h (not_le.2 (lt_of_dim_lt2 ha (not_le.1 h')))

theorem sorted_candidate_ne_zero {F : Type} [Field F] (w : Valuation F Γ) {u b : Fin 4 → F}
    (hu : ∀ i, u i ≠ 0) (hb : b ∈ [u, swapPairs3 u]) (i : Fin 4) : orderWithinPairs w b i ≠ 0 := by
  have hb' : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [swapPairs3, hu]
  unfold orderWithinPairs
  simp only [Function.comp_apply]
  exact hb' _

theorem sort_pairs_first_le_second {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (orderWithinPairs w b 0) ≤ w (orderWithinPairs w b 1) := by
  unfold orderWithinPairs
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h3 : w (b 3) < w (b 2) <;>
    simp [h1, h3, Equiv.swap_apply_def]
  all_goals first | exact le_of_lt h1 | exact not_lt.1 h1

theorem val_seven_eq_one_of_two_lt_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) : w 7 = 1 := by
  have h3 : w 3 = 1 := by
    have h : (3 : F) = 1 + 2 := by norm_num
    rw [h]; exact Valuation.map_one_add_of_lt w h2
  have hSixLtOne : w 6 < 1 := by
    have h : (6 : F) = 2 * 3 := by norm_num
    rw [h, map_mul, h3, mul_one]; exact h2
  have h : (7 : F) = 1 + 6 := by norm_num
  rw [h]; exact Valuation.map_one_add_of_lt w hSixLtOne


theorem weighted_y_val_eq_of_last_max {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) {L Θ : Γ}
    (hN : UniformValuationHypotheses u S L Θ) (hDataZ : UniformFourthPowerBound u S Θ) (hY : DeltaMaximumBounds u S Θ) (hM : ¬ HasNonconstantReduction u S) {b : Fin 4 → F}
    (hb : b ∈ [u, swapPairs3 u]) (hmax : orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b = maxSwappedBound D S.projectedUnitValuation S.δ0 u) (d : S.Dir)
        (h3 : S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 3) = maxCoordValuation S.projectedUnitValuation u) (hz : orderedPairBound D S.projectedUnitValuation u = derivativeFourthPowerValue D S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b))
    (hs : orderWithinPairs (S.w d) b = orderWithinPairs S.projectedUnitValuation b)
        (hc : ¬ (S.w d (orderWithinPairs S.projectedUnitValuation b 0) < S.w d (orderWithinPairs S.projectedUnitValuation b 1) ↔ S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation
        b 1))) :
    S.w d (orderWithinPairs (S.w d) b 0 * orderWithinPairs (S.w d) b 1 * mixedQuadraticCorrection D (S.δ d) (orderWithinPairs (S.w d) b)
      (if S.w d (orderWithinPairs (S.w d) b 0) < S.w d (orderWithinPairs (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (orderWithinPairs S.projectedUnitValuation b 0 * orderWithinPairs S.projectedUnitValuation b 1 * mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b)
      (if S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) then 1 / 7 else 0) ^ 4) := by
  have hNonzero : ∀ i, orderWithinPairs S.projectedUnitValuation b i ≠ 0 := sorted_candidate_ne_zero S.projectedUnitValuation hu.ne hb
  have hWitness : ∀ i, S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hNonzero i)
  have hReindexSpec := sort_pairs_first_le_second S.projectedUnitValuation b
  have hVal01_3 : S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) = S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) := by
    by_contra h
    have hlt := lt_of_le_of_ne hReindexSpec h
    have hScaledSymbolDiffLt : S.w d (orderWithinPairs S.projectedUnitValuation b 0) < S.w d (orderWithinPairs S.projectedUnitValuation b 1) := by
      apply lt_of_dim_lt2 ((Valuation.ne_zero_iff _).2 (hNonzero 1))
      rw [S.size, S.size]
      exact dim_lt_of_lt_of_order_eq2 (hWitness 0) (hWitness 1) (by rw [S.real2, S.real2]) hlt
    exact hc ⟨fun _ => hlt, fun _ => hScaledSymbolDiffLt⟩
  have hNotFirstLt : ¬ S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) := by rw [hVal01_3]; exact lt_irrefl _
  have hScaledSymbolDiffLt : S.w d (orderWithinPairs S.projectedUnitValuation b 0) < S.w d (orderWithinPairs S.projectedUnitValuation b 1) := by
    by_contra h
    exact hc ⟨fun h' => absurd h' h, fun h' => absurd h' hNotFirstLt⟩
  rw [hs, ite_eq_left hScaledSymbolDiffLt, ite_eq_right hNotFirstLt]
  have hnA : maxCoordValuation S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b) = maxCoordValuation S.projectedUnitValuation u := max_val_sorted_candidate S.projectedUnitValuation u b hb
  have hReindexedThreeEqMax : S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 3) = maxCoordValuation S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b) := by rw [hnA]; exact h3
  have hFiltration4 : LocalRadiusBounds D S.projectedUnitValuation S.δ0 (orderWithinPairs S.projectedUnitValuation b) Θ := by
    have hNPart := hN.2.2.2.2.2.1
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hNPart.2.2.1
    · rw [List.mem_singleton.1 h, sort_pairs_exchange_pairs]; exact hNPart.2.2.2
  obtain ⟨hc1, -, hc3, hFiltrationFourth, -⟩ := hFiltration4 hReindexedThreeEqMax
  have hThetaProductLower : S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≤
      S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0 * orderWithinPairs S.projectedUnitValuation b 1 * mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) 0 ^ 4) /
        maxCoordValuation S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b) ^ 2 := by
    have h := hY.1
    rw [← hmax] at h
    unfold orderedDeltaFourthPowerValue hTripleLeQuadruple at h
    rwa [ite_eq_right hNotFirstLt] at h
  have h2 : S.projectedUnitValuation 2 < 1 := by
    have h := S.small
    simpa using h
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hTwoValNe4 : S.projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).2 hTwoNe2
  have hΘ : Θ ≠ 0 := hN.2.2.1
  have h7 : S.projectedUnitValuation 7 = 1 := val_seven_eq_one_of_two_lt_one S.projectedUnitValuation h2
  have hPointYNe : mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) 0 ≠ 0 := by
    intro h0
    have hFirstMax2 : S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0 * orderWithinPairs S.projectedUnitValuation b 1 * mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) 0 ^ 4) /
        maxCoordValuation S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b) ^ 2 = 0 := by
      rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div]
    rw [hFirstMax2] at hThetaProductLower
    exact mul_ne_zero (pow_ne_zero _ hTwoValNe4) (pow_ne_zero _ hΘ) (le_antisymm hThetaProductLower zero_le)
  have hNormalizedValNeZero : S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) 0) ≠ 0 := (Valuation.ne_zero_iff _).2 hPointYNe
  have hr1 : S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0 / orderWithinPairs S.projectedUnitValuation b 1) = 1 := by rw [map_div₀, hVal01_3, div_self (hWitness 1)]
  have hx0 : S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1 / orderWithinPairs S.projectedUnitValuation b 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hNonzero 1) (hNonzero 3))
  have hDimTwoNeg3 : size2 (S.projectedUnitValuation 2) < 0 := by
    have h := dim_lt_of_lt_of_order_eq2 hTwoValNe4 one_ne_zero (by rw [S.real2, valuationOrder_one2]) h2
    rwa [dim_one12] at h
  have hDimThetaNeg : size2 Θ < 0 := dim_neg_of_valuationOrder_eq_zero_of_lt_one hΘ hN.2.2.2.1 hN.2.2.2.2.1
  have hDimThetaLeRatio : size2 Θ ≤ size2 (S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1 / orderWithinPairs S.projectedUnitValuation b 3)) := dim_le_of_le6 hΘ hc1
  have hDimRatioOneThree : size2 (S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1 / orderWithinPairs S.projectedUnitValuation b 3)) =
      size2 (S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1)) - size2 (S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 3)) := by
    rw [map_div₀, dim_div_of_ne_zero (hWitness 1) (hWitness 3)]
  have TorsionCriterion : size2 (S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1)) ≤ size2 (S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 3)) := by
    apply dim_le_of_le6 (hWitness 1)
    rw [hReindexedThreeEqMax]
    exact Finset.le_sup (f := fun i => S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b i)) (Finset.mem_univ 1)
  have hDimNormalizedEq : size2 (S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0)) = size2 (S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1)) := by rw [hVal01_3]
  have hDimThetaProductLe2 : 4 * size2 (S.projectedUnitValuation 2) + 2 * size2 Θ ≤ size2 (S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0)) + size2 (S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1)) +
      4 * size2 (S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) 0)) - 2 * size2 (S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 3)) := by
    rw [← hReindexedThreeEqMax, map_mul, map_mul, map_pow] at hThetaProductLower
    have L := dim_le_of_le6 (mul_ne_zero (pow_ne_zero 4 hTwoValNe4) (pow_ne_zero 2 hΘ)) hThetaProductLower
    rw [dim_mul_of_ne_zero (pow_ne_zero 4 hTwoValNe4) (pow_ne_zero 2 hΘ), dim_pow_of_ne_zero2 hTwoValNe4,
      dim_pow_of_ne_zero2 hΘ, dim_div_of_ne_zero (mul_ne_zero (mul_ne_zero (hWitness 0) (hWitness 1))
      (pow_ne_zero 4 hNormalizedValNeZero)) (pow_ne_zero 2 (hWitness 3)), dim_mul_of_ne_zero (mul_ne_zero (hWitness 0) (hWitness 1))
      (pow_ne_zero 4 hNormalizedValNeZero), dim_mul_of_ne_zero (hWitness 0) (hWitness 1), dim_pow_of_ne_zero2 hNormalizedValNeZero,
      dim_pow_of_ne_zero2 (hWitness 3)] at L
    push_cast at L
    linarith
  rw [map_mul, hr1, one_mul, map_pow] at hc3
  rw [map_mul, map_pow, hr1, one_pow, one_mul, map_pow] at hFiltrationFourth
  have Lt : normalizedLogDerivRatio D (orderWithinPairs S.projectedUnitValuation b) ≠ 0 →
      2 * size2 (S.projectedUnitValuation (normalizedLogDerivRatio D (orderWithinPairs S.projectedUnitValuation b))) + size2 (S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1 / orderWithinPairs S.projectedUnitValuation b 3)) < size2 Θ ∧
      size2 (S.projectedUnitValuation (normalizedLogDerivRatio D (orderWithinPairs S.projectedUnitValuation b))) < 0 := by
    intro hT
    have hT' : S.projectedUnitValuation (normalizedLogDerivRatio D (orderWithinPairs S.projectedUnitValuation b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hT
    rcases le_max_iff.1 hc3 with h | h
    · have L := dim_le_of_le6 (pow_ne_zero 7 hT') h
      rw [dim_pow_of_ne_zero2 hT', dim_div_of_ne_zero (mul_ne_zero (pow_ne_zero _ hTwoValNe4)
        (pow_ne_zero _ hΘ)) (pow_ne_zero _ hx0), dim_mul_of_ne_zero (pow_ne_zero _ hTwoValNe4)
        (pow_ne_zero _ hΘ), dim_pow_of_ne_zero2 hTwoValNe4, dim_pow_of_ne_zero2 hΘ,
        dim_pow_of_ne_zero2 hx0] at L
      push_cast at L
      constructor <;> linarith
    · have L := dim_le_of_le6 (pow_ne_zero 7 hT') h
      rw [dim_pow_of_ne_zero2 hT', dim_pow_of_ne_zero2 hΘ] at L
      push_cast at L
      constructor <;> linarith
  have ht : S.projectedUnitValuation (normalizedLogDerivRatio D (orderWithinPairs S.projectedUnitValuation b)) ≤ 1 := by
    by_cases hT : normalizedLogDerivRatio D (orderWithinPairs S.projectedUnitValuation b) = 0
    · rw [hT, map_zero]; exact zero_le
    apply le_of_lt
    apply lt_of_dim_lt2 one_ne_zero
    rw [dim_one12]
    exact (Lt hT).2
  have hX2 : S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) (1 / 7) - mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) 0) <
      S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) 0) := by
    have he : mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) (1 / 7) - mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) 0 =
        2 / 7 * (normalizedLogDerivRatio D (orderWithinPairs S.projectedUnitValuation b) * normalizedHalfSymbol D S.δ0 (orderWithinPairs S.projectedUnitValuation b)) := by
      unfold mixedQuadraticCorrection; ring
    rw [he]
    by_cases hT : normalizedLogDerivRatio D (orderWithinPairs S.projectedUnitValuation b) = 0
    · rw [hT, zero_mul, mul_zero, map_zero]; exact zero_lt_iff.2 hNormalizedValNeZero
    by_cases hIndexJ : normalizedHalfSymbol D S.δ0 (orderWithinPairs S.projectedUnitValuation b) = 0
    · rw [hIndexJ, mul_zero, mul_zero, map_zero]; exact zero_lt_iff.2 hNormalizedValNeZero
    have hT' : S.projectedUnitValuation (normalizedLogDerivRatio D (orderWithinPairs S.projectedUnitValuation b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hT
    have hJ' : S.projectedUnitValuation (normalizedHalfSymbol D S.δ0 (orderWithinPairs S.projectedUnitValuation b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hIndexJ
    have hAuxDimNonpos : size2 (S.projectedUnitValuation (normalizedHalfSymbol D S.δ0 (orderWithinPairs S.projectedUnitValuation b))) ≤ 0 := by
      rcases le_max_iff.1 hFiltrationFourth with h | h
      · have L := dim_le_of_le6 (pow_ne_zero 14 hJ') h
        rw [dim_pow_of_ne_zero2 hJ', dim_pow_of_ne_zero2 hTwoValNe4] at L
        push_cast at L
        linarith
      · have L := dim_le_of_le6 (pow_ne_zero 14 hJ') h
        rw [dim_pow_of_ne_zero2 hJ', dim_one12] at L
        push_cast at L
        linarith
    have hLtAux := (Lt hT).1
    apply lt_of_dim_lt2 hNormalizedValNeZero
    rw [map_mul, map_div₀, h7, div_one, map_mul, dim_mul_of_ne_zero hTwoValNe4 (mul_ne_zero hT' hJ'),
      dim_mul_of_ne_zero hT' hJ']
    linarith
  have hD := fun hPointYEq => point_y_error_dim_lt_of_last_max hu S hN hDataZ hY hM hb hmax d h3 hz ht (1 / 7) (Or.inr rfl) hPointYEq
  rw [ite_eq_right hNotFirstLt] at hD
  have hX1 : S.projectedUnitValuation (mixedQuadraticCorrection D (S.δ d) (orderWithinPairs S.projectedUnitValuation b) (1 / 7) - mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) (1 / 7)) <
      S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) 0) := by
    by_cases hPointYEq : mixedQuadraticCorrection D (S.δ d) (orderWithinPairs S.projectedUnitValuation b) (1 / 7) = mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) (1 / 7)
    · rw [hPointYEq, sub_self, map_zero]; exact zero_lt_iff.2 hNormalizedValNeZero
    · exact lt_of_dim_lt2 hNormalizedValNeZero (hD hPointYEq)
  by_cases hDiffZero2 : mixedQuadraticCorrection D (S.δ d) (orderWithinPairs S.projectedUnitValuation b) (1 / 7) - mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) 0 = 0
  · rw [sub_eq_zero.1 hDiffZero2]
  have hsum : mixedQuadraticCorrection D (S.δ d) (orderWithinPairs S.projectedUnitValuation b) (1 / 7) - mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) 0 =
      (mixedQuadraticCorrection D (S.δ d) (orderWithinPairs S.projectedUnitValuation b) (1 / 7) - mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) (1 / 7)) +
      (mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) (1 / 7) - mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) 0) := by ring
  have hlt : S.projectedUnitValuation (mixedQuadraticCorrection D (S.δ d) (orderWithinPairs S.projectedUnitValuation b) (1 / 7) - mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) 0) <
      S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) 0) := by
    rw [hsum]
    exact Valuation.map_add_lt _ hX1 hX2
  exact mul_fourth_val_eq_of_dim_sub_lt S d _ _ _ (mul_ne_zero (hNonzero 0) (hNonzero 1)) hPointYNe
    (dim_lt_of_lt_of_order_eq2 ((Valuation.ne_zero_iff _).2 hDiffZero2) hNormalizedValNeZero (by rw [S.real2, S.real2]) hlt)

theorem dim_mul_nonzero {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a * b) = size2 a + size2 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold size2
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem dim_inv_nonzero {a : Γ} (ha : a ≠ 0) : size2 a⁻¹ = -size2 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  unfold size2
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem dim_div_nonzero2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a / b) = size2 a - size2 b := by
  rw [div_eq_mul_inv, dim_mul_nonzero ha (inv_ne_zero hb), dim_inv_nonzero hb, sub_eq_add_neg]

theorem dim_pow_nonzero2 {a : Γ} (ha : a ≠ 0) (n : ℕ) : size2 (a ^ n) = n * size2 a := by
  induction n with
  | zero => simp [dim_one12]
  | succ n ih =>
    rw [pow_succ, dim_mul_nonzero (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem dim_mono_of_ne_zero2 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : size2 a ≤ size2 b := by
  have hb : b ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 ha) h).ne'
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold size2
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨h, -⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem lam_tau_deriv_swap_first {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) (hl : lam D a ≠ 0)
    (ht : 1 + normalizedLogDerivRatio D a ≠ 0) :
    lam D (a ∘ swap (0 : Fin 4) 1) = lam D a * (1 + normalizedLogDerivRatio D a) ∧
    normalizedLogDerivRatio D (a ∘ swap (0 : Fin 4) 1) = -normalizedLogDerivRatio D a / (1 + normalizedLogDerivRatio D a) ∧
    D (normalizedLogDerivRatio D (a ∘ swap (0 : Fin 4) 1)) = -D (normalizedLogDerivRatio D a) / (1 + normalizedLogDerivRatio D a) ^ 2 := by
  have hDerivSecondRatio : D (a 1 / a 3) = lam D a * (a 1 / a 3) := by
    simp only [lam, logDeriv2]; field_simp
  have hDerivFirstRatio : D (a 0 / a 1) = normalizedLogDerivRatio D a * lam D a * (a 0 / a 1) := by
    simp only [normalizedLogDerivRatio, logDeriv2]; field_simp
  have e1 : (a ∘ swap (0 : Fin 4) 1) 1 / (a ∘ swap (0 : Fin 4) 1) 3 = a 0 / a 1 * (a 1 / a 3) := by
    simp [swap_apply_of_ne_of_ne]; field_simp
  have e0 : (a ∘ swap (0 : Fin 4) 1) 0 / (a ∘ swap (0 : Fin 4) 1) 1 = (a 0 / a 1)⁻¹ := by
    simp
  have hl' : lam D (a ∘ swap (0 : Fin 4) 1) = lam D a * (1 + normalizedLogDerivRatio D a) := by
    rw [show lam D (a ∘ swap (0 : Fin 4) 1) = D ((a ∘ swap (0 : Fin 4) 1) 1 /
      (a ∘ swap (0 : Fin 4) 1) 3) / ((a ∘ swap (0 : Fin 4) 1) 1 / (a ∘ swap (0 : Fin 4) 1) 3)
      from rfl, e1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDerivSecondRatio, hDerivFirstRatio]
    field_simp
  have ht' : normalizedLogDerivRatio D (a ∘ swap (0 : Fin 4) 1) = -normalizedLogDerivRatio D a / (1 + normalizedLogDerivRatio D a) := by
    rw [show normalizedLogDerivRatio D (a ∘ swap (0 : Fin 4) 1) = D ((a ∘ swap (0 : Fin 4) 1) 0 /
      (a ∘ swap (0 : Fin 4) 1) 1) / ((a ∘ swap (0 : Fin 4) 1) 0 / (a ∘ swap (0 : Fin 4) 1) 1) /
      lam D (a ∘ swap (0 : Fin 4) 1) from rfl, e0, hl', Derivation.leibniz_inv, smul_eq_mul, hDerivFirstRatio]
    field_simp
  refine ⟨hl', ht', ?_⟩
  rw [ht', neg_div, map_neg, Derivation.leibniz_div, map_add, Derivation.map_one_eq_zero,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem point_y_error_le_of_lam_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hε : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (c : Fin 4 → F) (h0 : c 0 ≠ 0)
    (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) (hl : lam D c ≠ 0) (h2 : (2 : F) ≠ 0) (k : F) (hk : w k ≤ 1)
    (ht : w (normalizedLogDerivRatio D c) ≤ 1) :
    w (mixedQuadraticCorrection D δ' c k - mixedQuadraticCorrection D δ c k) ≤ w 2 * max (w (normalizedLogDerivRatio D c)) (w (D (normalizedLogDerivRatio D c) / lam D c)) := by
  obtain ⟨e, he, hb⟩ : ∃ e : F → F, (∀ y, δ' y = δ y + φ * D y + e y) ∧
      ∀ y, w (e y) ≤ w 2 * w y :=
    ⟨fun y => δ' y - δ y - φ * D y, fun y => by ring, hε⟩
  have hDerivSecondRatio : D (c 1 / c 3) = lam D c * (c 1 / c 3) := by
    simp only [lam, logDeriv2]; field_simp
  have hDerivFirstRatio : D (c 0 / c 1) = normalizedLogDerivRatio D c * lam D c * (c 0 / c 1) := by
    simp only [normalizedLogDerivRatio, logDeriv2]; field_simp
  have hg : c 0 / c 1 ≠ 0 := div_ne_zero h0 h1
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have key : mixedQuadraticCorrection D δ' c k - mixedQuadraticCorrection D δ c k = e (normalizedLogDerivRatio D c) - e (c 1 / c 3) / (c 1 / c 3) *
      (D (normalizedLogDerivRatio D c) / lam D c) + k * normalizedLogDerivRatio D c * (e (c 0 / c 1) / (c 0 / c 1) -
      e (c 1 / c 3) / (c 1 / c 3) * normalizedLogDerivRatio D c) := by
    simp only [mixedQuadraticCorrection, normalizedHalfSymbol, halfSymbol, symbol, he, hDerivSecondRatio, hDerivFirstRatio]
    field_simp
    ring
  rw [key]
  have hErrorOneThreeLeTwo : w (e (c 1 / c 3) / (c 1 / c 3)) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hh))]; exact hb _
  have hErrorZeroOneLeTwo : w (e (c 0 / c 1) / (c 0 / c 1)) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg))]; exact hb _
  have hT : w 2 * w (normalizedLogDerivRatio D c) ≤ w 2 * max (w (normalizedLogDerivRatio D c)) (w (D (normalizedLogDerivRatio D c) / lam D c)) :=
    mul_le_mul' le_rfl (le_max_left _ _)
  apply Valuation.map_add_le
  · apply Valuation.map_sub_le
    · exact (hb _).trans hT
    · rw [map_mul]; exact mul_le_mul' hErrorOneThreeLeTwo (le_max_right _ _)
  · rw [map_mul, map_mul]
    have hs : w (e (c 0 / c 1) / (c 0 / c 1) - e (c 1 / c 3) / (c 1 / c 3) * normalizedLogDerivRatio D c) ≤ w 2 :=
      Valuation.map_sub_le _ hErrorZeroOneLeTwo (by
        rw [map_mul]; exact (mul_le_mul' hErrorOneThreeLeTwo ht).trans (le_of_eq (mul_one _)))
    calc w k * w (normalizedLogDerivRatio D c) * w (e (c 0 / c 1) / (c 0 / c 1) - e (c 1 / c 3) / (c 1 / c 3) * normalizedLogDerivRatio D c)
        ≤ 1 * w (normalizedLogDerivRatio D c) * w 2 := mul_le_mul' (mul_le_mul' hk le_rfl) hs
      _ = w 2 * w (normalizedLogDerivRatio D c) := by rw [one_mul, mul_comm]
      _ ≤ _ := hT

theorem point_y_swap_first_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ) (a : Fin 4 → F) (h0 : a 0 ≠ 0)
    (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) (hl : lam D a ≠ 0) (h2 : (2 : F) ≠ 0) (hTwoLt7 : w 2 < 1)
    (hSeven3 : w 7 = 1) (hT : w (normalizedLogDerivRatio D a) < 1) (hIndexJ : w (normalizedHalfSymbol D δ a) ≤ 1) :
    w (mixedQuadraticCorrection D δ (a ∘ swap (0 : Fin 4) 1) (1 / 7) + mixedQuadraticCorrection D δ a 0) ≤
      max (w (mixedQuadraticCorrection D δ a 0) * w (normalizedLogDerivRatio D a)) (w 2 * max (w (normalizedLogDerivRatio D a)) (w (D (normalizedLogDerivRatio D a) / lam D a))) := by
  have hX1 : w (1 + normalizedLogDerivRatio D a) = 1 := Valuation.map_one_add_of_lt _ hT
  have hNe85 : 1 + normalizedLogDerivRatio D a ≠ 0 := by intro h; rw [h, map_zero] at hX1; exact zero_ne_one hX1
  obtain ⟨hl', ht', hD'⟩ := lam_tau_deriv_swap_first D a h0 h1 h3 hl hNe85
  have h7 : (7 : F) ≠ 0 := by intro h; rw [h, map_zero] at hSeven3; exact zero_ne_one hSeven3
  have hg : a 0 / a 1 ≠ 0 := div_ne_zero h0 h1
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero h1 h3
  have hDerivSecondRatio : D (a 1 / a 3) = lam D a * (a 1 / a 3) := by simp only [lam, logDeriv2]; field_simp
  have hDerivFirstRatio : D (a 0 / a 1) = normalizedLogDerivRatio D a * lam D a * (a 0 / a 1) := by
    simp only [normalizedLogDerivRatio, logDeriv2]; field_simp
  have hAddVal := hδ.add
  have hmul := hδ.mul
  simp only [Nat.cast_ofNat] at hAddVal hmul
  have hDeltaZero5 : δ 0 = 0 := by
    have h' := hAddVal 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h'
    have h'' : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff _).1 (le_antisymm h' zero_le)
    linear_combination -h''
  have hδ1 : w (δ 1) ≤ w 2 := by
    have h' := hmul 1 1
    simp only [mul_one, one_mul, map_one] at h'
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h'
  obtain ⟨e1, he1, hb1⟩ : ∃ e1, δ (-normalizedLogDerivRatio D a / (1 + normalizedLogDerivRatio D a)) =
      e1 - δ (normalizedLogDerivRatio D a) / (1 + normalizedLogDerivRatio D a) ^ 2 ∧ w e1 ≤ w 2 * w (normalizedLogDerivRatio D a) := by
    have hwy : w (-normalizedLogDerivRatio D a / (1 + normalizedLogDerivRatio D a)) = w (normalizedLogDerivRatio D a) := by
      rw [map_div₀, Valuation.map_neg, hX1, div_one]
    have hNegTermDivCancel : -normalizedLogDerivRatio D a / (1 + normalizedLogDerivRatio D a) * (1 + normalizedLogDerivRatio D a) = -normalizedLogDerivRatio D a := by field_simp
    have m1 := hmul (-normalizedLogDerivRatio D a / (1 + normalizedLogDerivRatio D a)) (1 + normalizedLogDerivRatio D a)
    have a1 := hAddVal (normalizedLogDerivRatio D a) (-normalizedLogDerivRatio D a)
    have a2 := hAddVal 1 (normalizedLogDerivRatio D a)
    rw [hNegTermDivCancel, hwy, hX1, mul_one] at m1
    rw [add_neg_cancel, hDeltaZero5, Valuation.map_neg, max_self] at a1
    rw [map_one, max_eq_left hT.le, mul_one] at a2
    refine ⟨δ (-normalizedLogDerivRatio D a / (1 + normalizedLogDerivRatio D a)) + δ (normalizedLogDerivRatio D a) / (1 + normalizedLogDerivRatio D a) ^ 2, by ring, ?_⟩
    generalize δ (-normalizedLogDerivRatio D a / (1 + normalizedLogDerivRatio D a)) = dTerm at m1 ⊢
    generalize δ (-normalizedLogDerivRatio D a) = dNegTerm at m1 a1 ⊢
    generalize δ (1 + normalizedLogDerivRatio D a) = dSum at m1 a2 ⊢
    generalize δ (normalizedLogDerivRatio D a) = dX at a1 a2 ⊢
    generalize δ 1 = d1 at a2 hδ1 ⊢
    have key : dTerm + dX / (1 + normalizedLogDerivRatio D a) ^ 2 = -((0 - dX - dNegTerm) + -normalizedLogDerivRatio D a / (1 + normalizedLogDerivRatio D a) * d1 +
        -normalizedLogDerivRatio D a / (1 + normalizedLogDerivRatio D a) * (dSum - d1 - dX) + (dNegTerm - -normalizedLogDerivRatio D a / (1 + normalizedLogDerivRatio D a) * dSum -
        (1 + normalizedLogDerivRatio D a) * dTerm)) / (1 + normalizedLogDerivRatio D a) := by
      field_simp; ring
    rw [key, map_div₀, hX1, div_one, Valuation.map_neg]
    have hB : w 2 * w (normalizedLogDerivRatio D a) = w (normalizedLogDerivRatio D a) * w 2 := mul_comm _ _
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · exact a1
    · rw [map_mul, hwy, hB]; exact mul_le_mul' le_rfl hδ1
    · rw [map_mul, hwy, hB]; exact mul_le_mul' le_rfl a2
    · exact m1
  obtain ⟨e2, hDeltaProduct, hb2⟩ : ∃ e2, δ (a 0 / a 1 * (a 1 / a 3)) = (e2 + δ (a 0 / a 1) / (a 0 / a 1) +
      δ (a 1 / a 3) / (a 1 / a 3)) * (a 0 / a 1 * (a 1 / a 3)) ∧ w e2 ≤ w 2 := by
    have m := hmul (a 0 / a 1) (a 1 / a 3)
    refine ⟨(δ (a 0 / a 1 * (a 1 / a 3)) - a 0 / a 1 * δ (a 1 / a 3) -
      a 1 / a 3 * δ (a 0 / a 1)) / (a 0 / a 1 * (a 1 / a 3)), by field_simp; ring, ?_⟩
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (mul_ne_zero hg hh))),
      map_mul, mul_comm (w 2)]
    exact m.trans (le_of_eq (mul_comm _ _))
  obtain ⟨hValFactor, hDeltaInv, hInvErrorBound⟩ : ∃ hValFactor, δ (a 0 / a 1)⁻¹ = (hValFactor - δ (a 0 / a 1) / (a 0 / a 1)) *
      (a 0 / a 1)⁻¹ ∧ w hValFactor ≤ w 2 := by
    have m := hmul (a 0 / a 1) (a 0 / a 1)⁻¹
    rw [mul_inv_cancel₀ hg, map_inv₀, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 hg),
      mul_one] at m
    refine ⟨δ 1 - (δ 1 - a 0 / a 1 * δ (a 0 / a 1)⁻¹ - (a 0 / a 1)⁻¹ * δ (a 0 / a 1)),
      by field_simp; ring, ?_⟩
    exact Valuation.map_sub_le _ hδ1 m
  have hSwapRatioOneThree : (a ∘ swap (0 : Fin 4) 1) 1 / (a ∘ swap (0 : Fin 4) 1) 3 =
      a 0 / a 1 * (a 1 / a 3) := by
    simp [swap_apply_of_ne_of_ne]; field_simp
  have hSwapRatioZeroOneInv : (a ∘ swap (0 : Fin 4) 1) 0 / (a ∘ swap (0 : Fin 4) 1) 1 = (a 0 / a 1)⁻¹ := by simp
  have hyc : mixedQuadraticCorrection D δ (a ∘ swap (0 : Fin 4) 1) (1 / 7) = δ (normalizedLogDerivRatio D (a ∘ swap (0 : Fin 4) 1)) -
      δ (a 0 / a 1 * (a 1 / a 3)) / (a 0 / a 1 * (a 1 / a 3)) * D (normalizedLogDerivRatio D (a ∘ swap (0 : Fin 4) 1)) /
      lam D (a ∘ swap (0 : Fin 4) 1) + 1 / 7 * normalizedLogDerivRatio D (a ∘ swap (0 : Fin 4) 1) * 2 *
      (symbol D δ (a 0 / a 1)⁻¹ (a 0 / a 1 * (a 1 / a 3)) / 2 /
        lam D (a ∘ swap (0 : Fin 4) 1)) := by
    simp only [mixedQuadraticCorrection, normalizedHalfSymbol, halfSymbol]; rw [hSwapRatioOneThree, hSwapRatioZeroOneInv]
  have key : mixedQuadraticCorrection D δ (a ∘ swap (0 : Fin 4) 1) (1 / 7) + mixedQuadraticCorrection D δ a 0 =
      mixedQuadraticCorrection D δ a 0 * (normalizedLogDerivRatio D a * (2 + normalizedLogDerivRatio D a) / (1 + normalizedLogDerivRatio D a) ^ 2) +
      2 * normalizedHalfSymbol D δ a * (D (normalizedLogDerivRatio D a) / lam D a / (1 + normalizedLogDerivRatio D a) + normalizedLogDerivRatio D a / 7) / (1 + normalizedLogDerivRatio D a) ^ 2 +
      (e1 + e2 * (D (normalizedLogDerivRatio D a) / lam D a) / (1 + normalizedLogDerivRatio D a) ^ 3 +
        1 / 7 * (-normalizedLogDerivRatio D a / (1 + normalizedLogDerivRatio D a)) * (hValFactor + e2 * normalizedLogDerivRatio D a / (1 + normalizedLogDerivRatio D a))) := by
    rw [hyc]
    simp only [symbol]
    rw [hD', ht', hl', he1, hDeltaProduct, hDeltaInv, Derivation.leibniz, Derivation.leibniz_inv]
    simp only [smul_eq_mul]
    rw [hDerivSecondRatio, hDerivFirstRatio]
    simp only [mixedQuadraticCorrection, normalizedHalfSymbol, halfSymbol, symbol, hDerivSecondRatio, hDerivFirstRatio]
    field_simp
    ring
  rw [key]
  have hw1 : ∀ n : ℕ, w ((1 + normalizedLogDerivRatio D a) ^ n) = 1 := fun n => by rw [map_pow, hX1, one_pow]
  have hB : w 2 * w (normalizedLogDerivRatio D a) ≤ w 2 * max (w (normalizedLogDerivRatio D a)) (w (D (normalizedLogDerivRatio D a) / lam D a)) :=
    mul_le_mul' le_rfl (le_max_left _ _)
  have hScaledDerivativeLeMax : w 2 * w (D (normalizedLogDerivRatio D a) / lam D a) ≤
      w 2 * max (w (normalizedLogDerivRatio D a)) (w (D (normalizedLogDerivRatio D a) / lam D a)) :=
    mul_le_mul' le_rfl (le_max_right _ _)
  have hOneSeventhVal : w (1 / 7 : F) = 1 := by rw [map_div₀, map_one, hSeven3, div_one]
  have hValEqTerm : w (-normalizedLogDerivRatio D a / (1 + normalizedLogDerivRatio D a)) = w (normalizedLogDerivRatio D a) := by
    rw [map_div₀, Valuation.map_neg, hX1, div_one]
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · apply le_max_of_le_left
    rw [map_mul, map_div₀, map_mul, hw1, div_one]
    exact mul_le_mul' le_rfl (mul_le_of_le_one_right' (Valuation.map_add_le _ hTwoLt7.le hT.le))
  · apply le_max_of_le_right
    rw [map_div₀, hw1, div_one, map_mul, map_mul]
    have hs : w (D (normalizedLogDerivRatio D a) / lam D a / (1 + normalizedLogDerivRatio D a) + normalizedLogDerivRatio D a / 7) ≤
        max (w (normalizedLogDerivRatio D a)) (w (D (normalizedLogDerivRatio D a) / lam D a)) := by
      apply Valuation.map_add_le
      · rw [map_div₀, hX1, div_one]; exact le_max_right _ _
      · rw [map_div₀, hSeven3, div_one]; exact le_max_left _ _
    exact (mul_le_mul' (mul_le_mul' le_rfl hIndexJ) hs).trans (le_of_eq (by rw [mul_one]))
  · apply le_max_of_le_right
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · exact hb1.trans hB
    · rw [map_div₀, hw1, div_one, map_mul]; exact (mul_le_mul' hb2 le_rfl).trans hScaledDerivativeLeMax
    · rw [map_mul, map_mul, hOneSeventhVal, one_mul, hValEqTerm]
      have hs : w (hValFactor + e2 * normalizedLogDerivRatio D a / (1 + normalizedLogDerivRatio D a)) ≤ w 2 := Valuation.map_add_le _ hInvErrorBound (by
        rw [map_div₀, hX1, div_one, map_mul]
        exact (mul_le_mul' hb2 hT.le).trans (le_of_eq (mul_one _)))
      exact ((mul_le_mul' le_rfl hs).trans (le_of_eq (mul_comm _ _))).trans hB

theorem weighted_y_val_eq_swap_first {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) {L Θ : Γ}
    (hN : UniformValuationHypotheses u S L Θ) (hDataZ : UniformFourthPowerBound u S Θ) (hY : DeltaMaximumBounds u S Θ) (hM : ¬ HasNonconstantReduction u S) {b : Fin 4 → F}
    (hb : b ∈ [u, swapPairs3 u]) (hmax : orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b = maxSwappedBound D S.projectedUnitValuation S.δ0 u) (d : S.Dir)
        (h3 : S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 3) = maxCoordValuation S.projectedUnitValuation u) (hz : orderedPairBound D S.projectedUnitValuation u = derivativeFourthPowerValue D S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b))
    (hVal01_3 : S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) = S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1))
    (hlt : S.w d (orderWithinPairs S.projectedUnitValuation b 1) < S.w d (orderWithinPairs S.projectedUnitValuation b 0))
    (hs : orderWithinPairs (S.w d) b = orderWithinPairs S.projectedUnitValuation b ∘ (Equiv.swap (0 : Fin 4) 1 : Perm (Fin 4))) :
    S.w d (orderWithinPairs (S.w d) b 0 * orderWithinPairs (S.w d) b 1 * mixedQuadraticCorrection D (S.δ d) (orderWithinPairs (S.w d) b)
      (if S.w d (orderWithinPairs (S.w d) b 0) < S.w d (orderWithinPairs (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (orderWithinPairs S.projectedUnitValuation b 0 * orderWithinPairs S.projectedUnitValuation b 1 * mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b)
      (if S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) then 1 / 7 else 0) ^ 4) := by
  generalize ha : orderWithinPairs S.projectedUnitValuation b = a at hs hVal01_3 hlt h3 hz ⊢
  have hnt : ¬ S.projectedUnitValuation (a 0) < S.projectedUnitValuation (a 1) := by rw [hVal01_3]; exact lt_irrefl _
  rw [hs]
  simp only [Function.comp_apply, swap_apply_left, swap_apply_right]
  rw [if_pos hlt, if_neg hnt]
  have hBNeZero : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [swapPairs3, hu.ne]
  have han : ∀ i, a i ≠ 0 := by
    intro i; rw [← ha]; simp only [orderWithinPairs, Function.comp_apply]; exact hBNeZero _
  have hwn : ∀ x : F, x ≠ 0 → S.projectedUnitValuation x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
  have hnA : maxCoordValuation S.projectedUnitValuation a = S.projectedUnitValuation (a 3) := by
    have h' := max_val_sorted_candidate S.projectedUnitValuation u b hb
    rw [ha] at h'
    exact h'.trans h3.symm
  have hLeLast : ∀ i, S.projectedUnitValuation (a i) ≤ S.projectedUnitValuation (a 3) := fun i => by
    rw [← hnA]; exact Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ i)
  have hNPart := hN.2.2.2.2.2.1
  have hFiltration4 : LocalRadiusBounds D S.projectedUnitValuation S.δ0 a Θ := by
    rcases List.mem_cons.1 hb with h | h
    · rw [← ha, h]; exact hNPart.2.2.1
    · rw [← ha, List.mem_singleton.1 h, sort_pairs_exchange_pairs]; exact hNPart.2.2.2
  obtain ⟨hFilterBound, -, hFiltrationThird, hFiltrationFourth2, -⟩ := hFiltration4 hnA.symm
  have hr : S.projectedUnitValuation (a 0 / a 1) = 1 := by rw [map_div₀, hVal01_3, div_self (hwn _ (han 1))]
  have hTwoLt7 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hTwoValAux := hwn 2 hTwoNe2
  have hEight6 : S.projectedUnitValuation 8 = S.projectedUnitValuation 2 ^ 3 := by rw [← map_pow]; norm_num
  have hSeven3 : S.projectedUnitValuation 7 = 1 := by
    rw [show (7 : F) = -1 + 8 by norm_num, Valuation.map_add_eq_of_lt_left, Valuation.map_neg,
      map_one]
    rw [Valuation.map_neg, map_one, hEight6]; exact pow_lt_one' hTwoLt7 (by norm_num)
  have hIndexJ : S.projectedUnitValuation (normalizedHalfSymbol D S.δ0 a) ≤ 1 := by
    rw [map_mul, map_pow, hr, one_pow, one_mul, map_pow,
      max_eq_right (pow_le_one' hTwoLt7.le 7)] at hFiltrationFourth2
    exact (pow_le_one_iff (by norm_num)).1 hFiltrationFourth2
  rw [map_mul, hr, one_mul, map_pow] at hFiltrationThird
  have hLowerBound49 : S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≤ S.projectedUnitValuation (a 0 * a 1 * mixedQuadraticCorrection D S.δ0 a 0 ^ 4) / S.projectedUnitValuation (a 3) ^ 2 := by
    have h' := hY.1
    rw [← hmax] at h'
    simp only [orderedDeltaFourthPowerValue, hTripleLeQuadruple] at h'
    rw [ha] at h'
    rwa [if_neg hnt, hnA] at h'
  have hUpper46 : S.projectedUnitValuation (a 0 * a 1 * a 3 * quadraticCorrection2 D a 1 ^ 4 / a 2 ^ 3) ≤ S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 := by
    have h' := hDataZ.1
    rw [hz] at h'
    simp only [derivativeFourthPowerValue] at h'
    rwa [if_neg hnt] at h'
  have hΘ := hN.2.2.1
  have hThetaLtOne2 := hN.2.2.2.2.1
  have hPointYNe : mixedQuadraticCorrection D S.δ0 a 0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div] at hLowerBound49
    exact mul_ne_zero (pow_ne_zero _ hTwoValAux) (pow_ne_zero _ hΘ) (le_antisymm hLowerBound49 zero_le)
  have hDeltaZero5 : S.δ0 0 = 0 := by
    have h' := S.generatorPencil2.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h'
    have h'' : S.δ0 0 - S.δ0 0 - S.δ0 0 = 0 :=
      (Valuation.zero_iff _).1 (le_antisymm h' zero_le)
    linear_combination -h''
  have hl : lam D a ≠ 0 := by
    intro h0
    apply hPointYNe
    simp only [mixedQuadraticCorrection, normalizedLogDerivRatio, h0, div_zero, map_zero, zero_mul, mul_zero, add_zero, sub_zero, hDeltaZero5]
  have hDimTwoNeg : size2 (S.projectedUnitValuation 2) < 0 := by
    have h' := dim_lt_of_lt_of_order_eq2 hTwoValAux one_ne_zero (by rw [S.real2, valuationOrder_one2]) hTwoLt7
    rwa [dim_one12] at h'
  have hThetaDimNeg : size2 Θ < 0 := dim_neg_of_valuationOrder_eq_zero_of_lt_one hΘ hN.2.2.2.1 hThetaLtOne2
  have hThetaSizeLe : size2 Θ ≤ size2 (S.projectedUnitValuation (a 1)) - size2 (S.projectedUnitValuation (a 3)) := by
    have h' := dim_mono_of_ne_zero2 hΘ hFilterBound
    rwa [map_div₀, dim_div_nonzero2 (hwn _ (han 1)) (hwn _ (han 3))] at h'
  have hDimOneLeThree2 : size2 (S.projectedUnitValuation (a 1)) ≤ size2 (S.projectedUnitValuation (a 3)) := dim_mono_of_ne_zero2 (hwn _ (han 1)) (hLeLast 1)
  have l23 : size2 (S.projectedUnitValuation (a 2)) ≤ size2 (S.projectedUnitValuation (a 3)) := dim_mono_of_ne_zero2 (hwn _ (han 2)) (hLeLast 2)
  have hDimZeroEqOne : size2 (S.projectedUnitValuation (a 0)) = size2 (S.projectedUnitValuation (a 1)) := by rw [hVal01_3]
  have hDimThetaProductLe : 4 * size2 (S.projectedUnitValuation 2) + 2 * size2 Θ ≤ size2 (S.projectedUnitValuation (a 0)) + size2 (S.projectedUnitValuation (a 1)) +
      4 * size2 (S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 a 0)) - 2 * size2 (S.projectedUnitValuation (a 3)) := by
    have h' := dim_mono_of_ne_zero2 (mul_ne_zero (pow_ne_zero _ hTwoValAux) (pow_ne_zero _ hΘ)) hLowerBound49
    simp (disch := simp [hTwoValAux, hΘ, han, hPointYNe, Valuation.zero_iff, hTwoNe2]) only [map_mul,
      map_pow, dim_mul_nonzero, dim_div_nonzero2, dim_pow_nonzero2] at h'
    push_cast at h'; linarith
  have hTermDimBoundOfNeZero : normalizedLogDerivRatio D a ≠ 0 → (7 * size2 (S.projectedUnitValuation (normalizedLogDerivRatio D a)) ≤ 7 * size2 (S.projectedUnitValuation 2) + 4 * size2 Θ -
      3 * (size2 (S.projectedUnitValuation (a 1)) - size2 (S.projectedUnitValuation (a 3))) ∨ 7 * size2 (S.projectedUnitValuation (normalizedLogDerivRatio D a)) ≤ 7 * size2 Θ) := by
    intro hDimNonpos2
    rcases le_total (S.projectedUnitValuation 2 ^ 7 * Θ ^ 4 / S.projectedUnitValuation (a 1 / a 3) ^ 3) (Θ ^ 7) with h | h
    · rw [max_eq_right h] at hFiltrationThird
      right
      have h' := dim_mono_of_ne_zero2 (pow_ne_zero _ (hwn _ hDimNonpos2)) hFiltrationThird
      rw [dim_pow_nonzero2 (hwn _ hDimNonpos2), dim_pow_nonzero2 hΘ] at h'
      push_cast at h'; linarith
    · rw [max_eq_left h] at hFiltrationThird
      left
      have h' := dim_mono_of_ne_zero2 (pow_ne_zero _ (hwn _ hDimNonpos2)) hFiltrationThird
      simp (disch := simp [hTwoValAux, hΘ, han, hDimNonpos2, Valuation.zero_iff, hTwoNe2]) only [map_div₀,
        dim_mul_nonzero, dim_div_nonzero2, dim_pow_nonzero2] at h'
      push_cast at h'; linarith
  have hBaseTermLtOne : S.projectedUnitValuation (normalizedLogDerivRatio D a) < 1 := by
    by_cases hDimNonpos2 : normalizedLogDerivRatio D a = 0
    · rw [hDimNonpos2, map_zero]; exact zero_lt_one
    · apply lt_of_dim_lt2 one_ne_zero
      rw [dim_one12]
      rcases hTermDimBoundOfNeZero hDimNonpos2 with h | h <;> linarith
  have hTY : S.projectedUnitValuation 2 * S.projectedUnitValuation (normalizedLogDerivRatio D a) < S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 a 0) := by
    by_cases hDimNonpos2 : normalizedLogDerivRatio D a = 0
    · rw [hDimNonpos2, map_zero, mul_zero]; exact zero_lt_iff.2 (hwn _ hPointYNe)
    · apply lt_of_dim_lt2 (hwn _ hPointYNe)
      rw [dim_mul_nonzero hTwoValAux (hwn _ hDimNonpos2)]
      rcases hTermDimBoundOfNeZero hDimNonpos2 with h | h <;> linarith
  have hScaledActionLtPointY : S.projectedUnitValuation 2 * S.projectedUnitValuation (quadraticCorrection2 D a 1) < S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 a 0) := by
    by_cases hActionZero : quadraticCorrection2 D a 1 = 0
    · rw [hActionZero, map_zero, mul_zero]; exact zero_lt_iff.2 (hwn _ hPointYNe)
    · apply lt_of_dim_lt2 (hwn _ hPointYNe)
      rw [dim_mul_nonzero hTwoValAux (hwn _ hActionZero)]
      have h' := dim_mono_of_ne_zero2 (hwn _ (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (han 0) (han 1)) (han 3)) (pow_ne_zero _ hActionZero)) (pow_ne_zero _ (han 2)))) hUpper46
      simp (disch := simp [hTwoValAux, hΘ, han, hActionZero, Valuation.zero_iff, hTwoNe2]) only [map_mul, map_div₀,
        map_pow, dim_mul_nonzero, dim_div_nonzero2, dim_pow_nonzero2] at h'
      push_cast at h'; linarith
  have hQ : S.projectedUnitValuation (D (normalizedLogDerivRatio D a) / lam D a) ≤ max (S.projectedUnitValuation (quadraticCorrection2 D a 1)) (S.projectedUnitValuation (normalizedLogDerivRatio D a)) := by
    have e : D (normalizedLogDerivRatio D a) / lam D a = quadraticCorrection2 D a 1 - normalizedLogDerivRatio D a - normalizedLogDerivRatio D a ^ 2 := by simp only [quadraticCorrection2]; ring
    rw [e]
    apply Valuation.map_sub_le
    apply Valuation.map_sub_le
    · exact le_max_left _ _
    · exact le_max_right _ _
    · rw [map_pow, pow_two]
      exact (mul_le_of_le_one_right' hBaseTermLtOne.le).trans (le_max_right _ _)
  have hScaledMaxLt : S.projectedUnitValuation 2 * max (S.projectedUnitValuation (normalizedLogDerivRatio D a)) (S.projectedUnitValuation (D (normalizedLogDerivRatio D a) / lam D a)) <
      S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 a 0) := by
    rcases le_total (S.projectedUnitValuation (normalizedLogDerivRatio D a)) (S.projectedUnitValuation (D (normalizedLogDerivRatio D a) / lam D a)) with h | h
    · rw [max_eq_right h]
      refine lt_of_le_of_lt (mul_le_mul' le_rfl hQ) ?_
      rcases le_total (S.projectedUnitValuation (quadraticCorrection2 D a 1)) (S.projectedUnitValuation (normalizedLogDerivRatio D a)) with h' | h'
      · rw [max_eq_right h']; exact hTY
      · rw [max_eq_left h']; exact hScaledActionLtPointY
    · rw [max_eq_left h]; exact hTY
  have hPointYMulTermLt : S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 a 0) * S.projectedUnitValuation (normalizedLogDerivRatio D a) < S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 a 0) :=
    mul_lt_of_lt_one_right (zero_lt_iff.2 (hwn _ hPointYNe)) hBaseTermLtOne
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have hX1 : S.projectedUnitValuation (1 + normalizedLogDerivRatio D a) = 1 := Valuation.map_one_add_of_lt _ hBaseTermLtOne
  have hNe85 : 1 + normalizedLogDerivRatio D a ≠ 0 := by intro h; rw [h, map_zero] at hX1; exact zero_ne_one hX1
  obtain ⟨hl', ht', hD'⟩ := lam_tau_deriv_swap_first D a (han 0) (han 1) (han 3) hl hNe85
  have hT'' : S.projectedUnitValuation (normalizedLogDerivRatio D (a ∘ swap (0 : Fin 4) 1)) = S.projectedUnitValuation (normalizedLogDerivRatio D a) := by
    rw [ht', map_div₀, Valuation.map_neg, hX1, div_one]
  have hSwapDerivativeVal : S.projectedUnitValuation (D (normalizedLogDerivRatio D (a ∘ swap (0 : Fin 4) 1)) / lam D (a ∘ swap (0 : Fin 4) 1)) =
      S.projectedUnitValuation (D (normalizedLogDerivRatio D a) / lam D a) := by
    rw [hD', hl', map_div₀, map_div₀, map_mul, map_div₀, Valuation.map_neg, map_pow, hX1, one_pow,
      div_one, mul_one]
  have hc := point_y_error_le_of_lam_ne_zero S.projectedUnitValuation S.δ0 (S.δ d) φ hφ (a ∘ swap (0 : Fin 4) 1) (by simpa using han 1)
    (by simpa using han 0) (by simpa [swap_apply_of_ne_of_ne] using han 3)
    (by rw [hl']; exact mul_ne_zero hl hNe85) hTwoNe2 (1 / 7) (by rw [map_div₀, map_one, hSeven3, div_one])
    (by rw [hT'']; exact hBaseTermLtOne.le)
  rw [hT'', hSwapDerivativeVal] at hc
  have hm := point_y_swap_first_sum_bound D S.projectedUnitValuation S.δ0 S.generatorPencil2 a (han 0) (han 1) (han 3) hl hTwoNe2 hTwoLt7 hSeven3 hBaseTermLtOne hIndexJ
  have hsum : S.projectedUnitValuation (mixedQuadraticCorrection D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) + mixedQuadraticCorrection D S.δ0 a 0) <
      S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 a 0) := by
    rw [show mixedQuadraticCorrection D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) + mixedQuadraticCorrection D S.δ0 a 0 =
      (mixedQuadraticCorrection D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) - mixedQuadraticCorrection D S.δ0 (a ∘ swap (0 : Fin 4) 1) (1 / 7)) +
      (mixedQuadraticCorrection D S.δ0 (a ∘ swap (0 : Fin 4) 1) (1 / 7) + mixedQuadraticCorrection D S.δ0 a 0) by ring]
    exact Valuation.map_add_lt _ (lt_of_le_of_lt hc hScaledMaxLt) (lt_of_le_of_lt hm (max_lt hPointYMulTermLt hScaledMaxLt))
  rw [mul_comm (a 1) (a 0)]
  by_cases hE : mixedQuadraticCorrection D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) + mixedQuadraticCorrection D S.δ0 a 0 = 0
  · rw [eq_neg_of_add_eq_zero_left hE]; congr 1; ring
  · rw [mul_fourth_val_eq_of_dim_sub_lt S d (a 0 * a 1) _ (-mixedQuadraticCorrection D S.δ0 a 0) (mul_ne_zero (han 0) (han 1))
      (neg_ne_zero.2 hPointYNe) ?_]
    · congr 1; ring
    · rw [sub_neg_eq_add, Valuation.map_neg]
      exact dim_lt_of_lt_of_order_eq2 ((Valuation.ne_zero_iff _).2 hE) (hwn _ hPointYNe) (by rw [S.real2, S.real2]) hsum

theorem dim_mul_eq_add {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a * b) = size2 a + size2 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold size2
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem dim_inv_eq_neg {a : Γ} (ha : a ≠ 0) : size2 a⁻¹ = -size2 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  unfold size2
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem dim_div_eq_sub {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a / b) = size2 a - size2 b := by
  rw [div_eq_mul_inv, dim_mul_eq_add ha (inv_ne_zero hb), dim_inv_eq_neg hb, sub_eq_add_neg]

theorem dim_pow_eq_mul {a : Γ} (ha : a ≠ 0) (n : ℕ) : size2 (a ^ n) = n * size2 a := by
  induction n with
  | zero => simp [dim_one12]
  | succ n ih =>
    rw [pow_succ, dim_mul_eq_add (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem dim_le_of_ne_zero_of_le {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : size2 a ≤ size2 b := by
  by_contra h'
  exact absurd h (not_le.2 (lt_of_dim_lt2 ha (lt_of_not_ge h')))

theorem point_y_seventh_sub_eq_errors {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (deltaDir δ0 : F → F) (φ : F) (u : Fin 4 → F) (h2 : (2 : F) ≠ 0) (hg : u 0 / u 1 ≠ 0)
    (hh : u 1 / u 3 ≠ 0) (hl : lam D u ≠ 0) :
    mixedQuadraticCorrection D deltaDir u (1 / 7) - mixedQuadraticCorrection D δ0 u (1 / 7) =
      (deltaDir (normalizedLogDerivRatio D u) - δ0 (normalizedLogDerivRatio D u) - φ * D (normalizedLogDerivRatio D u)) -
      (deltaDir (u 1 / u 3) - δ0 (u 1 / u 3) - φ * D (u 1 / u 3)) / (u 1 / u 3) *
        (quadraticCorrection2 D u (1 / 7) - normalizedLogDerivRatio D u) +
      1 / 7 * normalizedLogDerivRatio D u * ((deltaDir (u 0 / u 1) - δ0 (u 0 / u 1) - φ * D (u 0 / u 1)) / (u 0 / u 1)) := by
  have hDerivSecondRatio : D (u 1 / u 3) = lam D u * (u 1 / u 3) := by
    rw [show lam D u = D (u 1 / u 3) / (u 1 / u 3) from rfl, div_mul_cancel₀ _ hh]
  have hDerivFirstRatio : D (u 0 / u 1) = normalizedLogDerivRatio D u * lam D u * (u 0 / u 1) := by
    rw [show normalizedLogDerivRatio D u = D (u 0 / u 1) / (u 0 / u 1) / lam D u from rfl, div_mul_cancel₀ _ hl,
      div_mul_cancel₀ _ hg]
  simp only [mixedQuadraticCorrection, quadraticCorrection2, normalizedHalfSymbol, halfSymbol, symbol]
  rw [hDerivSecondRatio, hDerivFirstRatio]
  generalize u 0 / u 1 = g at *
  generalize u 1 / u 3 = h at *
  field_simp
  ring

theorem weighted_y_seventh_val_eq {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) {L Θ : Γ}
    (hN : UniformValuationHypotheses u S L Θ) (hDataZ : UniformFourthPowerBound u S Θ) (hY : DeltaMaximumBounds u S Θ) (hM : ¬ HasNonconstantReduction u S) {b : Fin 4 → F}
    (hb : b ∈ [u, swapPairs3 u]) (hmax : orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b = maxSwappedBound D S.projectedUnitValuation S.δ0 u) (d : S.Dir)
        (h3 : S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 3) = maxCoordValuation S.projectedUnitValuation u) (hz : orderedPairBound D S.projectedUnitValuation u = derivativeFourthPowerValue D S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b))
    (hs : orderWithinPairs (S.w d) b = orderWithinPairs S.projectedUnitValuation b)
        (hc : (S.w d (orderWithinPairs S.projectedUnitValuation b 0) < S.w d (orderWithinPairs S.projectedUnitValuation b 1) ↔ S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b
        1)))
    (ht : ¬ S.projectedUnitValuation (normalizedLogDerivRatio D (orderWithinPairs S.projectedUnitValuation b)) ≤ 1) :
    S.w d (orderWithinPairs (S.w d) b 0 * orderWithinPairs (S.w d) b 1 * mixedQuadraticCorrection D (S.δ d) (orderWithinPairs (S.w d) b)
      (if S.w d (orderWithinPairs (S.w d) b 0) < S.w d (orderWithinPairs (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (orderWithinPairs S.projectedUnitValuation b 0 * orderWithinPairs S.projectedUnitValuation b 1 * mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b)
      (if S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) then 1 / 7 else 0) ^ 4) := by
  set c := orderWithinPairs S.projectedUnitValuation b with hcEq
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hEntriesNe : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [swapPairs3, hu.ne]
  have hCNeZero : ∀ i, c i ≠ 0 := fun i => by
    simp only [hcEq, orderWithinPairs, Function.comp]; exact hEntriesNe _
  have hw : ∀ i, S.projectedUnitValuation (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hCNeZero i)
  have hnA : maxCoordValuation S.projectedUnitValuation c = S.projectedUnitValuation (c 3) := by
    have hA := max_val_sorted_candidate S.projectedUnitValuation u b hb
    rw [← hcEq] at hA
    rw [hA, h3]
  have hLeLast : ∀ i, S.projectedUnitValuation (c i) ≤ S.projectedUnitValuation (c 3) := fun i => by
    rw [← hnA]; exact Finset.le_sup (f := fun i => S.projectedUnitValuation (c i)) (Finset.mem_univ i)
  have hFiltration4 : LocalRadiusBounds D S.projectedUnitValuation S.δ0 c Θ := by
    have hNPart := hN.2.2.2.2.2.1
    rcases List.mem_cons.1 hb with h | h
    · rw [hcEq, h]; exact hNPart.2.2.1
    · rw [hcEq, List.mem_singleton.1 h, sort_pairs_exchange_pairs]; exact hNPart.2.2.2
  obtain ⟨hx, -, h7, -⟩ := hFiltration4 hnA.symm
  have hBaseTwoNeZero2 : S.projectedUnitValuation (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).2 hTwoNe2
  have hTwoLtOne2 : S.projectedUnitValuation (2 : F) < 1 := by
    have h := S.small
    simpa only [Nat.cast_ofNat] using h
  have hL2 : size2 (S.projectedUnitValuation 2) < 0 := by
    have h := dim_lt_of_lt_of_order_eq2 hBaseTwoNeZero2 one_ne_zero (by rw [S.real2, valuationOrder_one2]) hTwoLtOne2
    rwa [dim_one12] at h
  have hThetaNe20 : Θ ≠ 0 := hN.2.2.1
  have hDimThetaNeg3 : size2 Θ < 0 := dim_neg_of_valuationOrder_eq_zero_of_lt_one hThetaNe20 hN.2.2.2.1 hN.2.2.2.2.1
  set t := normalizedLogDerivRatio D c with htDef2
  have hOneLtBaseT : 1 < S.projectedUnitValuation t := lt_of_not_ge ht
  have htne : t ≠ 0 := by
    intro h0; rw [h0, map_zero] at hOneLtBaseT; exact absurd hOneLtBaseT (not_lt.2 zero_le)
  have hBaseTNeZero : S.projectedUnitValuation t ≠ 0 := (Valuation.ne_zero_iff _).2 htne
  have hat : 0 < size2 (S.projectedUnitValuation t) := by
    have h := dim_lt_of_lt_of_order_eq2 one_ne_zero hBaseTNeZero (by rw [S.real2, valuationOrder_one2]) hOneLtBaseT
    rwa [dim_one12] at h
  have hl : lam D c ≠ 0 := by
    intro h0; apply htne; rw [htDef2, normalizedLogDerivRatio, h0, div_zero]
  have hxl : size2 Θ ≤ size2 (S.projectedUnitValuation (c 1)) - size2 (S.projectedUnitValuation (c 3)) := by
    have h := dim_le_of_ne_zero_of_le hThetaNe20 hx
    rwa [map_div₀, dim_div_eq_sub (hw 1) (hw 3)] at h
  have h13 : size2 (S.projectedUnitValuation (c 1)) ≤ size2 (S.projectedUnitValuation (c 3)) := dim_le_of_ne_zero_of_le (hw 1) (hLeLast 1)
  have h23 : size2 (S.projectedUnitValuation (c 2)) ≤ size2 (S.projectedUnitValuation (c 3)) := dim_le_of_ne_zero_of_le (hw 2) (hLeLast 2)
  have hq : S.projectedUnitValuation (c 1) / S.projectedUnitValuation (c 3) ≠ 0 := div_ne_zero (hw 1) (hw 3)
  have hSevenNe : size2 (S.projectedUnitValuation (c 0)) - size2 (S.projectedUnitValuation (c 1)) + 7 * size2 (S.projectedUnitValuation t) ≤
        7 * size2 (S.projectedUnitValuation 2) + 4 * size2 Θ - 3 * (size2 (S.projectedUnitValuation (c 1)) - size2 (S.projectedUnitValuation (c 3))) ∨
      size2 (S.projectedUnitValuation (c 0)) - size2 (S.projectedUnitValuation (c 1)) + 7 * size2 (S.projectedUnitValuation t) ≤ 7 * size2 Θ := by
    have hNonzero72 : S.projectedUnitValuation (c 0 / c 1 * t ^ 7) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero (div_ne_zero (hCNeZero 0) (hCNeZero 1)) (pow_ne_zero _ htne))
    have hL : size2 (S.projectedUnitValuation (c 0 / c 1 * t ^ 7)) =
        size2 (S.projectedUnitValuation (c 0)) - size2 (S.projectedUnitValuation (c 1)) + 7 * size2 (S.projectedUnitValuation t) := by
      rw [map_mul, map_div₀, map_pow,
        dim_mul_eq_add (div_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ hBaseTNeZero),
        dim_div_eq_sub (hw 0) (hw 1), dim_pow_eq_mul hBaseTNeZero]
      push_cast; ring
    rcases le_max_iff.1 h7 with h | h
    · left
      have h' := dim_le_of_ne_zero_of_le hNonzero72 h
      rw [hL, map_div₀, dim_div_eq_sub (mul_ne_zero (pow_ne_zero _ hBaseTwoNeZero2) (pow_ne_zero _ hThetaNe20))
        (pow_ne_zero _ hq), dim_mul_eq_add (pow_ne_zero _ hBaseTwoNeZero2) (pow_ne_zero _ hThetaNe20),
        dim_pow_eq_mul hBaseTwoNeZero2, dim_pow_eq_mul hThetaNe20, dim_pow_eq_mul hq,
        dim_div_eq_sub (hw 1) (hw 3)] at h'
      push_cast at h'; linarith
    · right
      have h' := dim_le_of_ne_zero_of_le hNonzero72 h
      rw [hL, dim_pow_eq_mul hThetaNe20] at h'
      push_cast at h'; linarith
  have hBaseZeroLtOne : S.projectedUnitValuation (c 0) < S.projectedUnitValuation (c 1) :=
    lt_of_dim_lt2 (hw 1) (by rcases hSevenNe with h | h <;> linarith)
  have hYFirst := hY.1
  rw [← hmax] at hYFirst
  simp only [orderedDeltaFourthPowerValue, hTripleLeQuadruple, ← hcEq] at hYFirst
  rw [if_pos hBaseZeroLtOne, hnA] at hYFirst
  set pointYSeventh := mixedQuadraticCorrection D S.δ0 c (1 / 7) with hRewrite29
  have hy0 : pointYSeventh ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div] at hYFirst
    exact (mul_ne_zero (pow_ne_zero _ hBaseTwoNeZero2) (pow_ne_zero _ hThetaNe20)) (le_antisymm hYFirst zero_le)
  have hBaseYNeZero : S.projectedUnitValuation pointYSeventh ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  have hLowerBound49 : 4 * size2 (S.projectedUnitValuation 2) + 2 * size2 Θ ≤ size2 (S.projectedUnitValuation (c 0)) + size2 (S.projectedUnitValuation (c 1)) + 4 * size2 (S.projectedUnitValuation pointYSeventh) -
      2 * size2 (S.projectedUnitValuation (c 3)) := by
    have hNonzero : S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hBaseTwoNeZero2) (pow_ne_zero _ hThetaNe20)
    have h' := dim_le_of_ne_zero_of_le hNonzero hYFirst
    rw [map_mul, map_mul, map_pow,
      dim_div_eq_sub (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ hBaseYNeZero))
        (pow_ne_zero _ (hw 3)),
      dim_mul_eq_add (mul_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ hBaseYNeZero),
      dim_mul_eq_add (hw 0) (hw 1), dim_pow_eq_mul hBaseYNeZero, dim_pow_eq_mul (hw 3),
      dim_mul_eq_add (pow_ne_zero _ hBaseTwoNeZero2) (pow_ne_zero _ hThetaNe20), dim_pow_eq_mul hBaseTwoNeZero2,
      dim_pow_eq_mul hThetaNe20] at h'
    push_cast at h'; linarith
  have hZFirst := hDataZ.1
  rw [hz] at hZFirst
  simp only [derivativeFourthPowerValue] at hZFirst
  rw [if_pos hBaseZeroLtOne] at hZFirst
  set z := quadraticCorrection2 D c (1 / 7) with hzDef
  have hMulLe33 : S.projectedUnitValuation (8 : F) = S.projectedUnitValuation 2 ^ 3 := by
    rw [← map_pow]; norm_num
  have hUpper46 : z ≠ 0 → size2 (S.projectedUnitValuation (c 0)) + size2 (S.projectedUnitValuation (c 1)) + size2 (S.projectedUnitValuation (c 3)) + 4 * size2 (S.projectedUnitValuation z) -
      3 * size2 (S.projectedUnitValuation (c 2)) ≤ 4 * size2 (S.projectedUnitValuation 2) + 2 * size2 Θ := by
    intro hZero
    have hzw : S.projectedUnitValuation z ≠ 0 := (Valuation.ne_zero_iff _).2 hZero
    have hNonzero : S.projectedUnitValuation (c 0 * c 1 * c 3 * z ^ 4 / c 2 ^ 3) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hCNeZero 0)
        (hCNeZero 1)) (hCNeZero 3)) (pow_ne_zero _ hZero)) (pow_ne_zero _ (hCNeZero 2)))
    have h' := dim_le_of_ne_zero_of_le hNonzero hZFirst
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow,
      dim_div_eq_sub (mul_ne_zero (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (hw 3))
        (pow_ne_zero _ hzw)) (pow_ne_zero _ (hw 2)),
      dim_mul_eq_add (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (hw 3)) (pow_ne_zero _ hzw),
      dim_mul_eq_add (mul_ne_zero (hw 0) (hw 1)) (hw 3), dim_mul_eq_add (hw 0) (hw 1),
      dim_pow_eq_mul hzw, dim_pow_eq_mul (hw 2),
      dim_mul_eq_add (pow_ne_zero _ hBaseTwoNeZero2) (pow_ne_zero _ hThetaNe20),
      dim_pow_eq_mul hBaseTwoNeZero2, dim_pow_eq_mul hThetaNe20] at h'
    push_cast at h'; linarith
  have hA : S.projectedUnitValuation 2 * S.projectedUnitValuation t < S.projectedUnitValuation pointYSeventh := by
    apply lt_of_dim_lt2 hBaseYNeZero
    rw [dim_mul_eq_add hBaseTwoNeZero2 hBaseTNeZero]
    rcases hSevenNe with h | h <;> linarith
  have hB : S.projectedUnitValuation 2 * S.projectedUnitValuation z < S.projectedUnitValuation pointYSeventh := by
    by_cases hZero : z = 0
    · rw [hZero, map_zero, mul_zero]; exact lt_of_le_of_ne zero_le (Ne.symm hBaseYNeZero)
    · have hzw : S.projectedUnitValuation z ≠ 0 := (Valuation.ne_zero_iff _).2 hZero
      apply lt_of_dim_lt2 hBaseYNeZero
      rw [dim_mul_eq_add hBaseTwoNeZero2 hzw]
      have := hUpper46 hZero
      linarith
  have hScaledMaxLtY : S.projectedUnitValuation 2 * max (S.projectedUnitValuation t) (S.projectedUnitValuation z) < S.projectedUnitValuation pointYSeventh := by
    rcases max_choice (S.projectedUnitValuation t) (S.projectedUnitValuation z) with h | h <;> rw [h]
    · exact hA
    · exact hB
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := by
    intro g; have h := hφ g; simpa only [Nat.cast_ofNat] using h
  have hquot : ∀ g, g ≠ 0 → S.projectedUnitValuation ((S.δ d g - S.δ0 g - φ * D g) / g) ≤ S.projectedUnitValuation 2 := by
    intro g hg
    have hBaseNe : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    rw [map_div₀, div_eq_mul_inv]
    calc S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) * (S.projectedUnitValuation g)⁻¹
        ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g * (S.projectedUnitValuation g)⁻¹ := mul_le_mul' (hφ' g) le_rfl
      _ = S.projectedUnitValuation 2 := mul_inv_cancel_right₀ hBaseNe _
  have hBaseInvSevenOne : S.projectedUnitValuation (1 / 7 : F) = 1 := by
    have hSevenEqEightAddNegOne : (7 : F) = 8 + (-1) := by norm_num
    have hBaseNegOne : S.projectedUnitValuation (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
    have hBaseSevenEqOne : S.projectedUnitValuation (7 : F) = 1 := by
      rw [hSevenEqEightAddNegOne, Valuation.map_add_eq_of_lt_right, hBaseNegOne]
      rw [hBaseNegOne, hMulLe33]
      exact pow_lt_one₀ zero_le hTwoLtOne2 (by norm_num)
    rw [map_div₀, map_one, hBaseSevenEqOne, div_one]
  have hg0 : c 0 / c 1 ≠ 0 := div_ne_zero (hCNeZero 0) (hCNeZero 1)
  have hRatioOneThreeNeZero : c 1 / c 3 ≠ 0 := div_ne_zero (hCNeZero 1) (hCNeZero 3)
  have hbound : S.projectedUnitValuation (mixedQuadraticCorrection D (S.δ d) c (1 / 7) - pointYSeventh) ≤ S.projectedUnitValuation 2 * max (S.projectedUnitValuation t) (S.projectedUnitValuation z) := by
    rw [hRewrite29, point_y_seventh_sub_eq_errors D (S.δ d) S.δ0 φ c hTwoNe2 hg0 hRatioOneThreeNeZero hl, ← htDef2, ← hzDef]
    have hErrBound15 : S.projectedUnitValuation (S.δ d t - S.δ0 t - φ * D t) ≤ S.projectedUnitValuation 2 * max (S.projectedUnitValuation t) (S.projectedUnitValuation z) :=
      (hφ' t).trans (mul_le_mul' le_rfl (le_max_left _ _))
    have hRatioOneThreeError : S.projectedUnitValuation ((S.δ d (c 1 / c 3) - S.δ0 (c 1 / c 3) - φ * D (c 1 / c 3)) / (c 1 / c 3) *
        (z - t)) ≤ S.projectedUnitValuation 2 * max (S.projectedUnitValuation t) (S.projectedUnitValuation z) := by
      rw [map_mul, max_comm]
      exact mul_le_mul' (hquot _ hRatioOneThreeNeZero) (Valuation.map_sub _ _ _)
    have hScaledRatioZeroOneError : S.projectedUnitValuation (1 / 7 * t * ((S.δ d (c 0 / c 1) - S.δ0 (c 0 / c 1) - φ * D (c 0 / c 1)) /
        (c 0 / c 1))) ≤ S.projectedUnitValuation 2 * max (S.projectedUnitValuation t) (S.projectedUnitValuation z) := by
      rw [map_mul, map_mul, hBaseInvSevenOne, one_mul, mul_comm]
      exact mul_le_mul' (hquot _ hg0) (le_max_left _ _)
    exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
      (max_le hErrBound15 hRatioOneThreeError)) hScaledRatioZeroOneError)
  rw [hs, if_pos (hc.2 hBaseZeroLtOne), if_pos hBaseZeroLtOne]
  by_cases hE : mixedQuadraticCorrection D (S.δ d) c (1 / 7) - pointYSeventh = 0
  · rw [sub_eq_zero.1 hE]
  · have hPointYDiffValNeZero : S.projectedUnitValuation (mixedQuadraticCorrection D (S.δ d) c (1 / 7) - pointYSeventh) ≠ 0 := (Valuation.ne_zero_iff _).2 hE
    have key : size2 (S.projectedUnitValuation (mixedQuadraticCorrection D (S.δ d) c (1 / 7) - pointYSeventh)) < size2 (S.projectedUnitValuation pointYSeventh) :=
      dim_lt_of_lt_of_order_eq2 hPointYDiffValNeZero hBaseYNeZero (by rw [S.real2, S.real2]) (hbound.trans_lt hScaledMaxLtY)
    have hd := w_add_eq_of_dim_base_lt S d hy0 key
    rw [add_sub_cancel] at hd
    rw [← hRewrite29]
    simp only [map_mul, map_pow, hd]

theorem derivation_div_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b : F) (hb : b ≠ 0) : D (a / b) = (D a * b - a * D b) / b ^ 2 := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem sort_pairs_cases {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ((orderWithinPairs w v 0 = v 0 ∧ orderWithinPairs w v 1 = v 1) ∨ (orderWithinPairs w v 0 = v 1 ∧ orderWithinPairs w v 1 = v 0)) ∧
    ((orderWithinPairs w v 2 = v 2 ∧ orderWithinPairs w v 3 = v 3) ∨ (orderWithinPairs w v 2 = v 3 ∧ orderWithinPairs w v 3 = v 2)) := by
  unfold orderWithinPairs
  split_ifs <;> simp [Equiv.swap_apply_def]

theorem scaled_z_one_eq_neg_wronskian {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (h0 : v 0 ≠ 0) (h1 : v 1 ≠ 0) (h3 : v 3 ≠ 0) (hl : D (v 1 / v 3) ≠ 0) :
    v 0 * v 1 * v 3 * lam D v ^ 3 * quadraticCorrection2 D v 1 =
      -(v 0 * (D (v 1) * D (D (v 3)) - D (D (v 1)) * D (v 3))
        - v 1 * (D (v 0) * D (D (v 3)) - D (D (v 0)) * D (v 3))
        + v 3 * (D (v 0) * D (D (v 1)) - D (D (v 0)) * D (v 1))) := by
  have hq : D (v 1) * v 3 - v 1 * D (v 3) ≠ 0 := by
    intro h; apply hl; rw [derivation_div_eq D _ _ h3, h, zero_div]
  have hLam4 : lam D v = (D (v 1) * v 3 - v 1 * D (v 3)) / (v 1 * v 3) := by
    unfold lam logDeriv2; rw [derivation_div_eq D _ _ h3]; field_simp
  have hM : v 0 * (D (v 1) * v 3 - v 1 * D (v 3)) ≠ 0 := mul_ne_zero h0 hq
  have htA : normalizedLogDerivRatio D v = (D (v 0) * v 1 - v 0 * D (v 1)) * v 3 /
      (v 0 * (D (v 1) * v 3 - v 1 * D (v 3))) := by
    unfold normalizedLogDerivRatio; rw [hLam4]; unfold logDeriv2; rw [derivation_div_eq D _ _ h1]; field_simp
  have hDerivativeTerm : D (normalizedLogDerivRatio D v) = (D ((D (v 0) * v 1 - v 0 * D (v 1)) * v 3) *
      (v 0 * (D (v 1) * v 3 - v 1 * D (v 3))) - (D (v 0) * v 1 - v 0 * D (v 1)) * v 3 *
      D (v 0 * (D (v 1) * v 3 - v 1 * D (v 3)))) / (v 0 * (D (v 1) * v 3 - v 1 * D (v 3))) ^ 2 := by
    rw [htA, derivation_div_eq D _ _ hM]
  have hq' : v 3 * D (v 1) - v 1 * D (v 3) ≠ 0 := by
    intro h; apply hq; linear_combination h
  unfold quadraticCorrection2
  rw [hDerivativeTerm, htA, hLam4]
  simp only [Derivation.leibniz, map_sub, smul_eq_mul]
  field_simp [hq']
  ring

theorem weighted_z_fourth_exchange_pairs {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (hs : v 0 + v 1 + v 2 + v 3 = 0) (hNonzero : ∀ i, v i ≠ 0)
    (hl : D (v 1 / v 3) ≠ 0) :
    v 0 * v 1 * v 3 * quadraticCorrection2 D v 1 ^ 4 / v 2 ^ 3 =
      swapPairs3 v 0 * swapPairs3 v 1 * swapPairs3 v 3 * quadraticCorrection2 D (swapPairs3 v) 1 ^ 4 / swapPairs3 v 2 ^ 3 := by
  have a0 : swapPairs3 v 0 = v 2 := rfl
  have a1 : swapPairs3 v 1 = v 3 := rfl
  have a2 : swapPairs3 v 2 = v 0 := rfl
  have a3 : swapPairs3 v 3 = v 1 := rfl
  have hq : D (v 1) * v 3 - v 1 * D (v 3) ≠ 0 := by
    intro h; apply hl; rw [derivation_div_eq D _ _ (hNonzero 3), h, zero_div]
  have hl' : D (swapPairs3 v 1 / swapPairs3 v 3) ≠ 0 := by
    rw [a1, a3, derivation_div_eq D _ _ (hNonzero 1)]
    refine div_ne_zero ?_ (pow_ne_zero _ (hNonzero 1))
    intro h; apply hq; linear_combination -h
  have hLam4 : lam D v ≠ 0 := by
    unfold lam logDeriv2; exact div_ne_zero hl (div_ne_zero (hNonzero 1) (hNonzero 3))
  have hLamSwap : lam D (swapPairs3 v) = -lam D v := by
    unfold lam logDeriv2
    rw [a1, a3, derivation_div_eq D _ _ (hNonzero 1), derivation_div_eq D _ _ (hNonzero 3)]
    field_simp
    ring
  have e1 := scaled_z_one_eq_neg_wronskian D v (hNonzero 0) (hNonzero 1) (hNonzero 3) hl
  have e2 := scaled_z_one_eq_neg_wronskian D (swapPairs3 v) (hNonzero 2) (hNonzero 3) (hNonzero 1) hl'
  rw [a0, a1, a3] at e2
  have hVTwoEqNegSum : v 2 = -(v 0 + v 1 + v 3) := by linear_combination hs
  have hDerivativeVTwo : D (v 2) = -(D (v 0) + D (v 1) + D (v 3)) := by
    rw [hVTwoEqNegSum]; simp only [map_neg, map_add]
  have hSecondDerivTwo : D (D (v 2)) = -(D (D (v 0)) + D (D (v 1)) + D (D (v 3))) := by
    rw [hDerivativeVTwo]; simp only [map_neg, map_add]
  rw [hSecondDerivTwo, hDerivativeVTwo] at e2
  have hActionOneExpansion : quadraticCorrection2 D v 1 = -(v 0 * (D (v 1) * D (D (v 3)) - D (D (v 1)) * D (v 3))
        - v 1 * (D (v 0) * D (D (v 3)) - D (D (v 0)) * D (v 3))
        + v 3 * (D (v 0) * D (D (v 1)) - D (D (v 0)) * D (v 1))) /
      (v 0 * v 1 * v 3 * lam D v ^ 3) := by
    rw [← e1]; field_simp [hNonzero 0, hNonzero 1, hNonzero 3, hLam4]
  have hz2 : quadraticCorrection2 D (swapPairs3 v) 1 = -(v 2 * (D (v 3) * D (D (v 1)) - D (D (v 3)) * D (v 1))
        - v 3 * (-(D (v 0) + D (v 1) + D (v 3)) * D (D (v 1))
          - -(D (D (v 0)) + D (D (v 1)) + D (D (v 3))) * D (v 1))
        + v 1 * (-(D (v 0) + D (v 1) + D (v 3)) * D (D (v 3))
          - -(D (D (v 0)) + D (D (v 1)) + D (D (v 3))) * D (v 3))) /
      (v 2 * v 3 * v 1 * lam D (swapPairs3 v) ^ 3) := by
    rw [← e2, hLamSwap]; field_simp [hNonzero 2, hNonzero 1, hNonzero 3, hLam4]
  rw [hActionOneExpansion, hz2, a0, a1, a2, a3, hLamSwap]
  rw [hVTwoEqNegSum]
  have h2' : -(v 0 + v 1 + v 3) ≠ 0 := hVTwoEqNegSum ▸ hNonzero 2
  field_simp [hNonzero 0, hNonzero 1, hNonzero 3, hLam4, h2']
  ring

theorem weighted_y_val_eq_of_center_ne {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) {L Θ : Γ}
    (hN : UniformValuationHypotheses u S L Θ) (hDataZ : UniformFourthPowerBound u S Θ) (hY : DeltaMaximumBounds u S Θ) (hM : ¬ HasNonconstantReduction u S) {b : Fin 4 → F}
    (hb : b ∈ [u, swapPairs3 u]) (hmax : orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b = maxSwappedBound D S.projectedUnitValuation S.δ0 u) (d : S.Dir)
        (h3 : S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 3) = maxCoordValuation S.projectedUnitValuation u)
    (hz : ¬ orderedPairBound D S.projectedUnitValuation u = derivativeFourthPowerValue D S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b)) :
    S.w d (orderWithinPairs (S.w d) b 0 * orderWithinPairs (S.w d) b 1 * mixedQuadraticCorrection D (S.δ d) (orderWithinPairs (S.w d) b)
      (if S.w d (orderWithinPairs (S.w d) b 0) < S.w d (orderWithinPairs (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (orderWithinPairs S.projectedUnitValuation b 0 * orderWithinPairs S.projectedUnitValuation b 1 * mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b)
      (if S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) then 1 / 7 else 0) ^ 4) := by
  exfalso
  have hO := hN.2.2.2.2.2.1
  have hNonzero := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have h := hu.eq; simpa [Fin.sum_univ_four] using h
  have hLastPairSumLtMax : S.projectedUnitValuation (b 2 + b 3) < maxCoordValuation S.projectedUnitValuation u := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h, show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
      exact hO.2.1
    · rw [List.mem_singleton.1 h]; exact hO.2.1
  have hVal01_3 : S.projectedUnitValuation (b 2) = S.projectedUnitValuation (b 3) := by
    by_contra h23
    have hAddVal := Valuation.map_add_of_distinct_val S.projectedUnitValuation h23
    rw [hAddVal] at hLastPairSumLtMax
    rcases (sort_pairs_cases S.projectedUnitValuation b).2 with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at h3 <;> rw [← h3] at hLastPairSumLtMax
    · exact absurd (le_max_right _ _) (not_le.2 hLastPairSumLtMax)
    · exact absurd (le_max_left _ _) (not_le.2 hLastPairSumLtMax)
  rcases List.mem_cons.1 hb with hbu | hbu
  · subst hbu
    unfold orderedPairBound at hz
    rw [ite_eq_left_of_eq_true _ _ (eq_true hVal01_3)] at hz
    exact hz rfl
  · rw [List.mem_singleton.1 hbu] at hz hVal01_3
    have hPairSumLt : S.projectedUnitValuation (u 0) = S.projectedUnitValuation (u 1) := hVal01_3
    unfold orderedPairBound at hz
    rw [sort_pairs_exchange_pairs] at hz
    split_ifs at hz with h23
    · apply hz
      set s := orderWithinPairs S.projectedUnitValuation u with hsDef
      have hSupBound7 := sort_pairs_cases S.projectedUnitValuation u
      rw [← hsDef] at hSupBound7
      have hs0 : ¬ S.projectedUnitValuation (s 0) < S.projectedUnitValuation (s 1) := by
        rcases hSupBound7.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1, hPairSumLt] <;> exact lt_irrefl _
      have hNotLt12 : ¬ S.projectedUnitValuation (swapPairs3 s 0) < S.projectedUnitValuation (swapPairs3 s 1) := by
        show ¬ S.projectedUnitValuation (s 2) < S.projectedUnitValuation (s 3)
        rcases hSupBound7.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1, h23] <;> exact lt_irrefl _
      have hss : s 0 + s 1 + s 2 + s 3 = 0 := by
        rcases hSupBound7.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hSupBound7.2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
          rw [h0, h1, h2, h3] <;> linear_combination hsum
      have hsn : ∀ i, s i ≠ 0 := by
        intro i
        rw [hsDef]
        simp only [orderWithinPairs, Function.comp_apply]
        exact hNonzero _
      have hl : D (s 1 / s 3) ≠ 0 := by
        intro h0
        have hZero : lam D s = 0 := by unfold lam logDeriv2; rw [h0, zero_div]
        apply hN.1
        rw [← hO.1, ← hsDef, hZero, map_zero]
      unfold derivativeFourthPowerValue
      rw [ite_eq_right_of_eq_false _ _ (eq_false hs0), ite_eq_right_of_eq_false _ _ (eq_false hNotLt12)]
      exact congrArg S.projectedUnitValuation (weighted_z_fourth_exchange_pairs D s hss hsn hl)
    · exact hz rfl

theorem sorted_candidate_sum_eq_zero {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hu : ∑ i, u i = 0) (hb : b ∈ [u, swapPairs3 u]) : ∑ i, orderWithinPairs w b i = 0 := by
  have hBSumZero : b 0 + b 1 + b 2 + b 3 = 0 := by
    rw [Fin.sum_univ_four] at hu
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu
    · rw [List.mem_singleton.1 h]; simp only [swapPairs3]
      simp; linear_combination hu
  unfold orderWithinPairs
  rw [Fin.sum_univ_four]
  split_ifs <;> simp [Equiv.swap_apply_def] <;> linear_combination hBSumZero

theorem sort_pairs_val_le {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (orderWithinPairs w b 0) ≤ w (orderWithinPairs w b 1) ∧ w (orderWithinPairs w b 2) ≤ w (orderWithinPairs w b 3) := by
  unfold orderWithinPairs
  split_ifs with h1 h2 h2 <;> simp [Equiv.swap_apply_def] <;> refine ⟨?_, ?_⟩ <;>
    first | exact le_of_lt h1 | exact not_lt.1 h1 | exact le_of_lt h2 | exact not_lt.1 h2

theorem entry_val_le_max {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (i : Fin 4) :
    w (a i) ≤ maxCoordValuation w a :=
  Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)

theorem first_pair_max_of_last_not_max {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hu : ∑ i, u i = 0) (hb : b ∈ [u, swapPairs3 u]) (h3 : ¬ w (orderWithinPairs w b 3) = maxCoordValuation w u) :
    w (orderWithinPairs w b 0) = maxCoordValuation w u ∧ w (orderWithinPairs w b 1) = maxCoordValuation w u ∧ w (orderWithinPairs w b 2) < maxCoordValuation w u ∧
      w (orderWithinPairs w b 3) < maxCoordValuation w u := by
  set s := orderWithinPairs w b with hs
  have hA : maxCoordValuation w s = maxCoordValuation w u := max_val_sorted_candidate w u b hb
  have hle : ∀ i, w (s i) ≤ maxCoordValuation w u := fun i => hA ▸ entry_val_le_max w s i
  obtain ⟨hPairSumLt, h23⟩ := sort_pairs_val_le w b
  rw [← hs] at hPairSumLt h23
  have hSThreeLtMax : w (s 3) < maxCoordValuation w u := lt_of_le_of_ne (hle 3) h3
  have hSTwoLtMax : w (s 2) < maxCoordValuation w u := lt_of_le_of_lt h23 hSThreeLtMax
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (s i))
  have hi' : w (s i) = maxCoordValuation w u := by rw [← hA]; exact hi.symm
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := sorted_candidate_sum_eq_zero w u b hu hb
    rwa [Fin.sum_univ_four] at this
  have h1 : w (s 1) = maxCoordValuation w u := by
    fin_cases i
    · exact le_antisymm (hle 1) (hi' ▸ hPairSumLt)
    · exact hi'
    · exact absurd hi' (ne_of_lt hSTwoLtMax)
    · exact absurd hi' (ne_of_lt hSThreeLtMax)
  have h0 : w (s 0) = maxCoordValuation w u := by
    by_contra h0
    have hFirstMax2 : w (s 0) < maxCoordValuation w u := lt_of_le_of_ne (hle 0) h0
    have he : s 1 = -(s 0 + s 2 + s 3) := by linear_combination hsum
    have : w (s 1) < maxCoordValuation w u := by
      rw [he, Valuation.map_neg]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hFirstMax2 hSTwoLtMax)) hSThreeLtMax)
    exact ne_of_lt this h1
  exact ⟨h0, h1, hSTwoLtMax, hSThreeLtMax⟩

theorem first_pair_dir_eq_of_last_not_max {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (u b : Fin 4 → F) (hu : ∑ i, u i = 0) (hb : b ∈ [u, swapPairs3 u])
    (hNonzero : ∀ i, u i ≠ 0) (h3 : ¬ S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 3) = maxCoordValuation S.projectedUnitValuation u) (d : S.Dir) :
    S.w d (orderWithinPairs S.projectedUnitValuation b 0) = S.w d (orderWithinPairs S.projectedUnitValuation b 1) := by
  set s := orderWithinPairs S.projectedUnitValuation b with hs
  obtain ⟨h0, h1, h2, hLastMax⟩ := first_pair_max_of_last_not_max S.projectedUnitValuation u b hu hb h3
  rw [← hs] at h0 h1 h2 hLastMax
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := sorted_candidate_sum_eq_zero S.projectedUnitValuation u b hu hb
    rwa [Fin.sum_univ_four] at this
  have hnA : maxCoordValuation S.projectedUnitValuation u ≠ 0 := by
    intro h
    have := entry_val_le_max S.projectedUnitValuation u 0
    rw [h] at this
    exact hNonzero 0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have hs1 : s 1 ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact hnA h1.symm
  have hlt : S.projectedUnitValuation (-(s 2 + s 3)) < S.projectedUnitValuation (-s 1) := by
    rw [Valuation.map_neg, Valuation.map_neg, h1]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h2 hLastMax)
  have he : s 0 = -s 1 + -(s 2 + s 3) := by linear_combination hsum
  rw [he]
  by_cases hz : -(s 2 + s 3) = 0
  · rw [hz, add_zero, Valuation.map_neg]
  · rw [w_add_eq_of_dim_base_lt S d (neg_ne_zero.2 hs1)
      (dim_lt_of_lt_of_order_eq2 ((Valuation.ne_zero_iff _).2 hz) ((Valuation.ne_zero_iff _).2
        (neg_ne_zero.2 hs1)) (by rw [S.real2, S.real2]) hlt), Valuation.map_neg]

theorem first_pair_fixed_of_last_not_max {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (u b : Fin 4 → F) (hu : ∑ i, u i = 0) (hb : b ∈ [u, swapPairs3 u])
    (hNonzero : ∀ i, u i ≠ 0) (h3 : ¬ S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 3) = maxCoordValuation S.projectedUnitValuation u) (d : S.Dir) :
    orderWithinPairs (S.w d) b 0 = orderWithinPairs S.projectedUnitValuation b 0 ∧ orderWithinPairs (S.w d) b 1 = orderWithinPairs S.projectedUnitValuation b 1 ∧
      ¬ S.w d (orderWithinPairs (S.w d) b 0) < S.w d (orderWithinPairs (S.w d) b 1) ∧
      ¬ S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) := by
  obtain ⟨h0, h1, -, -⟩ := first_pair_max_of_last_not_max S.projectedUnitValuation u b hu hb h3
  have ht := first_pair_dir_eq_of_last_not_max S u b hu hb hNonzero h3 d
  have hb01 : S.projectedUnitValuation (b 0) = S.projectedUnitValuation (b 1) := by
    unfold orderWithinPairs at h0 h1
    split_ifs at h0 h1 <;> simp [Equiv.swap_apply_def] at h0 h1 <;> rw [h0, h1]
  have hDirZeroEqOne : S.w d (b 0) = S.w d (b 1) := by
    unfold orderWithinPairs at ht
    have hn : ¬ S.projectedUnitValuation (b 1) < S.projectedUnitValuation (b 0) := by rw [hb01]; exact lt_irrefl _
    simp only [hn, ite_false] at ht
    split_ifs at ht <;> simpa [Equiv.swap_apply_def] using ht
  have hNotFirstLt : ¬ S.projectedUnitValuation (b 1) < S.projectedUnitValuation (b 0) := by rw [hb01]; exact lt_irrefl _
  have hnd : ¬ S.w d (b 1) < S.w d (b 0) := by rw [hDirZeroEqOne]; exact lt_irrefl _
  unfold orderWithinPairs
  simp only [hNotFirstLt, hnd, ite_false]
  split_ifs <;> simp [Equiv.swap_apply_def, hb01, hDirZeroEqOne]

theorem scaled_z_one_exchange_pairs {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hs : s 0 + s 1 + s 2 + s 3 = 0) (hNonzero : ∀ i, s i ≠ 0)
    (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0) :
    s 0 * s 1 * s 3 * lam D s ^ 3 * quadraticCorrection2 D s 1 =
      s 2 * s 3 * s 1 * lam D (swapPairs3 s) ^ 3 * quadraticCorrection2 D (swapPairs3 s) 1 := by
  have h0 : s 0 = -(s 1 + s 2 + s 3) := by linear_combination hs
  have hD0 : D (s 0) = -(D (s 1) + D (s 2) + D (s 3)) := by
    rw [h0, map_neg, map_add, map_add]
  have hSecondDerivZero : D (D (s 0)) = -(D (D (s 1)) + D (D (s 2)) + D (D (s 3))) := by
    rw [hD0, map_neg, map_add, map_add]
  have hs0 := hNonzero 0
  have hs1 := hNonzero 1
  have hNotLt12 := hNonzero 2
  have hEntryThree := hNonzero 3
  have hl' : s 1 * D (s 3) - s 3 * D (s 1) ≠ 0 := by
    intro h; apply hl; linear_combination -h
  simp only [quadraticCorrection2, normalizedLogDerivRatio, lam, logDeriv2, swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_inv,
    smul_eq_mul, map_sub, nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp
  rw [hSecondDerivZero, hD0, h0]
  ring

theorem point_y_zero_sub_eq_errors {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (s : Fin 4 → F) (h1 : s 1 ≠ 0) (h3 : s 3 ≠ 0) (hl : lam D s ≠ 0) :
    mixedQuadraticCorrection D δ' s 0 - mixedQuadraticCorrection D δ s 0 = (δ' (normalizedLogDerivRatio D s) - δ (normalizedLogDerivRatio D s) - φ * D (normalizedLogDerivRatio D s)) -
      (δ' (s 1 / s 3) - δ (s 1 / s 3) - φ * D (s 1 / s 3)) / (s 1 / s 3) * D (normalizedLogDerivRatio D s) /
        lam D s := by
  have hL : lam D s = D (s 1 / s 3) / (s 1 / s 3) := rfl
  have hh : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  have hD : D (s 1 / s 3) ≠ 0 := by
    intro h; apply hl; rw [hL, h, zero_div]
  simp only [mixedQuadraticCorrection, zero_mul, add_zero]
  rw [hL]
  field_simp
  ring

theorem point_y_zero_direction_error_le {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (s : Fin 4 → F) (h1 : s 1 ≠ 0) (h3 : s 3 ≠ 0)
    (hl : lam D s ≠ 0) :
    S.projectedUnitValuation (mixedQuadraticCorrection D (S.δ d) s 0 - mixedQuadraticCorrection D S.δ0 s 0) ≤
      S.projectedUnitValuation 2 * max (S.projectedUnitValuation (normalizedLogDerivRatio D s)) (S.projectedUnitValuation (D (normalizedLogDerivRatio D s) / lam D s)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  rw [point_y_zero_sub_eq_errors D S.δ0 (S.δ d) φ s h1 h3 hl]
  have hh : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  have e1 := hφ (normalizedLogDerivRatio D s)
  have e2 := hφ (s 1 / s 3)
  have h2 : S.projectedUnitValuation ((S.δ d (s 1 / s 3) - S.δ0 (s 1 / s 3) - φ * D (s 1 / s 3)) / (s 1 / s 3) *
      D (normalizedLogDerivRatio D s) / lam D s) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation (D (normalizedLogDerivRatio D s) / lam D s) := by
    rw [mul_div_assoc, map_mul, map_div₀ _ _ (s 1 / s 3)]
    have hw : S.projectedUnitValuation (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 hh
    have : S.projectedUnitValuation (S.δ d (s 1 / s 3) - S.δ0 (s 1 / s 3) - φ * D (s 1 / s 3)) / S.projectedUnitValuation (s 1 / s 3)
        ≤ S.projectedUnitValuation 2 := by
      rw [div_le_iff₀ (zero_lt_iff.2 hw)]
      have : ((2 : ℕ) : F) = 2 := by norm_num
      simpa [this] using e2
    exact mul_le_mul_left this _
  have hSecondMax3 : S.projectedUnitValuation (S.δ d (normalizedLogDerivRatio D s) - S.δ0 (normalizedLogDerivRatio D s) - φ * D (normalizedLogDerivRatio D s)) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation (normalizedLogDerivRatio D s) := by
    have : ((2 : ℕ) : F) = 2 := by norm_num
    simpa [this] using e1
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · exact le_trans hSecondMax3 (mul_le_mul_right (le_max_left _ _) _)
  · exact le_trans h2 (mul_le_mul_right (le_max_right _ _) _)

theorem weighted_tau_exchange_pairs {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hs : s 0 + s 1 + s 2 + s 3 = 0) (hNonzero : ∀ i, s i ≠ 0)
    (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0) :
    s 0 * normalizedLogDerivRatio D s = s 2 * normalizedLogDerivRatio D (swapPairs3 s) + (s 2 + s 3) := by
  have h0 : s 0 = -(s 1 + s 2 + s 3) := by linear_combination hs
  have hD0 : D (s 0) = -(D (s 1) + D (s 2) + D (s 3)) := by
    rw [h0, map_neg, map_add, map_add]
  have hs0 : s 1 + s 2 + s 3 ≠ 0 := by
    intro h; apply hNonzero 0; rw [h0, h, neg_zero]
  have hs1 := hNonzero 1
  have hNotLt12 := hNonzero 2
  have hEntryThree := hNonzero 3
  simp only [normalizedLogDerivRatio, lam, logDeriv2, swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Derivation.leibniz_div,
    smul_eq_mul]
  rw [hD0, h0]
  generalize s 1 = a at *
  generalize s 2 = b at *
  generalize s 3 = c at *
  generalize D a = A at *
  generalize D b = B at *
  generalize D c = C at *
  have hl' : a * C - c * A ≠ 0 := by intro h; apply hl; linear_combination -h
  field_simp
  ring

theorem max_val_exchange_pairs {F : Type} [Field F] (w : Valuation F Γ) (s : Fin 4 → F) :
    maxCoordValuation w (swapPairs3 s) = maxCoordValuation w s := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp only [swapPairs3] <;> exact entry_val_le_max w s _
  · refine Finset.sup_le fun i _ => ?_
    have h := entry_val_le_max w (swapPairs3 s)
    fin_cases i
    · simpa [swapPairs3] using h 2
    · simpa [swapPairs3] using h 3
    · simpa [swapPairs3] using h 0
    · simpa [swapPairs3] using h 1

theorem tau_pow_seven_le_of_exchanged_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (Θ : Γ) (hs : s 0 + s 1 + s 2 + s 3 = 0)
    (hNonzero : ∀ i, s i ≠ 0) (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0)
    (h0 : w (s 0) = maxCoordValuation w s) (h1 : w (s 1) = maxCoordValuation w s) (h23 : w (s 2) ≤ w (s 3))
    (h3 : w (s 3) ≤ w (s 1)) (hH : LocalRadiusBounds D w δ (swapPairs3 s) Θ) :
    w (normalizedLogDerivRatio D s) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hNonzero i)
  obtain ⟨-, hY, hT, -, -⟩ := hH (by rw [max_val_exchange_pairs]; exact h1)
  have hY' : w ((s 2 + s 3) / s 1) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := hY
  have hT' : w (s 2 / s 3) * w (normalizedLogDerivRatio D (swapPairs3 s)) ^ 7 ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (s 3 / s 1) ^ 3) (Θ ^ 7) := by
    rw [← map_pow, ← map_mul]; exact hT
  clear hY hT
  set X := w (s 3 / s 1) with hValEqTerm
  set R := w (s 2 / s 3) with hRAux
  set T := w (normalizedLogDerivRatio D (swapPairs3 s)) with hStepAux3
  set Y := w ((s 2 + s 3) / s 1) with hYBound7
  set M := max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) with hM
  have hNe85 : X ≠ 0 := by rw [hValEqTerm, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have hX1 : X ≤ 1 := by
    rw [hValEqTerm, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 1))]; exact h3
  have hR1 : R ≤ 1 := by
    rw [hRAux, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 3))]; exact h23
  have hExchange3 := weighted_tau_exchange_pairs D s hs hNonzero hl
  have e : normalizedLogDerivRatio D s = s 2 / s 3 * (s 3 / s 1) * normalizedLogDerivRatio D (swapPairs3 s) * (s 1 / s 0) +
      (s 2 + s 3) / s 1 * (s 1 / s 0) := by
    have := hNonzero 0; have := hNonzero 1; have := hNonzero 3
    field_simp
    linear_combination hExchange3
  have hValEq61 : w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
  have hle : w (normalizedLogDerivRatio D s) ≤ max (R * X * T) Y := by
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max (le_of_eq ?_) (le_of_eq ?_)) <;>
      simp only [map_mul, hValEq61, mul_one] <;> rfl
  have hP : (R * X * T) ^ 7 ≤ M := by
    have e2 : (R * X * T) ^ 7 = R ^ 6 * (X ^ 7 * (R * T ^ 7)) := by
      rw [mul_pow, mul_pow, pow_succ R 6]
      rw [mul_assoc, mul_assoc, mul_left_comm (X ^ 7), ← mul_assoc R]
    rw [e2]
    refine le_trans (mul_le_of_le_one_left' (pow_le_one' hR1 6)) ?_
    rcases le_max_iff.1 hT' with h | h
    · refine le_trans (mul_le_mul_right h _) ?_
      have hValFactor : X ^ 7 * (w 2 ^ 7 * Θ ^ 4 / X ^ 3) = w 2 ^ 7 * Θ ^ 4 * X ^ 4 := by
        rw [show X ^ 7 = X ^ 4 * X ^ 3 by rw [← pow_add], mul_comm, mul_comm (X ^ 4),
          ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 3 hNe85)]
      rw [hValFactor]
      exact le_trans (mul_le_of_le_one_right' (pow_le_one' hX1 4)) (le_max_left _ _)
    · refine le_trans (mul_le_mul_right h _) ?_
      exact le_trans (mul_le_of_le_one_left' (pow_le_one' hX1 7)) (le_max_right _ _)
  calc w (normalizedLogDerivRatio D s) ^ 7 ≤ (max (R * X * T) Y) ^ 7 := pow_le_pow_left' hle 7
    _ ≤ M := by
      rcases le_total (R * X * T) Y with h | h
      · rw [max_eq_right h]; exact hY'
      · rw [max_eq_left h]; exact hP

theorem fourth_lt_of_seventh_le {a m Θ : Γ} (h : a ^ 7 ≤ m) (hm : m ^ 4 < Θ ^ 14) : a ^ 4 < Θ ^ 2 := by
  apply lt_of_pow_lt_pow_left₀ 7 zero_le
  rw [← pow_mul, ← pow_mul]
  calc a ^ (4 * 7) = (a ^ 7) ^ 4 := by rw [← pow_mul, mul_comm]
    _ ≤ m ^ 4 := pow_le_pow_left' h 4
    _ < Θ ^ (2 * 7) := hm

theorem mul_lt_self_of_left_lt_one {c x : Γ} (hc : c < 1) (hx : x ≠ 0) : c * x < x := by
  have h := mul_lt_mul_of_pos_right hc (zero_lt_iff.2 hx)
  rwa [one_mul] at h

theorem max_seventh_fourth_lt_theta_pow {t Θ : Γ} (hΘ : Θ ≠ 0) (hThetaLt : Θ < 1) (ht : t < 1) :
    (max (t ^ 7 * Θ ^ 4) (Θ ^ 7)) ^ 4 < Θ ^ 14 := by
  have hThetaPowNe : Θ ^ 14 ≠ 0 := pow_ne_zero _ hΘ
  rcases le_total (t ^ 7 * Θ ^ 4) (Θ ^ 7) with h | h
  · rw [max_eq_right h, ← pow_mul, show 7 * 4 = 14 + 14 by norm_num, pow_add]
    exact mul_lt_self_of_left_lt_one (pow_lt_one₀ zero_le hThetaLt (by norm_num)) hThetaPowNe
  · rw [max_eq_left h, mul_pow, ← pow_mul, ← pow_mul,
      show 4 * 4 = 2 + 14 by norm_num, pow_add, ← mul_assoc]
    apply mul_lt_self_of_left_lt_one _ hThetaPowNe
    have h1 : t ^ (7 * 4) < 1 := pow_lt_one₀ zero_le ht (by norm_num)
    have h2 : Θ ^ 2 ≤ 1 := pow_le_one₀ zero_le (le_of_lt hThetaLt)
    calc t ^ (7 * 4) * Θ ^ 2 ≤ t ^ (7 * 4) := mul_le_of_le_one_right' h2
      _ < 1 := h1

theorem max_fourteenth_fourth_lt_theta_pow {t Θ : Γ} (hΘ : Θ ≠ 0) (hThetaLt : Θ < 1) (ht : t < 1) :
    (max (t ^ 14 * Θ ^ 8) (Θ ^ 14)) ^ 4 < Θ ^ 14 := by
  have hThetaPowNe : Θ ^ 14 ≠ 0 := pow_ne_zero _ hΘ
  rcases le_total (t ^ 14 * Θ ^ 8) (Θ ^ 14) with h | h
  · rw [max_eq_right h, ← pow_mul, show 14 * 4 = 42 + 14 by norm_num, pow_add]
    exact mul_lt_self_of_left_lt_one (pow_lt_one₀ zero_le hThetaLt (by norm_num)) hThetaPowNe
  · rw [max_eq_left h, mul_pow, ← pow_mul, ← pow_mul,
      show 8 * 4 = 18 + 14 by norm_num, pow_add, ← mul_assoc]
    apply mul_lt_self_of_left_lt_one _ hThetaPowNe
    have h1 : t ^ (14 * 4) < 1 := pow_lt_one₀ zero_le ht (by norm_num)
    have h2 : Θ ^ 18 ≤ 1 := pow_le_one₀ zero_le (le_of_lt hThetaLt)
    calc t ^ (14 * 4) * Θ ^ 18 ≤ t ^ (14 * 4) := mul_le_of_le_one_right' h2
      _ < 1 := h1

theorem lam_exchange_pairs {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (h1 : s 1 ≠ 0) (h3 : s 3 ≠ 0) : lam D (swapPairs3 s) = -lam D s := by
  have hPermOneEqThree : swapPairs3 s 1 = s 3 := rfl
  have hPermThreeEqOne : swapPairs3 s 3 = s 1 := rfl
  simp only [lam, logDeriv2]
  rw [hPermOneEqThree, hPermThreeEqOne]
  simp only [Derivation.leibniz_div, smul_eq_mul]
  generalize s 1 = a at *
  generalize s 3 = c at *
  generalize D a = A
  generalize D c = C
  field_simp
  ring

theorem val_seven_eq_one_via_eight {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) : w 7 = 1 := by
  have hMulLe33 : w 8 < w (-1) := by
    rw [Valuation.map_neg, map_one, show (8 : F) = 2 ^ 3 by norm_num, map_pow]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have := Valuation.map_add_eq_of_lt_left w hMulLe33
  rwa [show (-1 + 8 : F) = 7 by norm_num, Valuation.map_neg, map_one] at this

theorem product_fourth_lt_of_weighted_bound {R X Z Θ t : Γ} (hR1 : R ≤ 1) (hX1 : X ≤ 1)
    (hz : R * X ^ 2 * Z ^ 4 ≤ t ^ 4 * Θ ^ 2) (ht : t < 1) (hΘ : Θ ≠ 0) :
    (R * X * Z) ^ 4 < Θ ^ 2 := by
  calc (R * X * Z) ^ 4 = R ^ 3 * X ^ 2 * (R * X ^ 2 * Z ^ 4) := by
        rw [mul_pow, mul_pow, pow_succ R 3, show X ^ 4 = X ^ 2 * X ^ 2 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ ≤ R * X ^ 2 * Z ^ 4 := mul_le_of_le_one_left'
        (mul_le_one' (pow_le_one' hR1 3) (pow_le_one' hX1 2))
    _ ≤ t ^ 4 * Θ ^ 2 := hz
    _ < Θ ^ 2 := mul_lt_self_of_left_lt_one (pow_lt_one₀ zero_le ht (by norm_num)) (pow_ne_zero _ hΘ)

theorem product_fourth_lt_of_seventh_bound {R X T Θ t : Γ} (hR1 : R ≤ 1) (hX1 : X ≤ 1) (hNe85 : X ≠ 0)
    (hT : R * T ^ 7 ≤ max (t ^ 7 * Θ ^ 4 / X ^ 3) (Θ ^ 7)) (ht : t < 1) (hΘ : Θ ≠ 0)
    (hThetaLt : Θ < 1) : (R * X * T ^ 2) ^ 4 < Θ ^ 2 := by
  refine fourth_lt_of_seventh_le ?_ (max_fourteenth_fourth_lt_theta_pow hΘ hThetaLt ht)
  calc (R * X * T ^ 2) ^ 7 = R ^ 5 * (X ^ 7 * (R * T ^ 7) ^ 2) := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_pow, ← pow_mul,
          show R ^ 7 = R ^ 5 * R ^ 2 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ ≤ X ^ 7 * (R * T ^ 7) ^ 2 := mul_le_of_le_one_left' (pow_le_one' hR1 5)
    _ ≤ max (t ^ 14 * Θ ^ 8) (Θ ^ 14) := by
        rcases le_max_iff.1 hT with h | h
        · refine le_trans (mul_le_mul_right (pow_le_pow_left' h 2) _) ?_
          have hPowerProductSimplify : X ^ 7 * (t ^ 7 * Θ ^ 4 / X ^ 3) ^ 2 = X * (t ^ 14 * Θ ^ 8) := by
            rw [div_pow, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul,
              show X ^ 7 = X * X ^ (3 * 2) by rw [← pow_succ'], mul_assoc,
              mul_div_cancel₀ _ (pow_ne_zero _ hNe85)]
          rw [hPowerProductSimplify]
          exact le_trans (mul_le_of_le_one_left' hX1) (le_max_left _ _)
        · refine le_trans (mul_le_mul_right (pow_le_pow_left' h 2) _) ?_
          rw [← pow_mul]
          exact le_trans (mul_le_of_le_one_left' (pow_le_one' hX1 7)) (le_max_right _ _)

theorem z_fourth_lt_of_exchanged_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (Θ : Γ) (hs : s 0 + s 1 + s 2 + s 3 = 0)
    (hNonzero : ∀ i, s i ≠ 0) (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0)
    (h0 : w (s 0) = maxCoordValuation w s) (h1 : w (s 1) = maxCoordValuation w s) (h23 : w (s 2) ≤ w (s 3))
    (h3 : w (s 3) ≤ w (s 1)) (hH : LocalRadiusBounds D w δ (swapPairs3 s) Θ) (hΘ : Θ ≠ 0) (hThetaLt : Θ < 1)
    (h2 : w 2 < 1) (hz : derivativeFourthPowerValue D w (swapPairs3 s) ≤ w 2 ^ 4 * Θ ^ 2) :
    w (quadraticCorrection2 D s 1) ^ 4 < Θ ^ 2 := by
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hNonzero i)
  have hs0 := hNonzero 0
  have hs1 := hNonzero 1
  have hNotLt12 := hNonzero 2
  have hEntryThree := hNonzero 3
  obtain ⟨-, -, hT, -, -⟩ := hH (by rw [max_val_exchange_pairs]; exact h1)
  have hT' : w (s 2 / s 3) * w (normalizedLogDerivRatio D (swapPairs3 s)) ^ 7 ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (s 3 / s 1) ^ 3) (Θ ^ 7) := by
    rw [← map_pow, ← map_mul]; exact hT
  clear hT
  set c : F := if w (s 2) < w (s 3) then 1 / 7 else 1 with hc
  have hz' : w (s 2 / s 3) * w (s 3 / s 1) ^ 2 * w (quadraticCorrection2 D (swapPairs3 s) c) ^ 4 ≤ w 2 ^ 4 * Θ ^ 2 := by
    have e : s 2 * s 3 * s 1 * quadraticCorrection2 D (swapPairs3 s) c ^ 4 / s 0 ^ 3 =
        s 2 / s 3 * (s 3 / s 1) ^ 2 * quadraticCorrection2 D (swapPairs3 s) c ^ 4 * (s 1 / s 0) ^ 3 := by
      field_simp
    have hValEq61 : w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
    have hz2 : derivativeFourthPowerValue D w (swapPairs3 s) = w (s 2 * s 3 * s 1 * quadraticCorrection2 D (swapPairs3 s) c ^ 4 / s 0 ^ 3) := rfl
    rw [hz2, e, map_mul, map_pow w (s 1 / s 0), hValEq61, one_pow, mul_one, map_mul, map_mul,
      map_pow, map_pow] at hz
    exact hz
  have hNonzero72 : lam D s ≠ 0 := by
    intro hFirstMax2
    apply hl
    have : D (s 1 / s 3) = 0 := by
      have h' : D (s 1 / s 3) / (s 1 / s 3) = 0 := hFirstMax2
      rcases div_eq_zero_iff.1 h' with h'' | h''
      · exact h''
      · exact absurd h'' (div_ne_zero hs1 hEntryThree)
    rw [Derivation.leibniz_div, smul_eq_mul] at this
    rcases mul_eq_zero.1 this with h'' | h''
    · exact absurd h'' (pow_ne_zero _ (inv_ne_zero hEntryThree))
    · simpa [smul_eq_mul] using h''
  have hwr := scaled_z_one_exchange_pairs D s hs hNonzero hl
  rw [lam_exchange_pairs D s hs1 hEntryThree] at hwr
  have e2 : quadraticCorrection2 D (swapPairs3 s) 1 = quadraticCorrection2 D (swapPairs3 s) c + (1 - c) * normalizedLogDerivRatio D (swapPairs3 s) ^ 2 := by
    simp only [quadraticCorrection2]; ring
  have hk : s 0 * quadraticCorrection2 D s 1 + s 2 * quadraticCorrection2 D (swapPairs3 s) 1 = 0 := by
    have hProdZero8 : (s 1 * s 3 * lam D s ^ 3) * (s 0 * quadraticCorrection2 D s 1 + s 2 * quadraticCorrection2 D (swapPairs3 s) 1) = 0 := by
      linear_combination hwr
    rcases mul_eq_zero.1 hProdZero8 with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hs1 hEntryThree) (pow_ne_zero _ hNonzero72))
    · exact h
  have hValFactor : quadraticCorrection2 D s 1 = -(s 2 / s 3 * (s 3 / s 1) * (s 1 / s 0)) *
      (quadraticCorrection2 D (swapPairs3 s) c + (1 - c) * normalizedLogDerivRatio D (swapPairs3 s) ^ 2) := by
    rw [← e2, show s 2 / s 3 * (s 3 / s 1) * (s 1 / s 0) = s 2 / s 0 by field_simp]
    field_simp
    linear_combination hk
  have hValEq61 : w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
  set X := w (s 3 / s 1) with hValEqTerm
  set R := w (s 2 / s 3) with hRAux
  set T := w (normalizedLogDerivRatio D (swapPairs3 s)) with hStepAux3
  set Z := w (quadraticCorrection2 D (swapPairs3 s) c) with hZProp2
  have hNe85 : X ≠ 0 := by rw [hValEqTerm, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have hX1 : X ≤ 1 := by
    rw [hValEqTerm, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 1))]; exact h3
  have hR1 : R ≤ 1 := by
    rw [hRAux, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 3))]; exact h23
  have hc1 : w (1 - c) ≤ 1 := by
    rw [hc]
    split_ifs
    · have h7 := val_seven_eq_one_via_eight w h2
      have hSevenNe : (7 : F) ≠ 0 := by
        intro h; rw [h, map_zero] at h7; exact zero_ne_one h7
      refine le_trans (Valuation.map_sub _ _ _) (max_le (le_of_eq (map_one w)) (le_of_eq ?_))
      rw [map_div₀, map_one, h7, div_one]
    · rw [sub_self, map_zero]; exact zero_le
  have hle : w (quadraticCorrection2 D s 1) ≤ max (R * X * Z) (R * X * T ^ 2) := by
    rw [hValFactor, map_mul, Valuation.map_neg, map_mul, map_mul, hValEq61, mul_one]
    refine le_trans (mul_le_mul_right (Valuation.map_add _ _ _) _) ?_
    rcases le_total (w (quadraticCorrection2 D (swapPairs3 s) c)) (w ((1 - c) * normalizedLogDerivRatio D (swapPairs3 s) ^ 2)) with h | h
    · rw [max_eq_right h]
      refine le_trans ?_ (le_max_right _ _)
      rw [map_mul, map_pow]
      exact mul_le_mul_right (mul_le_of_le_one_left' hc1) _
    · rw [max_eq_left h]; exact le_max_left _ _
  have hEight6 : w 8 < 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)
  have hA : (R * X * Z) ^ 4 < Θ ^ 2 := product_fourth_lt_of_weighted_bound hR1 hX1 hz' h2 hΘ
  have hB : (R * X * T ^ 2) ^ 4 < Θ ^ 2 := product_fourth_lt_of_seventh_bound hR1 hX1 hNe85 hT' h2 hΘ hThetaLt
  calc w (quadraticCorrection2 D s 1) ^ 4 ≤ (max (R * X * Z) (R * X * T ^ 2)) ^ 4 := pow_le_pow_left' hle 4
    _ < Θ ^ 2 := by
      rcases le_total (R * X * Z) (R * X * T ^ 2) with h | h
      · rw [max_eq_right h]; exact hB
      · rw [max_eq_left h]; exact hA

theorem sorted_candidate_entry_ne_zero {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hNonzero : ∀ i, u i ≠ 0) (hb : b ∈ [u, swapPairs3 u]) (i : Fin 4) : orderWithinPairs w b i ≠ 0 := by
  have hb' : ∀ j, b j ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hNonzero
    · rw [List.mem_singleton.1 h]; intro j; fin_cases j <;> exact hNonzero _
  unfold orderWithinPairs
  exact hb' _

theorem exchange_pairs_involutive2 {F : Type} (s : Fin 4 → F) : swapPairs3 (swapPairs3 s) = s := by
  funext i; fin_cases i <;> rfl

theorem cross_deriv_ne_zero_of_lam_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hl : lam D s ≠ 0) : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0 := by
  intro h; apply hl
  simp only [lam, logDeriv2, Derivation.leibniz_div, smul_eq_mul, h, mul_zero, zero_div]

theorem max_fourth_lt {a b c : Γ} (ha : a ^ 4 < c) (hb : b ^ 4 < c) : (max a b) ^ 4 < c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem z_fourth_lt_of_direct_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (Θ : Γ) (hNonzero : ∀ i, s i ≠ 0)
    (h0 : w (s 0) = maxCoordValuation w s) (h1 : w (s 1) = maxCoordValuation w s) (h23 : w (s 2) ≤ w (s 3))
    (h3 : w (s 3) ≤ w (s 1)) (h2 : w 2 < 1) (hΘ : Θ ≠ 0) (hz : derivativeFourthPowerValue D w s ≤ w 2 ^ 4 * Θ ^ 2) :
    w (quadraticCorrection2 D s 1) ^ 4 < Θ ^ 2 := by
  have hs0 := hNonzero 0
  have hs1 := hNonzero 1
  have hNotLt12 := hNonzero 2
  have hEntryThree := hNonzero 3
  have hc : ¬ w (s 0) < w (s 1) := by rw [h0, h1]; exact lt_irrefl _
  have hz2 : derivativeFourthPowerValue D w s = w (s 0 * s 1 * s 3 * quadraticCorrection2 D s 1 ^ 4 / s 2 ^ 3) := by
    simp only [derivativeFourthPowerValue, hc, ite_false]
  have e : quadraticCorrection2 D s 1 ^ 4 = s 0 * s 1 * s 3 * quadraticCorrection2 D s 1 ^ 4 / s 2 ^ 3 *
      (s 2 ^ 3 / (s 0 * s 1 * s 3)) := by
    field_simp
  have hTwoValNe4 : w (s 2) ≤ w (s 0) := by rw [h0, ← h1]; exact le_trans h23 h3
  have h21 : w (s 2) ≤ w (s 1) := le_trans h23 h3
  have hq : w (s 2 ^ 3 / (s 0 * s 1 * s 3)) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2
      (mul_ne_zero (mul_ne_zero hs0 hs1) hEntryThree))), map_pow, map_mul, map_mul]
    calc w (s 2) ^ 3 = w (s 2) * w (s 2) * w (s 2) := by rw [pow_succ, pow_two]
      _ ≤ w (s 0) * w (s 1) * w (s 3) := mul_le_mul' (mul_le_mul' hTwoValNe4 h21) h23
  have hEight6 : w 8 < 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)
  calc w (quadraticCorrection2 D s 1) ^ 4 = w (quadraticCorrection2 D s 1 ^ 4) := (map_pow _ _ _).symm
    _ = w (s 0 * s 1 * s 3 * quadraticCorrection2 D s 1 ^ 4 / s 2 ^ 3) * w (s 2 ^ 3 / (s 0 * s 1 * s 3)) := by
        conv_lhs => rw [e]
        rw [map_mul]
    _ ≤ w (s 0 * s 1 * s 3 * quadraticCorrection2 D s 1 ^ 4 / s 2 ^ 3) := mul_le_of_le_one_right' hq
    _ ≤ w 2 ^ 4 * Θ ^ 2 := by rw [← hz2]; exact hz
    _ < Θ ^ 2 := mul_lt_self_of_left_lt_one (pow_lt_one₀ zero_le h2 (by norm_num)) (pow_ne_zero _ hΘ)

theorem weighted_y_val_eq_of_sort_fixed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (S : DirectionalValuationSystem 2 K F D) {L Θ : Γ} (hN : UniformValuationHypotheses u S L Θ) (hDataZ : UniformFourthPowerBound u S Θ) (hY : DeltaMaximumBounds u S Θ)
    {b : Fin 4 → F} (hb : b ∈ [u, swapPairs3 u]) (hmax : orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b = maxSwappedBound D S.projectedUnitValuation S.δ0 u)
    (d : S.Dir) (h3 : ¬ S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 3) = maxCoordValuation S.projectedUnitValuation u) (hs : orderWithinPairs (S.w d) b = orderWithinPairs S.projectedUnitValuation b) :
    S.w d (orderWithinPairs (S.w d) b 0 * orderWithinPairs (S.w d) b 1 * mixedQuadraticCorrection D (S.δ d) (orderWithinPairs (S.w d) b)
      (if S.w d (orderWithinPairs (S.w d) b 0) < S.w d (orderWithinPairs (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (orderWithinPairs S.projectedUnitValuation b 0 * orderWithinPairs S.projectedUnitValuation b 1 * mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b)
      (if S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) then 1 / 7 else 0) ^ 4) := by
  have hsum : ∑ i, u i = 0 := hu.eq
  obtain ⟨-, -, hcd, hc0⟩ := first_pair_fixed_of_last_not_max S u b hsum hb hu.ne h3 d
  simp only [hcd, hc0, ite_false]
  rw [hs]
  have hsne : ∀ i, orderWithinPairs S.projectedUnitValuation b i ≠ 0 := sorted_candidate_entry_ne_zero S.projectedUnitValuation u b hu.ne hb
  have hSumZero20 : orderWithinPairs S.projectedUnitValuation b 0 + orderWithinPairs S.projectedUnitValuation b 1 + orderWithinPairs S.projectedUnitValuation b 2 + orderWithinPairs S.projectedUnitValuation b 3 = 0 := by
    have := sorted_candidate_sum_eq_zero S.projectedUnitValuation u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, hLastLt⟩ := first_pair_max_of_last_not_max S.projectedUnitValuation u b hsum hb h3
  have hA : maxCoordValuation S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b) = maxCoordValuation S.projectedUnitValuation u := max_val_sorted_candidate S.projectedUnitValuation u b hb
  obtain ⟨-, h23⟩ := sort_pairs_val_le S.projectedUnitValuation b
  have hMemList : u ∈ [u, swapPairs3 u] := by simp
  have hSwapData : LocalRadiusBounds D S.projectedUnitValuation S.δ0 (swapPairs3 (orderWithinPairs S.projectedUnitValuation b)) Θ ∧ lam D (orderWithinPairs S.projectedUnitValuation b) ≠ 0 ∧
      (orderedPairBound D S.projectedUnitValuation u = derivativeFourthPowerValue D S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b) ∨
        orderedPairBound D S.projectedUnitValuation u = derivativeFourthPowerValue D S.projectedUnitValuation (swapPairs3 (orderWithinPairs S.projectedUnitValuation b))) := by
    obtain ⟨hFirstNe2, -, -, -, -, ⟨hLam4, -, hFilterBound, hFiltLast⟩, -⟩ := hN
    have hNonzero72 : lam D (orderWithinPairs S.projectedUnitValuation u) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hLam4; exact hFirstNe2 hLam4.symm
    have hNormalizedCases : orderedPairBound D S.projectedUnitValuation u = derivativeFourthPowerValue D S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation u) ∨
        orderedPairBound D S.projectedUnitValuation u = derivativeFourthPowerValue D S.projectedUnitValuation (swapPairs3 (orderWithinPairs S.projectedUnitValuation u)) := by
      unfold orderedPairBound; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact ⟨hFiltLast, hNonzero72, hNormalizedCases⟩
    · rw [List.mem_singleton.1 h, sort_pairs_exchange_pairs, exchange_pairs_involutive2,
        lam_exchange_pairs D _ (sorted_candidate_entry_ne_zero S.projectedUnitValuation u u hu.ne hMemList 1)
          (sorted_candidate_entry_ne_zero S.projectedUnitValuation u u hu.ne hMemList 3)]
      exact ⟨hFilterBound, neg_ne_zero.2 hNonzero72, hNormalizedCases.symm⟩
  set s := orderWithinPairs S.projectedUnitValuation b with hs2
  have hFirstMax2 : S.projectedUnitValuation (s 0) = maxCoordValuation S.projectedUnitValuation s := by rw [hA]; exact t0
  have hSecondMax3 : S.projectedUnitValuation (s 1) = maxCoordValuation S.projectedUnitValuation s := by rw [hA]; exact t1
  have h31 : S.projectedUnitValuation (s 3) ≤ S.projectedUnitValuation (s 1) := by rw [t1]; exact le_of_lt hLastLt
  obtain ⟨-, -, hThetaNe20, -, hThetaLtOne2, -, -⟩ := hN
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hTwoLt7 : S.projectedUnitValuation 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have hThetaLt : Θ < 1 := hThetaLtOne2
  have hl := cross_deriv_ne_zero_of_lam_ne_zero D s hSwapData.2.1
  have htA : S.projectedUnitValuation (normalizedLogDerivRatio D s) ^ 4 < Θ ^ 2 := fourth_lt_of_seventh_le
    (tau_pow_seven_le_of_exchanged_bound D S.projectedUnitValuation S.δ0 s Θ hSumZero20 hsne hl hFirstMax2 hSecondMax3 h23 h31 hSwapData.1)
    (max_seventh_fourth_lt_theta_pow hThetaNe20 hThetaLt hTwoLt7)
  have hFourLt3 : S.projectedUnitValuation (quadraticCorrection2 D s 1) ^ 4 < Θ ^ 2 := by
    rcases hSwapData.2.2 with h | h
    · exact z_fourth_lt_of_direct_bound D S.projectedUnitValuation s Θ hsne hFirstMax2 hSecondMax3 h23 h31 hTwoLt7 hThetaNe20 (by rw [← h]; exact hDataZ.1)
    · exact z_fourth_lt_of_exchanged_bound D S.projectedUnitValuation S.δ0 s Θ hSumZero20 hsne hl hFirstMax2 hSecondMax3 h23 h31 hSwapData.1 hThetaNe20 hThetaLt hTwoLt7
        (by rw [← h]; exact hDataZ.1)
  have hTermLeOne : S.projectedUnitValuation (normalizedLogDerivRatio D s) ≤ 1 := le_of_lt (lt_of_pow_lt_pow_left₀ 4 zero_le
    (by rw [one_pow]; exact lt_trans htA (pow_lt_one₀ zero_le hThetaLt (by norm_num))))
  have hDerivTermEq : D (normalizedLogDerivRatio D s) / lam D s = quadraticCorrection2 D s 1 - normalizedLogDerivRatio D s - normalizedLogDerivRatio D s ^ 2 := by simp only [quadraticCorrection2]; ring
  have hDerivSmall2 : S.projectedUnitValuation (D (normalizedLogDerivRatio D s) / lam D s) ^ 4 < Θ ^ 2 := by
    rw [hDerivTermEq]
    have hsq : S.projectedUnitValuation (normalizedLogDerivRatio D s ^ 2) ≤ S.projectedUnitValuation (normalizedLogDerivRatio D s) := by
      rw [map_pow, pow_two]; exact mul_le_of_le_one_left' hTermLeOne
    have hle : S.projectedUnitValuation (quadraticCorrection2 D s 1 - normalizedLogDerivRatio D s - normalizedLogDerivRatio D s ^ 2) ≤ max (S.projectedUnitValuation (quadraticCorrection2 D s 1)) (S.projectedUnitValuation (normalizedLogDerivRatio D s)) :=
      le_trans (Valuation.map_sub _ _ _) (max_le (Valuation.map_sub _ _ _)
        (le_trans hsq (le_max_right _ _)))
    exact lt_of_le_of_lt (pow_le_pow_left' hle 4) (max_fourth_lt hFourLt3 htA)
  have hM : (max (S.projectedUnitValuation (normalizedLogDerivRatio D s)) (S.projectedUnitValuation (D (normalizedLogDerivRatio D s) / lam D s))) ^ 4 < Θ ^ 2 :=
    max_fourth_lt htA hDerivSmall2
  have hnA : maxCoordValuation S.projectedUnitValuation s ≠ 0 := by
    rw [← hFirstMax2]; exact (Valuation.ne_zero_iff _).2 (hsne 0)
  have hyc : S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≤ S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 s 0) ^ 4 := by
    have h1 := hY.1
    rw [← hmax] at h1
    have e : orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b = S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 s 0) ^ 4 := by
      show S.projectedUnitValuation (s 0 * s 1 * mixedQuadraticCorrection D S.δ0 s (if S.projectedUnitValuation (s 0) < S.projectedUnitValuation (s 1) then 1 / 7 else 0) ^ 4) /
        maxCoordValuation S.projectedUnitValuation s ^ 2 = _
      simp only [hc0, ite_false]
      rw [map_mul, map_mul, map_pow, hFirstMax2, hSecondMax3, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hnA)]
    rwa [e] at h1
  have hBaseTwoNeZero3 : S.projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).2 hTwoNe2
  have hlt : S.projectedUnitValuation 2 * max (S.projectedUnitValuation (normalizedLogDerivRatio D s)) (S.projectedUnitValuation (D (normalizedLogDerivRatio D s) / lam D s)) <
      S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 s 0) := by
    apply lt_of_pow_lt_pow_left₀ 4 zero_le
    rw [mul_pow]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hM (zero_lt_iff.2 (pow_ne_zero 4 hBaseTwoNeZero3))) hyc
  have hPointErr := point_y_zero_direction_error_le S d s (hsne 1) (hsne 3) hSwapData.2.1
  have hYNeZero3 : mixedQuadraticCorrection D S.δ0 s 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hlt; exact not_lt_of_ge zero_le hlt
  have hx : s 0 * s 1 ≠ 0 := mul_ne_zero (hsne 0) (hsne 1)
  by_cases hDiffEq12 : mixedQuadraticCorrection D (S.δ d) s 0 - mixedQuadraticCorrection D S.δ0 s 0 = 0
  · rw [sub_eq_zero.1 hDiffEq12]
  · exact mul_fourth_val_eq_of_dim_sub_lt S d (s 0 * s 1) (mixedQuadraticCorrection D (S.δ d) s 0) (mixedQuadraticCorrection D S.δ0 s 0) hx hYNeZero3
      (dim_lt_of_lt_of_order_eq2 ((Valuation.ne_zero_iff _).2 hDiffEq12) ((Valuation.ne_zero_iff _).2 hYNeZero3)
        (by rw [S.real2, S.real2]) (lt_of_le_of_lt hPointErr hlt))

theorem sort_pairs_last_entries {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    orderWithinPairs w b 2 = (if w (b 3) < w (b 2) then b 3 else b 2) ∧
      orderWithinPairs w b 3 = (if w (b 3) < w (b 2) then b 2 else b 3) := by
  unfold orderWithinPairs; split_ifs <;> simp [Equiv.swap_apply_def]

theorem swap_last_of_first_fixed_sort_ne {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (b : Fin 4 → F) (hNonzero : ∀ i, b i ≠ 0) (d : S.Dir)
    (h0 : orderWithinPairs (S.w d) b 0 = orderWithinPairs S.projectedUnitValuation b 0) (h1 : orderWithinPairs (S.w d) b 1 = orderWithinPairs S.projectedUnitValuation b 1)
    (hs : orderWithinPairs (S.w d) b ≠ orderWithinPairs S.projectedUnitValuation b) :
    S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 2) = S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 3) ∧
      S.w d (orderWithinPairs S.projectedUnitValuation b 3) < S.w d (orderWithinPairs S.projectedUnitValuation b 2) ∧
      orderWithinPairs (S.w d) b = orderWithinPairs S.projectedUnitValuation b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4)) := by
  have hlt : ∀ {i j : Fin 4}, S.projectedUnitValuation (b i) < S.projectedUnitValuation (b j) → S.w d (b i) < S.w d (b j) := by
    intro i j h
    apply lt_of_dim_lt2 ((Valuation.ne_zero_iff _).2 (hNonzero j))
    rw [S.size, S.size]
    exact dim_lt_of_lt_of_order_eq2 ((Valuation.ne_zero_iff _).2 (hNonzero i)) ((Valuation.ne_zero_iff _).2 (hNonzero j))
      (by rw [S.real2, S.real2]) h
  obtain ⟨d2, d3⟩ := sort_pairs_last_entries (S.w d) b
  obtain ⟨c2, hCThree⟩ := sort_pairs_last_entries S.projectedUnitValuation b
  have key : ¬ S.projectedUnitValuation (b 3) < S.projectedUnitValuation (b 2) ∧ S.w d (b 3) < S.w d (b 2) := by
    by_contra hc
    apply hs
    have hReindexLastPairEq : orderWithinPairs (S.w d) b 2 = orderWithinPairs S.projectedUnitValuation b 2 ∧ orderWithinPairs (S.w d) b 3 = orderWithinPairs S.projectedUnitValuation b 3 := by
      rw [d2, d3, c2, hCThree]
      by_cases hc0 : S.projectedUnitValuation (b 3) < S.projectedUnitValuation (b 2)
      · simp [hc0, hlt hc0]
      · have hcd : ¬ S.w d (b 3) < S.w d (b 2) := fun h => hc ⟨hc0, h⟩
        simp [hc0, hcd]
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact hReindexLastPairEq.1
    · exact hReindexLastPairEq.2
  obtain ⟨hc0, hcd⟩ := key
  have hVal01_3 : S.projectedUnitValuation (b 2) = S.projectedUnitValuation (b 3) := by
    rcases lt_or_eq_of_le (not_lt.1 hc0) with h | h
    · exact absurd (hlt h) (not_lt.2 (le_of_lt hcd))
    · exact h
  rw [c2, hCThree]
  simp only [hc0, ite_false]
  refine ⟨hVal01_3, hcd, ?_⟩
  funext i
  fin_cases i
  · simpa [Equiv.swap_apply_def] using h0
  · simpa [Equiv.swap_apply_def] using h1
  · simp [d2, hCThree, hc0, hcd]
  · simp [d3, c2, hc0, hcd]

theorem bounds_of_last_not_max {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (S : DirectionalValuationSystem 2 K F D) {L Θ : Γ} (hN : UniformValuationHypotheses u S L Θ) (hDataZ : UniformFourthPowerBound u S Θ) (hY : DeltaMaximumBounds u S Θ)
    {b : Fin 4 → F} (hb : b ∈ [u, swapPairs3 u]) (hmax : orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b = maxSwappedBound D S.projectedUnitValuation S.δ0 u)
    (h3 : ¬ S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 3) = maxCoordValuation S.projectedUnitValuation u) :
    LocalRadiusBounds D S.projectedUnitValuation S.δ0 (swapPairs3 (orderWithinPairs S.projectedUnitValuation b)) Θ ∧ lam D (orderWithinPairs S.projectedUnitValuation b) ≠ 0 ∧
      (orderedPairBound D S.projectedUnitValuation u = derivativeFourthPowerValue D S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b) ∨ orderedPairBound D S.projectedUnitValuation u = derivativeFourthPowerValue D S.projectedUnitValuation (swapPairs3 (orderWithinPairs S.projectedUnitValuation b))) ∧
      S.projectedUnitValuation (normalizedLogDerivRatio D (orderWithinPairs S.projectedUnitValuation b)) ^ 4 < Θ ^ 2 ∧
      S.projectedUnitValuation (D (normalizedLogDerivRatio D (orderWithinPairs S.projectedUnitValuation b)) / lam D (orderWithinPairs S.projectedUnitValuation b)) ^ 4 < Θ ^ 2 ∧
      S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≤ S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) 0) ^ 4 := by
  have hsum : ∑ i, u i = 0 := hu.eq
  have hsne : ∀ i, orderWithinPairs S.projectedUnitValuation b i ≠ 0 := sorted_candidate_entry_ne_zero S.projectedUnitValuation u b hu.ne hb
  have hSumZero20 : orderWithinPairs S.projectedUnitValuation b 0 + orderWithinPairs S.projectedUnitValuation b 1 + orderWithinPairs S.projectedUnitValuation b 2 + orderWithinPairs S.projectedUnitValuation b 3 = 0 := by
    have := sorted_candidate_sum_eq_zero S.projectedUnitValuation u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, hLastLt⟩ := first_pair_max_of_last_not_max S.projectedUnitValuation u b hsum hb h3
  have hc0 : ¬ S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) := by rw [t0, t1]; exact lt_irrefl _
  have hA : maxCoordValuation S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b) = maxCoordValuation S.projectedUnitValuation u := max_val_sorted_candidate S.projectedUnitValuation u b hb
  obtain ⟨-, h23⟩ := sort_pairs_val_le S.projectedUnitValuation b
  have hMemList : u ∈ [u, swapPairs3 u] := by simp
  have hSwapData : LocalRadiusBounds D S.projectedUnitValuation S.δ0 (swapPairs3 (orderWithinPairs S.projectedUnitValuation b)) Θ ∧ lam D (orderWithinPairs S.projectedUnitValuation b) ≠ 0 ∧
      (orderedPairBound D S.projectedUnitValuation u = derivativeFourthPowerValue D S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b) ∨
        orderedPairBound D S.projectedUnitValuation u = derivativeFourthPowerValue D S.projectedUnitValuation (swapPairs3 (orderWithinPairs S.projectedUnitValuation b))) := by
    obtain ⟨hFirstNe2, -, -, -, -, ⟨hLam4, -, hFilterBound, hFiltLast⟩, -⟩ := hN
    have hNonzero72 : lam D (orderWithinPairs S.projectedUnitValuation u) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hLam4; exact hFirstNe2 hLam4.symm
    have hNormalizedCases : orderedPairBound D S.projectedUnitValuation u = derivativeFourthPowerValue D S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation u) ∨
        orderedPairBound D S.projectedUnitValuation u = derivativeFourthPowerValue D S.projectedUnitValuation (swapPairs3 (orderWithinPairs S.projectedUnitValuation u)) := by
      unfold orderedPairBound; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact ⟨hFiltLast, hNonzero72, hNormalizedCases⟩
    · rw [List.mem_singleton.1 h, sort_pairs_exchange_pairs, exchange_pairs_involutive2,
        lam_exchange_pairs D _ (sorted_candidate_entry_ne_zero S.projectedUnitValuation u u hu.ne hMemList 1)
          (sorted_candidate_entry_ne_zero S.projectedUnitValuation u u hu.ne hMemList 3)]
      exact ⟨hFilterBound, neg_ne_zero.2 hNonzero72, hNormalizedCases.symm⟩
  refine ⟨hSwapData.1, hSwapData.2.1, hSwapData.2.2, ?_⟩
  set s := orderWithinPairs S.projectedUnitValuation b with hs2
  have hFirstMax2 : S.projectedUnitValuation (s 0) = maxCoordValuation S.projectedUnitValuation s := by rw [hA]; exact t0
  have hSecondMax3 : S.projectedUnitValuation (s 1) = maxCoordValuation S.projectedUnitValuation s := by rw [hA]; exact t1
  have h31 : S.projectedUnitValuation (s 3) ≤ S.projectedUnitValuation (s 1) := by rw [t1]; exact le_of_lt hLastLt
  obtain ⟨-, -, hThetaNe20, -, hThetaLtOne2, -, -⟩ := hN
  have hTwoLt7 : S.projectedUnitValuation 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have hThetaLt : Θ < 1 := hThetaLtOne2
  have hl := cross_deriv_ne_zero_of_lam_ne_zero D s hSwapData.2.1
  have htA : S.projectedUnitValuation (normalizedLogDerivRatio D s) ^ 4 < Θ ^ 2 := fourth_lt_of_seventh_le
    (tau_pow_seven_le_of_exchanged_bound D S.projectedUnitValuation S.δ0 s Θ hSumZero20 hsne hl hFirstMax2 hSecondMax3 h23 h31 hSwapData.1)
    (max_seventh_fourth_lt_theta_pow hThetaNe20 hThetaLt hTwoLt7)
  have hFourLt3 : S.projectedUnitValuation (quadraticCorrection2 D s 1) ^ 4 < Θ ^ 2 := by
    rcases hSwapData.2.2 with h | h
    · exact z_fourth_lt_of_direct_bound D S.projectedUnitValuation s Θ hsne hFirstMax2 hSecondMax3 h23 h31 hTwoLt7 hThetaNe20 (by rw [← h]; exact hDataZ.1)
    · exact z_fourth_lt_of_exchanged_bound D S.projectedUnitValuation S.δ0 s Θ hSumZero20 hsne hl hFirstMax2 hSecondMax3 h23 h31 hSwapData.1 hThetaNe20 hThetaLt hTwoLt7
        (by rw [← h]; exact hDataZ.1)
  have hTermLeOne : S.projectedUnitValuation (normalizedLogDerivRatio D s) ≤ 1 := le_of_lt (lt_of_pow_lt_pow_left₀ 4 zero_le
    (by rw [one_pow]; exact lt_trans htA (pow_lt_one₀ zero_le hThetaLt (by norm_num))))
  have hDerivTermEq : D (normalizedLogDerivRatio D s) / lam D s = quadraticCorrection2 D s 1 - normalizedLogDerivRatio D s - normalizedLogDerivRatio D s ^ 2 := by simp only [quadraticCorrection2]; ring
  have hDerivSmall2 : S.projectedUnitValuation (D (normalizedLogDerivRatio D s) / lam D s) ^ 4 < Θ ^ 2 := by
    rw [hDerivTermEq]
    have hsq : S.projectedUnitValuation (normalizedLogDerivRatio D s ^ 2) ≤ S.projectedUnitValuation (normalizedLogDerivRatio D s) := by
      rw [map_pow, pow_two]; exact mul_le_of_le_one_left' hTermLeOne
    have hle : S.projectedUnitValuation (quadraticCorrection2 D s 1 - normalizedLogDerivRatio D s - normalizedLogDerivRatio D s ^ 2) ≤ max (S.projectedUnitValuation (quadraticCorrection2 D s 1)) (S.projectedUnitValuation (normalizedLogDerivRatio D s)) :=
      le_trans (Valuation.map_sub _ _ _) (max_le (Valuation.map_sub _ _ _)
        (le_trans hsq (le_max_right _ _)))
    exact lt_of_le_of_lt (pow_le_pow_left' hle 4) (max_fourth_lt hFourLt3 htA)
  have hnA : maxCoordValuation S.projectedUnitValuation s ≠ 0 := by
    rw [← hFirstMax2]; exact (Valuation.ne_zero_iff _).2 (hsne 0)
  have hyc : S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≤ S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 s 0) ^ 4 := by
    have h1 := hY.1
    rw [← hmax] at h1
    have e : orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b = S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 s 0) ^ 4 := by
      show S.projectedUnitValuation (s 0 * s 1 * mixedQuadraticCorrection D S.δ0 s (if S.projectedUnitValuation (s 0) < S.projectedUnitValuation (s 1) then 1 / 7 else 0) ^ 4) /
        maxCoordValuation S.projectedUnitValuation s ^ 2 = _
      simp only [hc0, ite_false]
      rw [map_mul, map_mul, map_pow, hFirstMax2, hSecondMax3, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hnA)]
    rwa [e] at h1
  exact ⟨htA, hDerivSmall2, hyc⟩

namespace PairSwapEstimates

theorem ratio_and_exchanged_bounds_of_tie {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (Θ : Γ) (hNonzero : ∀ i, s i ≠ 0)
    (h1 : w (s 1) = maxCoordValuation w s) (h23 : w (s 2) = w (s 3)) (hAddVal : w (s 2 + s 3) = w (s 3))
    (hH : LocalRadiusBounds D w δ (swapPairs3 s) Θ) (hThetaLt : Θ < 1) (h2 : w 2 < 1) :
    w (s 3 / s 1) = Θ ∧ w (normalizedLogDerivRatio D (swapPairs3 s)) < 1 ∧ w (normalizedHalfSymbol D δ (swapPairs3 s)) ≤ 1 := by
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hNonzero i)
  obtain ⟨-, -, hT, hIndexJ, hE⟩ := hH (by rw [max_val_exchange_pairs]; exact h1)
  have hc : ¬ w (swapPairs3 s 0 + swapPairs3 s 1) < w (swapPairs3 s 1) := by
    change ¬ w (s 2 + s 3) < w (s 3)
    rw [hAddVal]; exact lt_irrefl _
  rw [if_neg hc] at hE
  change w (s 3 / s 1) = Θ at hE
  have hT' : w (s 2 / s 3) * w (normalizedLogDerivRatio D (swapPairs3 s)) ^ 7 ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (s 3 / s 1) ^ 3) (Θ ^ 7) := by
    rw [← map_pow, ← map_mul]; exact hT
  have hJ' : w ((s 2 / s 3) ^ 2 * normalizedHalfSymbol D δ (swapPairs3 s) ^ 14) ≤ max (w 2 ^ 7) (w (s 2 / s 3) ^ 2) :=
    hIndexJ
  clear hT hIndexJ
  have hR : w (s 2 / s 3) = 1 := by rw [map_div₀, h23, div_self (hw 3)]
  have hThetaNe20 : Θ ≠ 0 := by
    rw [← hE, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have hTwoPowSevenLtOne : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le' h2 (by norm_num)
  refine ⟨hE, ?_, ?_⟩
  · rw [hR, one_mul, hE] at hT'
    have e : w 2 ^ 7 * Θ ^ 4 / Θ ^ 3 = w 2 ^ 7 * Θ := by
      rw [mul_div_assoc, pow_succ Θ 3, mul_div_cancel_left₀ _ (pow_ne_zero 3 hThetaNe20)]
    rw [e] at hT'
    have hm : max (w 2 ^ 7 * Θ) (Θ ^ 7) < 1 := by
      refine max_lt ?_ (pow_lt_one₀ zero_le' hThetaLt (by norm_num))
      calc w 2 ^ 7 * Θ ≤ w 2 ^ 7 * 1 := mul_le_mul' le_rfl hThetaLt.le
        _ = w 2 ^ 7 := mul_one _
        _ < 1 := hTwoPowSevenLtOne
    by_contra h
    push_neg at h
    exact absurd (lt_of_le_of_lt hT' hm) (not_lt.2 (one_le_pow₀ h))
  · rw [map_mul, map_pow, map_pow, hR, one_pow, one_mul, max_eq_right hTwoPowSevenLtOne.le] at hJ'
    by_contra h
    push_neg at h
    exact absurd hJ' (not_le.2 (one_lt_pow₀ h (by norm_num)))

theorem base_sum_eq_of_direction_lt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hVal01_3 : S.projectedUnitValuation g = S.projectedUnitValuation h) (hlt : S.w d h < S.w d g) : S.projectedUnitValuation (g + h) = S.projectedUnitValuation h := by
  by_contra hNonzero
  have hle : S.projectedUnitValuation (g + h) ≤ S.projectedUnitValuation h := by
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_of_eq hVal01_3) le_rfl)
  have hSumLtNegH : S.projectedUnitValuation (g + h) < S.projectedUnitValuation (-h) := by
    rw [Valuation.map_neg]; exact lt_of_le_of_ne hle hNonzero
  have he : g = -h + (g + h) := by ring
  by_cases hz : g + h = 0
  · have hg' : g = -h := by linear_combination hz
    rw [hg', Valuation.map_neg] at hlt
    exact lt_irrefl _ hlt
  · rw [he, w_add_eq_of_dim_base_lt S d (neg_ne_zero.2 hh)
      (dim_lt_of_lt_of_order_eq2 ((Valuation.ne_zero_iff _).2 hz) ((Valuation.ne_zero_iff _).2
        (neg_ne_zero.2 hh)) (by rw [S.real2, S.real2]) hSumLtNegH), Valuation.map_neg] at hlt
    exact lt_irrefl _ hlt

theorem exchanged_z_le_one_of_either_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (Θ : Γ) (hs : s 0 + s 1 + s 2 + s 3 = 0)
    (hNonzero : ∀ i, s i ≠ 0) (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0)
    (hPairSumLt : w (s 0) = w (s 1)) (h23 : w (s 2) = w (s 3)) (hx : w (s 3 / s 1) = Θ)
    (h2 : w 2 < 1)
    (hz : derivativeFourthPowerValue D w s ≤ w 2 ^ 4 * Θ ^ 2 ∨ derivativeFourthPowerValue D w (swapPairs3 s) ≤ w 2 ^ 4 * Θ ^ 2) :
    w (quadraticCorrection2 D (swapPairs3 s) 1) ≤ 1 := by
  have hs0 := hNonzero 0
  have hs1 := hNonzero 1
  have hNotLt12 := hNonzero 2
  have hEntryThree := hNonzero 3
  have hNonzero72 : lam D s ≠ 0 := by
    intro hFirstMax2
    apply hl
    have : D (s 1 / s 3) = 0 := by
      have h' : D (s 1 / s 3) / (s 1 / s 3) = 0 := hFirstMax2
      rcases div_eq_zero_iff.1 h' with h'' | h''
      · exact h''
      · exact absurd h'' (div_ne_zero hs1 hEntryThree)
    rw [Derivation.leibniz_div, smul_eq_mul] at this
    rcases mul_eq_zero.1 this with h'' | h''
    · exact absurd h'' (pow_ne_zero _ (inv_ne_zero hEntryThree))
    · simpa [smul_eq_mul] using h''
  have hwr := scaled_z_one_exchange_pairs D s hs hNonzero hl
  rw [lam_exchange_pairs D s hs1 hEntryThree] at hwr
  have hk : s 0 * quadraticCorrection2 D s 1 + s 2 * quadraticCorrection2 D (swapPairs3 s) 1 = 0 := by
    have hProdZero8 : (s 1 * s 3 * lam D s ^ 3) * (s 0 * quadraticCorrection2 D s 1 + s 2 * quadraticCorrection2 D (swapPairs3 s) 1) = 0 := by
      linear_combination hwr
    rcases mul_eq_zero.1 hProdZero8 with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hs1 hEntryThree) (pow_ne_zero _ hNonzero72))
    · exact h
  set e := quadraticCorrection2 D (swapPairs3 s) 1 with he
  have hzs : quadraticCorrection2 D s 1 = -(s 2 * e) / s 0 := by
    field_simp; linear_combination hk
  have hc : ¬ w (s 0) < w (s 1) := by rw [hPairSumLt]; exact lt_irrefl _
  have hca : ¬ w (swapPairs3 s 0) < w (swapPairs3 s 1) := by
    show ¬ w (s 2) < w (s 3); rw [h23]; exact lt_irrefl _
  have hA : derivativeFourthPowerValue D w (swapPairs3 s) = w (s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3) := by
    unfold derivativeFourthPowerValue; simp only [hca, ite_false]; rfl
  have hS : derivativeFourthPowerValue D w s = w (s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3) := by
    unfold derivativeFourthPowerValue; simp only [hc, ite_false]; rw [hzs]; congr 1; field_simp
  have hE : s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3 =
      s 2 / s 3 * (s 3 / s 1) ^ 2 * (s 1 / s 0) ^ 3 * e ^ 4 := by
    field_simp
  have hValEq61 : w (s 1 / s 0) = 1 := by
    rw [map_div₀, hPairSumLt, div_self ((Valuation.ne_zero_iff _).2 hs1)]
  have h32 : w (s 2 / s 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff _).2 hEntryThree)]
  have hWitness : w (s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3) = Θ ^ 2 * w e ^ 4 := by
    rw [hE, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hx, hValEq61, h32, one_pow,
      one_mul, mul_one]
  have hΘ : Θ ≠ 0 := by rw [← hx]; exact (Valuation.ne_zero_iff _).2 (div_ne_zero hEntryThree hs1)
  have hb : Θ ^ 2 * w e ^ 4 ≤ Θ ^ 2 * w 2 ^ 4 := by
    rw [mul_comm (Θ ^ 2) (w 2 ^ 4), ← hWitness]
    rcases hz with h | h
    · rwa [hS] at h
    · rwa [hA] at h
  have h4 : w e ^ 4 ≤ w 2 ^ 4 := by
    have := mul_le_mul_left hb (Θ ^ 2)⁻¹
    rwa [mul_comm (Θ ^ 2) (w e ^ 4), mul_comm (Θ ^ 2) (w 2 ^ 4), mul_assoc, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hΘ), mul_one, mul_one] at this
  have h1 : w e ≤ w 2 := le_of_pow_le_pow_left₀ (by norm_num) zero_le h4
  exact h1.trans h2.le

theorem exchanged_y_fourth_le_of_maximizer {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u b : Fin 4 → F) (Θ : Γ) (hb : b ∈ [u, swapPairs3 u])
    (hNonzero : ∀ i, orderWithinPairs w b i ≠ 0) (hmax : orderedDeltaFourthPowerValue D w δ b = maxSwappedBound D w δ u)
    (hPairSumLt : w (orderWithinPairs w b 0) = w (orderWithinPairs w b 1)) (h23 : w (orderWithinPairs w b 2) = w (orderWithinPairs w b 3))
    (hx : w (orderWithinPairs w b 3 / orderWithinPairs w b 1) = Θ) :
    Θ ^ 2 * w (mixedQuadraticCorrection D δ (swapPairs3 (orderWithinPairs w b)) 0) ^ 4 ≤ w (mixedQuadraticCorrection D δ (orderWithinPairs w b) 0) ^ 4 := by
  have hab : orderedDeltaFourthPowerValue D w δ (swapPairs3 b) ≤ orderedDeltaFourthPowerValue D w δ b := by
    rw [hmax]
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact le_max_right _ _
    · rw [List.mem_singleton.1 h, exchange_pairs_involutive2]; exact le_max_left _ _
  set s := orderWithinPairs w b with hs
  have hc0 : ¬ w (s 0) < w (s 1) := by rw [hPairSumLt]; exact lt_irrefl _
  have hNotLt11 : ¬ w (s 2) < w (s 3) := by rw [h23]; exact lt_irrefl _
  have e1 : orderedDeltaFourthPowerValue D w δ b = w (s 0 * s 1 * mixedQuadraticCorrection D δ s 0 ^ 4) / maxCoordValuation w s ^ 2 := by
    show w (s 0 * s 1 * mixedQuadraticCorrection D δ s (if w (s 0) < w (s 1) then 1 / 7 else 0) ^ 4) / maxCoordValuation w s ^ 2 = _
    simp only [hc0, ite_false]
  have e2 : orderedDeltaFourthPowerValue D w δ (swapPairs3 b) = w (s 2 * s 3 * mixedQuadraticCorrection D δ (swapPairs3 s) 0 ^ 4) / maxCoordValuation w s ^ 2 := by
    show hTripleLeQuadruple D w δ (orderWithinPairs w (swapPairs3 b)) = _
    rw [sort_pairs_exchange_pairs, ← hs, ← max_val_exchange_pairs w s]
    show w (s 2 * s 3 * mixedQuadraticCorrection D δ (swapPairs3 s) (if w (s 2) < w (s 3) then 1 / 7 else 0) ^ 4) /
      maxCoordValuation w (swapPairs3 s) ^ 2 = _
    simp only [hNotLt11, ite_false]
  have hnA : maxCoordValuation w s ^ 2 ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have h := entry_val_le_max w s 0
    rw [h0] at h
    exact (Valuation.ne_zero_iff _).2 (hNonzero 0) (le_antisymm h zero_le)
  rw [e1, e2] at hab
  have hab' : w (s 2 * s 3 * mixedQuadraticCorrection D δ (swapPairs3 s) 0 ^ 4) ≤ w (s 0 * s 1 * mixedQuadraticCorrection D δ s 0 ^ 4) := by
    have := mul_le_mul_left hab (maxCoordValuation w s ^ 2)
    rwa [div_mul_cancel₀ _ hnA, div_mul_cancel₀ _ hnA] at this
  have h3 : w (s 3) = Θ * w (s 1) := by
    rw [← hx, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff _).2 (hNonzero 1))]
  have hFirstPairProductNeZero : w (s 0) * w (s 1) ≠ 0 :=
    mul_ne_zero ((Valuation.ne_zero_iff _).2 (hNonzero 0)) ((Valuation.ne_zero_iff _).2 (hNonzero 1))
  simp only [map_mul, map_pow] at hab'
  rw [h23, h3, ← hPairSumLt] at hab'
  have key : (w (s 0) * w (s 0)) * (Θ ^ 2 * w (mixedQuadraticCorrection D δ (swapPairs3 s) 0) ^ 4) ≤
      (w (s 0) * w (s 0)) * w (mixedQuadraticCorrection D δ s 0) ^ 4 := by
    calc (w (s 0) * w (s 0)) * (Θ ^ 2 * w (mixedQuadraticCorrection D δ (swapPairs3 s) 0) ^ 4)
        = Θ * w (s 0) * (Θ * w (s 0)) * w (mixedQuadraticCorrection D δ (swapPairs3 s) 0) ^ 4 := by
          rw [pow_two]; ac_rfl
      _ ≤ w (s 0) * w (s 0) * w (mixedQuadraticCorrection D δ s 0) ^ 4 := hab'
  rw [hPairSumLt] at hFirstPairProductNeZero key
  have := mul_le_mul_right key (w (s 1) * w (s 1))⁻¹
  rwa [inv_mul_cancel_left₀ hFirstPairProductNeZero, inv_mul_cancel_left₀ hFirstPairProductNeZero] at this

theorem lam_tau_deriv_swap_last {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hNonzero : ∀ i, s i ≠ 0) (hl : lam D s ≠ 0)
    (k : F) (hk : k * (1 + normalizedLogDerivRatio D (swapPairs3 s)) = 1) :
    lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) = lam D s * (1 + normalizedLogDerivRatio D (swapPairs3 s)) ∧
    normalizedLogDerivRatio D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) = k * normalizedLogDerivRatio D s ∧
    D (normalizedLogDerivRatio D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4)))) / lam D (s ∘ (Equiv.swap (2 : Fin 4) 3
        : Perm (Fin 4))) =
      k ^ 2 * (D (normalizedLogDerivRatio D s) / lam D s) - k ^ 3 * normalizedLogDerivRatio D s * (D (normalizedLogDerivRatio D (swapPairs3 s)) / lam D s) := by
  have e0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
  have e1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
  have hValFactor : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
  have hom : ∀ a b : F, a ≠ 0 → b ≠ 0 → logDeriv2 D (a / b) = D a / a - D b / b := by
    intro a b ha hb
    unfold logDeriv2
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have h0 := hNonzero 0
  have h1 := hNonzero 1
  have h2 := hNonzero 2
  have h3 := hNonzero 3
  have hL : lam D s = D (s 1) / s 1 - D (s 3) / s 3 := hom _ _ h1 h3
  have hL' : lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) =
      D (s 1) / s 1 - D (s 2) / s 2 := by
    unfold lam
    simp only [Function.comp_apply, e1, hValFactor]
    exact hom _ _ h1 h2
  have hLamSwap2 : lam D (swapPairs3 s) = -lam D s := by
    unfold lam
    show logDeriv2 D (s 3 / s 1) = -logDeriv2 D (s 1 / s 3)
    rw [hom _ _ h3 h1, hom _ _ h1 h3]
    ring
  have hT : normalizedLogDerivRatio D (swapPairs3 s) * lam D s = -(D (s 2) / s 2 - D (s 3) / s 3) := by
    unfold normalizedLogDerivRatio
    rw [hLamSwap2]
    show logDeriv2 D (s 2 / s 3) / -lam D s * lam D s = _
    rw [hom _ _ h2 h3]
    field_simp
  have hLamSwap : lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) =
      lam D s * (1 + normalizedLogDerivRatio D (swapPairs3 s)) := by
    rw [mul_add, mul_one, mul_comm (lam D s), hT, hL', hL]
    ring
  have hu : 1 + normalizedLogDerivRatio D (swapPairs3 s) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hk
    exact zero_ne_one hk
  have hKEqInv : k = (1 + normalizedLogDerivRatio D (swapPairs3 s))⁻¹ := eq_inv_of_mul_eq_one_left hk
  have hSwapTerm : normalizedLogDerivRatio D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) = k * normalizedLogDerivRatio D s := by
    have : normalizedLogDerivRatio D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) =
        logDeriv2 D (s 0 / s 1) / lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) := by
      unfold normalizedLogDerivRatio
      simp only [Function.comp_apply, e0, e1]
    rw [this, hLamSwap, hKEqInv]
    unfold normalizedLogDerivRatio
    field_simp
  have hDerivativeK : D k = -(k ^ 2 * D (normalizedLogDerivRatio D (swapPairs3 s))) := by
    have h := congrArg D hk
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, map_add, Derivation.map_one_eq_zero,
      zero_add, smul_eq_mul, smul_eq_mul] at h
    have : D k = -(k * D (normalizedLogDerivRatio D (swapPairs3 s))) * k := by
      calc D k = D k * (k * (1 + normalizedLogDerivRatio D (swapPairs3 s))) := by rw [hk, mul_one]
        _ = -(k * D (normalizedLogDerivRatio D (swapPairs3 s))) * k := by linear_combination k * h
    rw [this]
    ring
  refine ⟨hLamSwap, hSwapTerm, ?_⟩
  rw [hSwapTerm, hLamSwap, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDerivativeK]
  set T := normalizedLogDerivRatio D (swapPairs3 s)
  have hk' : k * (1 + T) = 1 := hk
  field_simp
  linear_combination (D (normalizedLogDerivRatio D s) * k ^ 2 - k ^ 3 * normalizedLogDerivRatio D s * D T - k * (1 + k) * D (normalizedLogDerivRatio D s) +
    k ^ 2 * (1 + k) * normalizedLogDerivRatio D s * D T) * hk'

theorem lam_exchange_pairs_of_all_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hNonzero : ∀ i, s i ≠ 0) : lam D (swapPairs3 s) = -lam D s := by
  have h1 := hNonzero 1
  have h3 := hNonzero 3
  show D (s 3 / s 1) / (s 3 / s 1) = -(D (s 1 / s 3) / (s 1 / s 3))
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem point_y_zero_swap_last {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (s : Fin 4 → F) (hNonzero : ∀ i, s i ≠ 0) (hl : lam D s ≠ 0) (h2 : (2 : F) ≠ 0)
    (k : F) (hk : k * (1 + normalizedLogDerivRatio D (swapPairs3 s)) = 1) :
    mixedQuadraticCorrection D δ (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 =
      k * mixedQuadraticCorrection D δ s 0 - k ^ 2 * normalizedLogDerivRatio D s * mixedQuadraticCorrection D δ (swapPairs3 s) 0 +
      k ^ 2 * (2 * normalizedHalfSymbol D δ (swapPairs3 s)) *
        (D (normalizedLogDerivRatio D s) / lam D s - k * normalizedLogDerivRatio D s * (D (normalizedLogDerivRatio D (swapPairs3 s)) / lam D s)) +
      (normalizedLogDerivRatio D s * (δ k + k ^ 2 * δ (normalizedLogDerivRatio D (swapPairs3 s))) +
        (δ (k * normalizedLogDerivRatio D s) - k * δ (normalizedLogDerivRatio D s) - normalizedLogDerivRatio D s * δ k) -
        (δ (s 1 / s 2) / (s 1 / s 2) - δ (s 1 / s 3) / (s 1 / s 3) + δ (s 2 / s 3) / (s 2 / s 3)) *
          (k ^ 2 * (D (normalizedLogDerivRatio D s) / lam D s) - k ^ 3 * normalizedLogDerivRatio D s * (D (normalizedLogDerivRatio D (swapPairs3 s)) / lam D s)) +
        (δ (s 3 / s 1) / (s 3 / s 1) + δ (s 1 / s 3) / (s 1 / s 3)) *
          (k ^ 2 * normalizedLogDerivRatio D s * (D (normalizedLogDerivRatio D (swapPairs3 s)) / lam D s) + normalizedLogDerivRatio D (swapPairs3 s) *
            (k ^ 2 * (D (normalizedLogDerivRatio D s) / lam D s) - k ^ 3 * normalizedLogDerivRatio D s * (D (normalizedLogDerivRatio D (swapPairs3 s)) / lam D s))))
                := by
  have h0 := hNonzero 0
  have h1 := hNonzero 1
  have h2' := hNonzero 2
  have h3 := hNonzero 3
  obtain ⟨-, hSwapTerm, hP⟩ := lam_tau_deriv_swap_last D s hNonzero hl k hk
  have e1 : (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 1 = s 1 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have hValFactor : (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 3 = s 2 := by
    simp [Equiv.swap_apply_right]
  have hLamSwap2 : lam D (swapPairs3 s) = -lam D s := lam_exchange_pairs_of_all_ne_zero D s hNonzero
  have hNormalizedAux : lam D (swapPairs3 s) ≠ 0 := by rw [hLamSwap2]; exact neg_ne_zero.2 hl
  have hh : D (s 3 / s 1) = s 3 / s 1 * lam D (swapPairs3 s) := by
    rw [show lam D (swapPairs3 s) = D (s 3 / s 1) / (s 3 / s 1) from rfl]
    field_simp
  have hT : D (s 2 / s 3) = s 2 / s 3 * (normalizedLogDerivRatio D (swapPairs3 s) * lam D (swapPairs3 s)) := by
    rw [show normalizedLogDerivRatio D (swapPairs3 s) = D (s 2 / s 3) / (s 2 / s 3) / lam D (swapPairs3 s) from rfl]
    field_simp
  have hj : 2 * normalizedHalfSymbol D δ (swapPairs3 s) = δ (s 2 / s 3) / (s 2 / s 3) -
      δ (s 3 / s 1) / (s 3 / s 1) * normalizedLogDerivRatio D (swapPairs3 s) := by
    rw [show normalizedHalfSymbol D δ (swapPairs3 s) = (δ (s 2 / s 3) * D (s 3 / s 1) - δ (s 3 / s 1) * D (s 2 / s 3)) /
      (s 2 / s 3 * (s 3 / s 1)) / 2 / lam D (swapPairs3 s) from rfl, hT, hh]
    field_simp
  have hPointYSwapTwoThree : mixedQuadraticCorrection D δ (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 =
      δ (k * normalizedLogDerivRatio D s) - δ (s 1 / s 2) / (s 1 / s 2) *
        (k ^ 2 * (D (normalizedLogDerivRatio D s) / lam D s) - k ^ 3 * normalizedLogDerivRatio D s * (D (normalizedLogDerivRatio D (swapPairs3 s)) / lam D s)) := by
    simp only [mixedQuadraticCorrection, zero_mul, add_zero]
    rw [mul_div_assoc, hP, hSwapTerm, e1, hValFactor]
  have hya : mixedQuadraticCorrection D δ (swapPairs3 s) 0 = δ (normalizedLogDerivRatio D (swapPairs3 s)) -
      δ (s 3 / s 1) / (s 3 / s 1) * D (normalizedLogDerivRatio D (swapPairs3 s)) / lam D (swapPairs3 s) := by
    simp only [mixedQuadraticCorrection, zero_mul, add_zero]
    rfl
  have hPointYZeroExpansion : mixedQuadraticCorrection D δ s 0 = δ (normalizedLogDerivRatio D s) -
      δ (s 1 / s 3) / (s 1 / s 3) * D (normalizedLogDerivRatio D s) / lam D s := by
    simp only [mixedQuadraticCorrection, zero_mul, add_zero]
  rw [hPointYSwapTwoThree, hya, hj, hPointYZeroExpansion, hLamSwap2]
  linear_combination (-(δ (s 1 / s 3) / (s 1 / s 3)) *
    (k * (D (normalizedLogDerivRatio D s) / lam D s) - k ^ 2 * normalizedLogDerivRatio D s * (D (normalizedLogDerivRatio D (swapPairs3 s)) / lam D s))) * hk

theorem path_log_inv_div_error_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ g⁻¹ / g⁻¹ + δ g / g) ≤ w 2 ∧ w (δ (g / h) / (g / h) - δ g / g + δ h / h) ≤ w 2 := by
  have hm := hδ.mul
  have h2 : w ((2 : ℕ) : F) = w 2 := by rw [Nat.cast_ofNat]
  have hinv : ∀ x : F, x ≠ 0 → w (δ x⁻¹ / x⁻¹ + δ x / x) ≤ w 2 := by
    intro x hx
    have h1 := hm 1 1
    have h3 := hm x x⁻¹
    simp only [h2, mul_one, one_mul, map_one] at h1
    rw [h2, ← map_mul, mul_inv_cancel₀ hx, map_one, mul_one] at h3
    have e1 : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rw [e1, Valuation.map_neg] at h1
    have e : δ x⁻¹ / x⁻¹ + δ x / x = δ 1 - (δ 1 - x * δ x⁻¹ - x⁻¹ * δ x) := by
      rw [div_inv_eq_mul, div_eq_mul_inv]; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 h3)
  refine ⟨hinv g hg, ?_⟩
  have h4 := hm g h⁻¹
  rw [h2, ← map_mul, ← div_eq_mul_inv] at h4
  have hgh : g / h ≠ 0 := div_ne_zero hg hh
  have hw : w (g / h) ≠ 0 := (Valuation.ne_zero_iff w).2 hgh
  have h5 : w ((δ (g / h) - g * δ h⁻¹ - h⁻¹ * δ g) * (g / h)⁻¹) ≤ w 2 := by
    rw [map_mul, map_inv₀]
    calc _ ≤ w 2 * w (g / h) * (w (g / h))⁻¹ := by gcongr
      _ = w 2 := by rw [mul_assoc, mul_inv_cancel₀ hw, mul_one]
  have e : δ (g / h) / (g / h) - δ g / g + δ h / h =
      (δ (g / h) - g * δ h⁻¹ - h⁻¹ * δ g) * (g / h)⁻¹ + (δ h⁻¹ / h⁻¹ + δ h / h) := by
    generalize δ (g / h) = a
    generalize δ h⁻¹ = b
    generalize δ g = c
    generalize δ h = d
    field_simp
    ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le h5 (hinv h hh))

theorem path_inv_one_add_error_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ)
    {T k : F} (hT : w T < 1) (hk : k * (1 + T) = 1) : w (δ k + k ^ 2 * δ T) ≤ w 2 := by
  have hValNatTwo : w ((2 : ℕ) : F) = w 2 := by norm_num
  have hValOneAddTEqOne : w (1 + T) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have hwk : w k = 1 := by
    have := congrArg w hk
    rwa [Valuation.map_mul, hValOneAddTEqOne, mul_one, Valuation.map_one] at this
  have hMulDefect : w (δ 1 - k * δ (1 + T) - (1 + T) * δ k) ≤ w 2 := by
    have := hδ.mul k (1 + T)
    rwa [hk, hwk, hValOneAddTEqOne, mul_one, mul_one, hValNatTwo] at this
  have hAddDefect2 : w (δ (1 + T) - δ 1 - δ T) ≤ w 2 := by
    have := hδ.add 1 T
    rwa [Valuation.map_one, max_eq_left hT.le, mul_one, hValNatTwo] at this
  have hDeltaOneLeTwo : w (δ 1) ≤ w 2 := by
    have := hδ.mul 1 1
    rw [mul_one, Valuation.map_one, mul_one, mul_one, one_mul, hValNatTwo] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have key : δ k + k ^ 2 * δ T = k * δ 1 - k ^ 2 * δ 1 - k ^ 2 * (δ (1 + T) - δ 1 - δ T) -
      k * (δ 1 - k * δ (1 + T) - (1 + T) * δ k) := by
    linear_combination (-δ k) * hk
  rw [key]
  have hValKSqEqOne : w (k ^ 2) = 1 := by rw [Valuation.map_pow, hwk, one_pow]
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
  · rw [Valuation.map_mul, hwk, one_mul]; exact hDeltaOneLeTwo
  · rw [Valuation.map_mul, hValKSqEqOne, one_mul]; exact hDeltaOneLeTwo
  · rw [Valuation.map_mul, hValKSqEqOne, one_mul]; exact hAddDefect2
  · rw [Valuation.map_mul, hwk, one_mul]; exact hMulDefect

theorem mul_max_lt_of_fourth_bounds {a b c e Θ : Γ} (ha : a ^ 4 < Θ ^ 2) (hb : b ^ 4 < Θ ^ 2)
    (he : e ≠ 0) (hc : e ^ 4 * Θ ^ 2 ≤ c ^ 4) : e * max a b < c := by
  apply lt_of_pow_lt_pow_left₀ 4 zero_le
  rw [mul_pow]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (max_fourth_lt ha hb)
    (zero_lt_iff.2 (pow_ne_zero 4 he))) hc

theorem y_sub_lt_of_swap_error_bounds {F : Type} [Field F] (w : Valuation F Γ)
    (Y Y' yIntermediate k t T zTerm J auxTerm6 q hKPow E2 GeometricPointStabilizers errTerm12 : F) (Θ : Γ) (hTwoValNe4 : w 2 ≠ 0)
    (hT : w T < 1) (hk : k * (1 + T) = 1) (hIndexJ : w J ≤ 1) (hq : w q ≤ 1)
    (ht : w t ^ 4 < Θ ^ 2) (hQ : w auxTerm6 ^ 4 < Θ ^ 2)
    (hY : w 2 ^ 4 * Θ ^ 2 ≤ w Y ^ 4) (hExchangedLe : Θ ^ 2 * w zTerm ^ 4 ≤ w Y ^ 4)
    (hMulDefect : w hKPow ≤ w 2) (hAddDefect2 : w E2 ≤ w 2 * (w k * w t)) (hThirdErrLe : w GeometricPointStabilizers ≤ w 2)
    (hFirstErrLe : w errTerm12 ≤ w 2)
    (hPointErr : w (Y' - yIntermediate) ≤ w 2 * max (w (k * t)) (w (k ^ 2 * auxTerm6 - k ^ 3 * t * q)))
    (hF : yIntermediate = k * Y - k ^ 2 * t * zTerm + k ^ 2 * (2 * J) * (auxTerm6 - k * t * q) +
      (t * hKPow + E2 - GeometricPointStabilizers * (k ^ 2 * auxTerm6 - k ^ 3 * t * q) +
        errTerm12 * (k ^ 2 * t * q + T * (k ^ 2 * auxTerm6 - k ^ 3 * t * q)))) :
    w (Y' - Y) < w Y := by
  have hB : w 2 * max (w t) (w auxTerm6) < w Y := mul_max_lt_of_fourth_bounds ht hQ hTwoValNe4 hY
  have hPointYNe : w Y ≠ 0 := by
    intro h; rw [h] at hB; exact not_lt_of_ge zero_le hB
  have hwk : w k = 1 := by
    have h := congrArg w hk
    rwa [map_mul, Valuation.map_one_add_of_lt w hT, mul_one, map_one] at h
  have hTLeMax : w t ≤ max (w t) (w auxTerm6) := le_max_left _ _
  have hLeMaxRight2 : w auxTerm6 ≤ max (w t) (w auxTerm6) := le_max_right _ _
  have hTMulQLeMax : w (t * q) ≤ max (w t) (w auxTerm6) := by
    rw [map_mul]; exact le_trans (mul_le_of_le_one_right' hq) hTLeMax
  have hP : w (k ^ 2 * auxTerm6 - k ^ 3 * t * q) ≤ max (w t) (w auxTerm6) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · rw [map_mul, map_pow, hwk, one_pow, one_mul]; exact hLeMaxRight2
    · rw [mul_assoc, map_mul, map_pow, hwk, one_pow, one_mul]; exact hTMulQLeMax
  have hP2 : w (auxTerm6 - k * t * q) ≤ max (w t) (w auxTerm6) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le hLeMaxRight2 ?_)
    rw [mul_assoc, map_mul, hwk, one_mul]; exact hTMulQLeMax
  have hle : ∀ x : F, w x ≤ w 2 * max (w t) (w auxTerm6) → w x < w Y :=
    fun x hx => lt_of_le_of_lt hx hB
  have e : Y' - Y = (Y' - yIntermediate) + ((k - 1) * Y - k ^ 2 * t * zTerm +
      k ^ 2 * (2 * J) * (auxTerm6 - k * t * q) + (t * hKPow + E2 - GeometricPointStabilizers * (k ^ 2 * auxTerm6 - k ^ 3 * t * q) +
        errTerm12 * (k ^ 2 * t * q + T * (k ^ 2 * auxTerm6 - k ^ 3 * t * q)))) := by
    rw [hF]; ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_sub_lt _ ?_ ?_) ?_) (Valuation.map_add_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ ?_ ?_) ?_) ?_))
  · apply hle
    refine le_trans hPointErr (mul_le_mul' le_rfl (max_le ?_ hP))
    rw [map_mul, hwk, one_mul]; exact hTLeMax
  · have hKSubOne : k - 1 = -(k * T) := by linear_combination hk
    rw [hKSubOne, map_mul, Valuation.map_neg, map_mul, hwk, one_mul]
    exact mul_lt_self_of_left_lt_one hT hPointYNe
  · rw [map_mul, map_mul, map_pow, hwk, one_pow, one_mul]
    by_cases hya : w zTerm = 0
    · rw [hya, mul_zero]; exact zero_lt_iff.2 hPointYNe
    · apply lt_of_pow_lt_pow_left₀ 4 zero_le
      rw [mul_pow]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right ht (zero_lt_iff.2 (pow_ne_zero 4 hya))) hExchangedLe
  · apply hle
    have e2 : w (k ^ 2 * (2 * J) * (auxTerm6 - k * t * q)) = w 2 * w J * w (auxTerm6 - k * t * q) := by
      rw [map_mul, map_mul, map_pow, hwk, one_pow, one_mul, map_mul]
    rw [e2]
    calc w 2 * w J * w (auxTerm6 - k * t * q) ≤ w 2 * 1 * max (w t) (w auxTerm6) :=
          mul_le_mul' (mul_le_mul' le_rfl hIndexJ) hP2
      _ = w 2 * max (w t) (w auxTerm6) := by rw [mul_one]
  · apply hle
    rw [map_mul]
    calc w t * w hKPow ≤ max (w t) (w auxTerm6) * w 2 := mul_le_mul' hTLeMax hMulDefect
      _ = w 2 * max (w t) (w auxTerm6) := mul_comm _ _
  · apply hle
    rw [hwk, one_mul] at hAddDefect2
    exact le_trans hAddDefect2 (mul_le_mul' le_rfl hTLeMax)
  · apply hle
    rw [map_mul]; exact mul_le_mul' hThirdErrLe hP
  · apply hle
    rw [map_mul]; refine mul_le_mul' hFirstErrLe ?_
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [mul_assoc, map_mul, map_pow, hwk, one_pow, one_mul]; exact hTMulQLeMax
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' (le_of_lt hT)) hP

theorem point_y_swap_last_error_lt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (s : Fin 4 → F) (Θ : Γ) (hNonzero : ∀ i, s i ≠ 0)
    (hl : lam D s ≠ 0) (h2 : (2 : F) ≠ 0) (hΘ : Θ ≠ 0)
    (hT : S.projectedUnitValuation (normalizedLogDerivRatio D (swapPairs3 s)) < 1) (hIndexJ : S.projectedUnitValuation (normalizedHalfSymbol D S.δ0 (swapPairs3 s)) ≤ 1)
    (hZc : S.projectedUnitValuation (quadraticCorrection2 D (swapPairs3 s) 1) ≤ 1)
    (htA : S.projectedUnitValuation (normalizedLogDerivRatio D s) ^ 4 < Θ ^ 2) (hDerivSmall2 : S.projectedUnitValuation (D (normalizedLogDerivRatio D s) / lam D s) ^ 4 < Θ ^ 2)
    (hY : S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≤ S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 s 0) ^ 4)
    (hExchangedLe : Θ ^ 2 * S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 (swapPairs3 s) 0) ^ 4 ≤ S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 s 0) ^ 4) :
    S.projectedUnitValuation (mixedQuadraticCorrection D (S.δ d)
        (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 - mixedQuadraticCorrection D S.δ0 s 0) < S.projectedUnitValuation (mixedQuadraticCorrection D S.δ0 s 0)
        := by
  have hTwoValNe4 : S.projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hErrBound15 : 1 + normalizedLogDerivRatio D (swapPairs3 s) ≠ 0 := by
    intro h
    have h' := congrArg S.projectedUnitValuation h
    rw [Valuation.map_one_add_of_lt _ hT, map_zero] at h'
    exact one_ne_zero h'
  have hk : (1 + normalizedLogDerivRatio D (swapPairs3 s))⁻¹ * (1 + normalizedLogDerivRatio D (swapPairs3 s)) = 1 := inv_mul_cancel₀ hErrBound15
  obtain ⟨eL, hErrorLSpec, hDerivTermEq⟩ := lam_tau_deriv_swap_last D s hNonzero hl _ hk
  have hF := point_y_zero_swap_last D S.δ0 s hNonzero hl h2 _ hk
  have hl' : lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) ≠ 0 := by
    rw [eL]; exact mul_ne_zero hl hErrBound15
  have hPointErr := point_y_zero_direction_error_le S d (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4)))
    (by simpa [Equiv.swap_apply_def] using hNonzero 1) (by simpa [Equiv.swap_apply_def] using hNonzero 2) hl'
  rw [hDerivTermEq, hErrorLSpec] at hPointErr
  have hq : S.projectedUnitValuation (D (normalizedLogDerivRatio D (swapPairs3 s)) / lam D s) ≤ 1 := by
    have e : D (normalizedLogDerivRatio D (swapPairs3 s)) / lam D s =
        -(quadraticCorrection2 D (swapPairs3 s) 1 - normalizedLogDerivRatio D (swapPairs3 s) - 1 * normalizedLogDerivRatio D (swapPairs3 s) ^ 2) := by
      simp only [quadraticCorrection2, lam_exchange_pairs D s (hNonzero 1) (hNonzero 3), div_neg]; ring
    rw [e, Valuation.map_neg]
    refine le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_sub _ _ _) (max_le hZc hT.le)) ?_)
    rw [one_mul, map_pow]; exact pow_le_one₀ zero_le hT.le
  have hMulDefect := path_inv_one_add_error_le S.projectedUnitValuation S.δ0 S.generatorPencil2 hT hk
  have hAddDefect2 := S.generatorPencil2.mul (1 + normalizedLogDerivRatio D (swapPairs3 s))⁻¹ (normalizedLogDerivRatio D s)
  rw [Nat.cast_ofNat] at hAddDefect2
  have h13 : s 1 / s 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have h23 : s 2 / s 3 ≠ 0 := div_ne_zero (hNonzero 2) (hNonzero 3)
  obtain ⟨hFirstErrLe, -⟩ := path_log_inv_div_error_le S.projectedUnitValuation S.δ0 S.generatorPencil2 h13 h23
  obtain ⟨-, hThirdErrLe⟩ := path_log_inv_div_error_le S.projectedUnitValuation S.δ0 S.generatorPencil2 h13 h23
  rw [inv_div] at hFirstErrLe
  have hRatioDivCancel : s 1 / s 3 / (s 2 / s 3) = s 1 / s 2 := by
    rw [div_div_div_cancel_right₀ (hNonzero 3)]
  rw [hRatioDivCancel] at hThirdErrLe
  exact y_sub_lt_of_swap_error_bounds S.projectedUnitValuation _ _ _ _ _ _ _ _ _ _ _ _ _ _ Θ hTwoValNe4 hT hk hIndexJ hq htA hDerivSmall2 hY hExchangedLe
    hMulDefect hAddDefect2 hThirdErrLe hFirstErrLe hPointErr hF

end PairSwapEstimates

theorem weighted_y_val_eq_swap_last {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (S : DirectionalValuationSystem 2 K F D) {L Θ : Γ} (hN : UniformValuationHypotheses u S L Θ) (hDataZ : UniformFourthPowerBound u S Θ) (hY : DeltaMaximumBounds u S Θ)
    {b : Fin 4 → F} (hb : b ∈ [u, swapPairs3 u])
    (hmax : orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b = maxSwappedBound D S.projectedUnitValuation S.δ0 u) (d : S.Dir)
    (h3 : ¬ S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 3) = maxCoordValuation S.projectedUnitValuation u)
    (hVal01_3 : S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 2) = S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 3))
    (hlt : S.w d (orderWithinPairs S.projectedUnitValuation b 3) < S.w d (orderWithinPairs S.projectedUnitValuation b 2))
    (hs : orderWithinPairs (S.w d) b = orderWithinPairs S.projectedUnitValuation b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) :
    S.w d (orderWithinPairs (S.w d) b 0 * orderWithinPairs (S.w d) b 1 * mixedQuadraticCorrection D (S.δ d) (orderWithinPairs (S.w d) b)
      (if S.w d (orderWithinPairs (S.w d) b 0) < S.w d (orderWithinPairs (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (orderWithinPairs S.projectedUnitValuation b 0 * orderWithinPairs S.projectedUnitValuation b 1 * mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b)
      (if S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) then 1 / 7 else 0) ^ 4) := by
  have hsum : ∑ i, u i = 0 := hu.eq
  obtain ⟨-, -, hcd, hc0⟩ := first_pair_fixed_of_last_not_max S u b hsum hb hu.ne h3 d
  simp only [hcd, hc0, ite_false]
  rw [hs]
  obtain ⟨hSwapData, hl, hLocalThird, htA, hDerivSmall2, hyc⟩ := bounds_of_last_not_max hu S hN hDataZ hY hb hmax h3
  have hsne : ∀ i, orderWithinPairs S.projectedUnitValuation b i ≠ 0 := sorted_candidate_entry_ne_zero S.projectedUnitValuation u b hu.ne hb
  have hSumZero20 : orderWithinPairs S.projectedUnitValuation b 0 + orderWithinPairs S.projectedUnitValuation b 1 + orderWithinPairs S.projectedUnitValuation b 2 + orderWithinPairs S.projectedUnitValuation b 3 = 0 := by
    have := sorted_candidate_sum_eq_zero S.projectedUnitValuation u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, -⟩ := first_pair_max_of_last_not_max S.projectedUnitValuation u b hsum hb h3
  have hExchangedLe := PairSwapEstimates.exchanged_y_fourth_le_of_maximizer D S.projectedUnitValuation S.δ0 u b Θ hb hsne hmax (by rw [t0, t1]) hVal01_3
  have hA : maxCoordValuation S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b) = maxCoordValuation S.projectedUnitValuation u := max_val_sorted_candidate S.projectedUnitValuation u b hb
  have e0 : (orderWithinPairs S.projectedUnitValuation b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 = orderWithinPairs S.projectedUnitValuation b 0 := by simp
      [Equiv.swap_apply_def]
  have e1 : (orderWithinPairs S.projectedUnitValuation b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 1 = orderWithinPairs S.projectedUnitValuation b 1 := by simp
      [Equiv.swap_apply_def]
  rw [e0, e1]
  set s := orderWithinPairs S.projectedUnitValuation b with hs2
  have hSecondMax3 : S.projectedUnitValuation (s 1) = maxCoordValuation S.projectedUnitValuation s := by rw [hA]; exact t1
  have hAddVal : S.projectedUnitValuation (s 2 + s 3) = S.projectedUnitValuation (s 3) :=
    PairSwapEstimates.base_sum_eq_of_direction_lt S d (hsne 2) (hsne 3) hVal01_3 hlt
  obtain ⟨-, -, hThetaNe20, -, hThetaLtOne2, -, -⟩ := hN
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hTwoLt7 : S.projectedUnitValuation 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have hThetaLt : Θ < 1 := hThetaLtOne2
  obtain ⟨hx, hT, hIndexJ⟩ := PairSwapEstimates.ratio_and_exchanged_bounds_of_tie D S.projectedUnitValuation S.δ0 s Θ hsne hSecondMax3 hVal01_3 hAddVal hSwapData hThetaLt hTwoLt7
  have hZc : S.projectedUnitValuation (quadraticCorrection2 D (swapPairs3 s) 1) ≤ 1 :=
    PairSwapEstimates.exchanged_z_le_one_of_either_bound D S.projectedUnitValuation s Θ hSumZero20 hsne (cross_deriv_ne_zero_of_lam_ne_zero D s hl) (by rw [t0, t1]) hVal01_3 hx
      hTwoLt7 (by
        rcases hLocalThird with h | h
        · left; rw [← h]; exact hDataZ.1
        · right; rw [← h]; exact hDataZ.1)
  have hlt' := PairSwapEstimates.point_y_swap_last_error_lt S d s Θ hsne hl hTwoNe2 hThetaNe20 hT hIndexJ hZc htA hDerivSmall2 hyc (hExchangedLe hx)
  have hYNeZero3 : mixedQuadraticCorrection D S.δ0 s 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hlt'; exact not_lt_of_ge zero_le hlt'
  have hx' : s 0 * s 1 ≠ 0 := mul_ne_zero (hsne 0) (hsne 1)
  by_cases hDiffEq12 : mixedQuadraticCorrection D (S.δ d) (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 - mixedQuadraticCorrection D S.δ0 s 0 = 0
  · rw [sub_eq_zero.1 hDiffEq12]
  · exact mul_fourth_val_eq_of_dim_sub_lt S d (s 0 * s 1) _ _ hx' hYNeZero3
      (dim_lt_of_lt_of_order_eq2 ((Valuation.ne_zero_iff _).2 hDiffEq12) ((Valuation.ne_zero_iff _).2 hYNeZero3)
        (by rw [S.real2, S.real2]) hlt')

theorem weighted_y_val_eq_of_last_not_max {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) {L Θ : Γ}
    (hN : UniformValuationHypotheses u S L Θ) (hDataZ : UniformFourthPowerBound u S Θ) (hY : DeltaMaximumBounds u S Θ) (hM : ¬ HasNonconstantReduction u S) {b : Fin 4 → F}
    (hb : b ∈ [u, swapPairs3 u]) (hmax : orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b = maxSwappedBound D S.projectedUnitValuation S.δ0 u) (d : S.Dir)
    (h3 : ¬ S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 3) = maxCoordValuation S.projectedUnitValuation u) :
    S.w d (orderWithinPairs (S.w d) b 0 * orderWithinPairs (S.w d) b 1 * mixedQuadraticCorrection D (S.δ d) (orderWithinPairs (S.w d) b)
      (if S.w d (orderWithinPairs (S.w d) b 0) < S.w d (orderWithinPairs (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (orderWithinPairs S.projectedUnitValuation b 0 * orderWithinPairs S.projectedUnitValuation b 1 * mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b)
      (if S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) then 1 / 7 else 0) ^ 4) := by
  by_cases hs : orderWithinPairs (S.w d) b = orderWithinPairs S.projectedUnitValuation b
  · exact weighted_y_val_eq_of_sort_fixed hu S hN hDataZ hY hb hmax d h3 hs
  · obtain ⟨h0, h1, -, -⟩ := first_pair_fixed_of_last_not_max S u b hu.eq hb hu.ne h3 d
    have hEntriesNe : ∀ i, b i ≠ 0 := by
      rcases List.mem_cons.1 hb with h | h
      · rw [h]; exact hu.ne
      · rw [List.mem_singleton.1 h]; intro j; fin_cases j <;> exact hu.ne _
    obtain ⟨hVal01_3, hlt, hPairThird⟩ := swap_last_of_first_fixed_sort_ne S b hEntriesNe d h0 h1 hs
    exact weighted_y_val_eq_swap_last hu S hN hDataZ hY hb hmax d h3 hVal01_3 hlt hPairThird

end maximizer_persists_without_symmetry

theorem maximizer_persists_without_symmetry : MaximizerPersistsWithoutSymmetry := by
  intro K F _ _ _ _ _ D u hu S L Θ hN hDataZ hY hM b hb hmax
  obtain ⟨i, hIndexSpec, hExchange3⟩ := maximizer_persists_without_symmetry.exists_common_maximizer S u hu.ne hM
  have hDirPointYProduct : ∀ d : S.Dir, S.w d (orderWithinPairs (S.w d) b 0 * orderWithinPairs (S.w d) b 1 * mixedQuadraticCorrection D (S.δ d) (orderWithinPairs (S.w d) b)
      (if S.w d (orderWithinPairs (S.w d) b 0) < S.w d (orderWithinPairs (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (orderWithinPairs S.projectedUnitValuation b 0 * orderWithinPairs S.projectedUnitValuation b 1 * mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b)
      (if S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) then 1 / 7 else 0) ^ 4) := by
    intro d
    by_cases h3 : S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 3) = maxCoordValuation S.projectedUnitValuation u
    · by_cases hz : orderedPairBound D S.projectedUnitValuation u = derivativeFourthPowerValue D S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b)
      · rcases maximizer_persists_without_symmetry.sort_eq_or_swap_first_of_last_max hu S hN hDataZ hY hM hb hmax d h3 with hs | ⟨hVal01_3, hlt, hs⟩
        · by_cases hc : (S.w d (orderWithinPairs S.projectedUnitValuation b 0) < S.w d (orderWithinPairs S.projectedUnitValuation b 1) ↔ S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation
            (orderWithinPairs S.projectedUnitValuation b 1))
          · by_cases ht : S.projectedUnitValuation (normalizedLogDerivRatio D (orderWithinPairs S.projectedUnitValuation b)) ≤ 1
            · exact maximizer_persists_without_symmetry.weighted_y_val_eq_of_small_error hu S hN hDataZ hY hM hb hmax d h3 hz hs hc ht
            · exact maximizer_persists_without_symmetry.weighted_y_seventh_val_eq hu S hN hDataZ hY hM hb hmax d h3 hz hs hc ht
          · exact maximizer_persists_without_symmetry.weighted_y_val_eq_of_last_max hu S hN hDataZ hY hM hb hmax d h3 hz hs hc
        · exact maximizer_persists_without_symmetry.weighted_y_val_eq_swap_first hu S hN hDataZ hY hM hb hmax d h3 hz hVal01_3 hlt hs
      · exact maximizer_persists_without_symmetry.weighted_y_val_eq_of_center_ne hu S hN hDataZ hY hM hb hmax d h3 hz
    · exact maximizer_persists_without_symmetry.weighted_y_val_eq_of_last_not_max hu S hN hDataZ hY hM hb hmax d h3
  set pointYProduct := orderWithinPairs S.projectedUnitValuation b 0 * orderWithinPairs S.projectedUnitValuation b 1 * mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b)
    (if S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 0) < S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b 1) then 1 / 7 else 0) ^ 4 with hENonneg
  have hya : ∀ d, orderedDeltaFourthPowerValue D (S.w d) (S.δ d) b = S.w d (pointYProduct / u i ^ 2) := by
    intro d
    rw [map_div₀, map_pow, ← hExchange3 d, ← maximizer_persists_without_symmetry.max_val_sorted_candidate (S.w d) u b hb, ← hDirPointYProduct d]
    rfl
  have hOrderedValueEqQuotient : orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b = S.projectedUnitValuation (pointYProduct / u i ^ 2) := by
    rw [map_div₀, map_pow, hIndexSpec, ← maximizer_persists_without_symmetry.max_val_sorted_candidate S.projectedUnitValuation u b hb]
    rfl
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hG : pointYProduct / u i ^ 2 ≠ 0 := by
    intro h0
    have h1 : S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≤ S.projectedUnitValuation (pointYProduct / u i ^ 2) := by rw [← hOrderedValueEqQuotient, hmax]; exact hY.1
    have h2 : S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hTwoNe2)) (pow_ne_zero _ hN.2.2.1)
    rw [h0, map_zero] at h1
    exact h2 (le_antisymm h1 zero_le)
  have hle : ∀ d, S.w d (pointYProduct / u i ^ 2) ≤ S.projectedUnitValuation (pointYProduct / u i ^ 2) := by
    intro d
    rw [← hya d, ← hOrderedValueEqQuotient, hmax]
    refine le_trans ?_ (hY.2 d)
    unfold maxSwappedBound
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact le_max_left _ _
    · rw [List.mem_singleton.1 h]; exact le_max_right _ _
  intro d
  rw [hya d, maximizer_persists_without_symmetry.direction_eq_base_of_all_le S hG hle d, ← hOrderedValueEqQuotient, hmax]

end ArithmeticCore.QuadrilateralBound
