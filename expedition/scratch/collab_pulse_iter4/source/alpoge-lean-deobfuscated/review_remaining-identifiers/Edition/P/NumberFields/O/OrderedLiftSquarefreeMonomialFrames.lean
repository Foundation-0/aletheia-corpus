/- Reading edition
Proves the squarefree monomial derivative rows are independent by unitriangularity.
Splits subsets according to membership of the new index to form blocks,
counts the subsets and bounds the block budgets for the ordered lift.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination

private theorem linear_independent_of_unitriangular {K ι : Type} [Field K] [Finite ι]
    (c : ι → ℕ) (v : ι → ι → K) (hd : ∀ i, v i i = 1)
    (ho : ∀ i i', i' ≠ i → v i' i ≠ 0 → c i' < c i) : LinearIndependent K v := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg
  suffices h : ∀ m i, c i = m → g i = 0 from fun i => h _ i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi
    have hs := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
    rw [Finset.sum_eq_single i (fun i' _ hNonzero => ?_) (by simp)] at hs
    · simpa [hd] using hs
    · by_cases hWitness : v i' i = 0
      · simp [hWitness]
      · rw [ih (c i') (hi ▸ ho i i' hNonzero hWitness) i' rfl, zero_mul]

private theorem frame_squarefree_derivative {A : LocalExpansionData} {r : ℕ} (s : Fin r → A.CoordPolynomial) (T : Finset (Fin r))
    (P : A.pairConsistencyIndicator) : IsFrameAtPrime P fun I I' : {I // I ⊆ T} => squarefreeMonomialDerivative s I.1 I'.1 := by
  refine linear_independent_of_unitriangular (fun I => I.1.card) _ (fun I => ?_)
    (fun I I' hNonzero hWitness => ?_)
  · simp [Matrix.of_apply, squarefreeMonomialDerivative]
  · have hsub : I'.1 ⊆ I.1 := by
      by_contra h
      exact hWitness (by simp only [Matrix.of_apply, squarefreeMonomialDerivative, h, ↓reduceIte, map_zero,
        WittVector.zero_coeff])
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun h => hNonzero (Subtype.ext h)⟩)

private def unitEquivSubsetEmpty (r : ℕ) : Unit ≃ {I : Finset (Fin r) // I ⊆ ∅} where
  toFun _ := ⟨∅, Finset.Subset.refl _⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv I := Subtype.ext (Finset.subset_empty.mp I.2).symm

private def subsetInsertMap {r : ℕ} (a : Fin r) (T : Finset (Fin r)) :
    {I // I ⊆ T} ⊕ {I // I ⊆ T} → {I // I ⊆ insert a T}
  | .inl I => ⟨I.1, I.2.trans (Finset.subset_insert a T)⟩
  | .inr I => ⟨insert a I.1, Finset.insert_subset_insert a I.2⟩

private theorem subset_insert_map_bijective {r : ℕ} {a : Fin r} {T : Finset (Fin r)} (ha : a ∉ T) :
    Function.Bijective (subsetInsertMap a T) := by
  have hI : ∀ I : {I // I ⊆ T}, a ∉ I.1 := fun I h => ha (I.2 h)
  constructor
  · rintro (I | I) (J | J) h <;> simp only [subsetInsertMap, Subtype.mk.injEq] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hI I (by rw [h]; exact Finset.mem_insert_self _ _)).elim
    · exact (hI J (by rw [← h]; exact Finset.mem_insert_self _ _)).elim
    · exact congrArg Sum.inr (Subtype.ext (by
        rw [← Finset.erase_insert (hI I), h, Finset.erase_insert (hI J)]))
  · intro K
    by_cases hK : a ∈ K.1
    · exact ⟨.inr ⟨K.1.erase a, Finset.subset_insert_iff.mp K.2⟩,
        Subtype.ext (Finset.insert_erase hK)⟩
    · exact ⟨.inl ⟨K.1, (Finset.subset_insert_iff_of_notMem hK).mp K.2⟩, rfl⟩

private def sumSubsetsEquivSubsetsInsert {r : ℕ} {a : Fin r} {T : Finset (Fin r)} (ha : a ∉ T) :
    {I // I ⊆ T} ⊕ {I // I ⊆ T} ≃ {I // I ⊆ insert a T} :=
  Equiv.ofBijective _ (subset_insert_map_bijective ha)

private theorem derivative_insert_right {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hI : a ∉ I) (hIndexJ : a ∉ J) :
    squarefreeMonomialDerivative s I (insert a J) = s a * squarefreeMonomialDerivative s I J := by
  unfold squarefreeMonomialDerivative
  by_cases h : I ⊆ J
  · have h' : I ⊆ insert a J := (Finset.subset_insert_iff_of_notMem hI).mpr h
    simp only [h, h', ↓reduceIte, Finset.insert_sdiff_of_notMem _ hI]
    exact Finset.prod_insert fun h'' => hIndexJ (Finset.mem_sdiff.mp h'').1
  · have h' : ¬I ⊆ insert a J := mt (Finset.subset_insert_iff_of_notMem hI).mp h
    simp only [h, h', ↓reduceIte, mul_zero]

private theorem derivative_insert_both {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hI : a ∉ I) (hIndexJ : a ∉ J) :
    squarefreeMonomialDerivative s (insert a I) (insert a J) = squarefreeMonomialDerivative s I J := by
  simp only [squarefreeMonomialDerivative, Finset.insert_subset_insert_iff hI, Finset.insert_sdiff_insert,
    Finset.sdiff_insert_of_notMem hIndexJ]

private theorem derivative_insert_left_eq_zero {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hIndexJ : a ∉ J) : squarefreeMonomialDerivative s (insert a I) J = 0 := by
  have h : ¬insert a I ⊆ J := fun h => hIndexJ (h (Finset.mem_insert_self a I))
  simp only [squarefreeMonomialDerivative, h, ↓reduceIte]

private theorem derivative_insert_block {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {T : Finset (Fin r)} (ha : a ∉ T) (β l : {I // I ⊆ T} ⊕ {I // I ⊆ T}) :
    squarefreeMonomialDerivative s (sumSubsetsEquivSubsetsInsert ha β).1 (sumSubsetsEquivSubsetsInsert ha l).1 = addRowsWithCoefficients Sum.inl Sum.inr (fun _ => s a)
      (blockDiagWeights (fun I I' : {I // I ⊆ T} => squarefreeMonomialDerivative s I.1 I'.1)
        fun I I' : {I // I ⊆ T} => squarefreeMonomialDerivative s I.1 I'.1) β l := by
  have hI : ∀ I : {I // I ⊆ T}, a ∉ I.1 := fun I h => ha (I.2 h)
  simp only [sumSubsetsEquivSubsetsInsert, Equiv.ofBijective_apply, addRowsWithCoefficients]
  rcases β with I | I <;> rcases l with J | J <;>
    simp [subsetInsertMap, blockDiagWeights, derivative_insert_right s (hI I) (hI J),
      derivative_insert_both s (hI I) (hI J), derivative_insert_left_eq_zero s (hI J)]

private theorem prime_selection_congr_equiv (hB : BasicLiftProperties) {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n}
    (hU : L.ParameterConditions) {𝒜 σ 𝒜' σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] (e : 𝒜 ≃ 𝒜') (f : σ ≃ σ')
    {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.CoordPolynomial} {o : σ → ℕ} {D : ℝ} {c : ℕ} (h : L.AbcCriteria z w o D c)
    {z' : 𝒜' → ℝ} {w' : σ' → 𝒜' → A.CoordPolynomial} {o' : σ' → ℕ} (hz : ∀ l, z' (e l) = z l)
    (hw : ∀ α l, w' (f α) (e l) = w α l) (ho : ∀ α, o' (f α) = o α) :
    L.AbcCriteria z' w' o' D c := by
  classical
  unfold LiftParameters.AbcCriteria at h ⊢
  have h1 := (((hB L hU).2 z w).2 _ _ c h).2.1 f.symm f.symm.injective
    fun q hq => (hq (f.symm.surjective q.1)).elim
  have h2 := (((hB L hU).2 z (w ∘ f.symm)).2 _ _ c h1).2.2 e z' w' e.injective (funext hz)
    fun α v => (Fintype.sum_equiv e _ _ fun l => ?_).symm
  · have ha' : orderIndicator (n := n) o' = fun q => orderIndicator o (f.symm q.1, q.2) :=
      funext fun q => by simp only [orderIndicator, ← ho, f.apply_symm_apply]
    rw [ha']
    exact h2
  · have := hw (f.symm α) l
    rw [f.apply_symm_apply] at this
    simp [this]

private theorem succ_pow_succ_add_pow_le_succ_succ_pow2 (t j : ℕ) :
    (t + 1) ^ (j + 1) + (t + 1) ^ j ≤ (t + 1 + 1) ^ (j + 1) := by
  have h := Nat.pow_le_pow_left (Nat.le_succ (t + 1)) j
  rw [pow_succ, pow_succ]
  nlinarith

private theorem scaled_pow_sub_three_recurrence (c₀ t k : ℕ) :
    (c₀ + 3) * (t + 1) ^ (k + 1) - 3 + ((c₀ + 3) * (t + 1) ^ k - 3) + 2 + 1 ≤
      (c₀ + 3) * (t + 1 + 1) ^ (k + 1) - 3 := by
  have h := Nat.mul_le_mul_left (c₀ + 3) (succ_pow_succ_add_pow_le_succ_succ_pow2 t k)
  have h1 := Nat.one_le_pow k (t + 1) (by omega)
  have h2 : 3 ≤ (c₀ + 3) * (t + 1) ^ k := by nlinarith
  have h3 : 3 ≤ (c₀ + 3) * (t + 1) ^ (k + 1) := by
    have := Nat.one_le_pow (k + 1) (t + 1) (by omega)
    nlinarith
  rw [mul_add] at h
  generalize (c₀ + 3) * (t + 1) ^ (k + 1) = X at h h3 ⊢
  generalize (c₀ + 3) * (t + 1) ^ k = Y at h h2 ⊢
  generalize (c₀ + 3) * (t + 1 + 1) ^ (k + 1) = Z at h ⊢
  omega

private theorem small_subsets_count_le {r : ℕ} (T : Finset (Fin r)) (j : ℕ) :
    (∑ I ∈ T.powerset, if I.card ≤ j then 1 else 0 : ℕ) ≤ (T.card + 1) ^ j := by
  induction T using Finset.induction_on generalizing j with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, zero_le,
      ↓reduceIte, zero_add, one_pow, le_refl]
  | insert a T ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha]
    have hc : (∑ I ∈ T.powerset, if (insert a I).card ≤ j then 1 else 0 : ℕ) =
        ∑ I ∈ T.powerset, if I.card + 1 ≤ j then 1 else 0 :=
      Finset.sum_congr rfl fun I hI => by
        rw [Finset.card_insert_of_notMem fun h => ha (Finset.mem_powerset.mp hI h)]
    rw [hc]
    cases j with
    | zero =>
      have h0 : (∑ I ∈ T.powerset, if I.card + 1 ≤ 0 then 1 else 0 : ℕ) = 0 :=
        Finset.sum_eq_zero fun I _ => by simp
      have h1 := ih 0
      rw [pow_zero] at h1 ⊢
      omega
    | succ j =>
      have h0 : (∑ I ∈ T.powerset, if I.card + 1 ≤ j + 1 then 1 else 0 : ℕ) =
          ∑ I ∈ T.powerset, if I.card ≤ j then 1 else 0 :=
        Finset.sum_congr rfl fun I _ => by simp only [Nat.add_le_add_iff_right]
      have h1 := ih (j + 1)
      have h2 := ih j
      have h3 := succ_pow_succ_add_pow_le_succ_succ_pow2 T.card j
      omega

private theorem sum_sub_card_subsets_le {r n : ℕ} (S : Finset (Fin r)) (j : ℕ) (hS : S.card ≤ r)
    (hj : j ≤ n) : ∑ I : {I // I ⊆ S}, (j - I.1.card) ≤ n * (r + 1) ^ n := by
  have h1 : ∀ I : {I // I ⊆ S}, j - I.1.card ≤ j * (if I.1.card ≤ j then 1 else 0) :=
    fun I => by split_ifs with h <;> omega
  calc ∑ I : {I // I ⊆ S}, (j - I.1.card)
      ≤ ∑ I : {I // I ⊆ S}, j * (if I.1.card ≤ j then 1 else 0) :=
        Finset.sum_le_sum fun I _ => h1 I
    _ = j * ∑ I ∈ S.powerset, (if I.card ≤ j then 1 else 0) := by
        rw [← Finset.mul_sum, Finset.sum_subtype S.powerset fun _ => Finset.mem_powerset]
    _ ≤ j * (S.card + 1) ^ j := Nat.mul_le_mul_left _ (small_subsets_count_le S j)
    _ ≤ n * (r + 1) ^ n := Nat.mul_le_mul hj
        ((Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_le_pow_right (by omega) hj))

private theorem card_subsets_eq_two_pow {r : ℕ} (S : Finset (Fin r)) :
    Fintype.card {I // I ⊆ S} = 2 ^ S.card := by
  rw [Fintype.card_of_subtype S.powerset fun _ => Finset.mem_powerset, Finset.card_powerset]

private theorem linear_bound_of_quadratic_bound {n c₀ P U : ℕ} (hn : 0 < n) (hP : 1 ≤ P)
    (h : 100 * n ^ 2 * (c₀ + 1) * P ≤ U) : 8 * (n * P) + 12 + 2 * ((c₀ + 3) * P) ≤ U := by
  have hn2 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  have h1 : n * P ≤ n ^ 2 * (c₀ + 1) * P := by
    have : n ≤ n ^ 2 * (c₀ + 1) := hn2.trans (Nat.le_mul_of_pos_right _ (by omega))
    exact Nat.mul_le_mul_right _ this
  have h2 : (c₀ + 1) * P ≤ n ^ 2 * (c₀ + 1) * P := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h3 : 1 ≤ (c₀ + 1) * P := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h4 : (c₀ + 3) * P ≤ 3 * ((c₀ + 1) * P) := by nlinarith
  rw [mul_assoc, mul_assoc] at h
  rw [mul_assoc] at h1 h2
  omega

private theorem rank_succ_le_scale {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n} (hU : L.ParameterConditions) {H T : ℝ}
    {G : WeightedIntegralPresentation A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : AdmissibleScale L G c₀) : G.r + 1 ≤ L.U := by
  have h := hF.count.2
  have hn : n ≠ 0 := (hU.sizes2.2.1).ne'
  have h1 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn _
  have h2 : 1 ≤ 100 * n ^ 2 * (c₀ + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc G.r + 1 ≤ (G.r + 1) ^ n := h1
    _ ≤ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ h2
    _ ≤ L.U := h

private theorem sub_step_mul_mem_bounds {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n} (hU : L.ParameterConditions) {H T : ℝ}
    {G : WeightedIntegralPresentation A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : AdmissibleScale L G c₀) {m : ℕ} (hm : m ≤ G.r) :
    L.x ≤ L.J - (G.ℓ + 4 * L.x) * m ∧ L.J - (G.ℓ + 4 * L.x) * m ≤ L.J := by
  have hHundredLeU : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.sizes2.1
  have hxU : (L.U : ℝ) ≤ L.x := hU.size.2.2.2
  have hx0 : 0 ≤ L.x := by linarith
  have hH : 1 ≤ L.H := hU.size.2.2.1
  have hUSqLePow : (L.U : ℝ) ^ 2 ≤ (L.U : ℝ) ^ 36 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hUx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have := hU.size.1
    have : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    nlinarith
  have hxJ : 4 * L.U * L.x ≤ 3 / 4 * L.J := by
    have h1 : (L.U : ℝ) ^ 2 * L.x ≤ (L.U : ℝ) ^ 36 * L.x := mul_le_mul_of_nonneg_right hUSqLePow hx0
    have h2 : 100 * L.U * L.x ≤ (L.U : ℝ) ^ 2 * L.x := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHundredLeU (by linarith)) hx0
    nlinarith
  have hℓ := G.weight
  have hFSize := hF.size.1
  have hm' : (m : ℝ) ≤ G.r := by exact_mod_cast hm
  have hr : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast rank_succ_le_scale hU hF
  have h1 : G.ℓ * m ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hm' hℓ.1
  have h2 : L.x * m ≤ L.x * G.r := mul_le_mul_of_nonneg_left hm' hx0
  have h3 : L.x * (G.r + 1) ≤ L.x * L.U := mul_le_mul_of_nonneg_left hr hx0
  have h4 : 0 ≤ (G.ℓ + 4 * L.x) * m := mul_nonneg (by linarith) (Nat.cast_nonneg m)
  constructor <;> nlinarith

private theorem block_budget_bounds {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n} (hU : L.ParameterConditions) {H T : ℝ}
    {G : WeightedIntegralPresentation A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : AdmissibleScale L G c₀) {i : ℕ}
    {I : Finset (Fin G.r)} (h : i + I.card ≤ G.r) :
    L.x ≤ blockOfSubmodules (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I ∧
      blockOfSubmodules (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I ≤ L.J := by
  have e : blockOfSubmodules (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I =
      L.J - (G.ℓ + 4 * L.x) * ((i + I.card : ℕ) : ℝ) := by
    unfold blockOfSubmodules
    push_cast
    ring
  rw [e]
  exact sub_step_mul_mem_bounds hU hF h

private theorem nat_weighted_sum_bounds {ι : Type} [Fintype ι] (o : ι → ℕ) (z : ι → ℝ) (J : ℝ)
    (h0 : ∀ l, 0 ≤ z l) (hIndexJ : ∀ l, z l ≤ J) :
    0 ≤ ∑ l, (o l : ℝ) * z l ∧ ∑ l, (o l : ℝ) * z l ≤ J * ((∑ l, o l : ℕ) : ℝ) := by
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (h0 l), ?_⟩
  rw [Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => by
    rw [mul_comm J]
    exact mul_le_mul_of_nonneg_left (hIndexJ l) (Nat.cast_nonneg _)

private theorem weighted_transfer_le {κ lam J U D M c : ℝ} (hκ : κ ≤ 2 / 5 * lam ^ 2) (hIndexJ : 0 ≤ J)
    (hU : 0 < U) (hD0 : 0 ≤ D) (hD : D ≤ J * (2 * M)) (hc : c ≤ U) (hM : 8 / 5 * M + 2 ≤ U) :
    2 * (κ * D + c * (lam ^ 2 * J / U)) ≤ U * lam ^ 2 * J := by
  have hΛ : 0 ≤ lam ^ 2 * J := mul_nonneg (sq_nonneg _) hIndexJ
  have h1 : κ * D ≤ 2 / 5 * lam ^ 2 * (J * (2 * M)) :=
    mul_le_mul hκ hD hD0 (by positivity)
  have h2 : c * (lam ^ 2 * J / U) ≤ lam ^ 2 * J := by
    rw [← mul_div_assoc, div_le_iff₀ hU]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right hM hΛ
  nlinarith

theorem ordered_lift_step : orderedLiftStep := by
  intro hB hO hM hSp hSB A n L hU H T G c₀ hF S
  have hx0 : 0 ≤ L.x := by linarith [hU.size.2.2.2, (show (0 : ℝ) ≤ L.U from Nat.cast_nonneg _)]
  have hJNonneg : 0 ≤ L.J := by
    have := (sub_step_mul_mem_bounds hU hF (Nat.zero_le G.r)).1
    rw [Nat.cast_zero, mul_zero, sub_zero] at this
    linarith
  induction S using Finset.induction_on with
  | empty =>
    intro i j hi hj
    have hi' : i ≤ G.r := by simpa using hi
    have h1 := hF.base.2 i hi' j hj
    have hc : (c₀ + 3) * ((∅ : Finset (Fin G.r)).card + 1) ^ j - 3 = c₀ := by simp
    have hD : ∑ I : {I // I ⊆ (∅ : Finset (Fin G.r))}, ((j - I.1.card : ℕ) : ℝ) *
        blockOfSubmodules (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1 =
        j * (L.J - (G.ℓ + 4 * L.x) * i) := by
      rw [← (unitEquivSubsetEmpty G.r).sum_comp]
      simp [unitEquivSubsetEmpty, blockOfSubmodules]
    rw [hc, hD]
    exact prime_selection_congr_equiv hB hU (unitEquivSubsetEmpty G.r) (unitEquivSubsetEmpty G.r) h1
      (fun _ => by simp [unitEquivSubsetEmpty, blockOfSubmodules])
      (fun _ _ => by simp [unitEquivSubsetEmpty, squarefreeMonomialDerivative]) fun _ => by simp [unitEquivSubsetEmpty]
  | insert a S ha ih =>
    intro i j hi hj
    have hct : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
    rw [hct] at hi ⊢
    rcases j with _ | k
    · have h0 := hSB L hU
        (fun I : {I // I ⊆ insert a S} => blockOfSubmodules (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
        (fun I I' : {I // I ⊆ insert a S} => squarefreeMonomialDerivative G.s I.1 I'.1) 0 0 0
      have h1 := (h0.2 (h0.1 fun P => frame_squarefree_derivative G.s _ P)).1 0
        ((c₀ + 3) * (S.card + 1 + 1) ^ 0 - 3) le_rfl (Nat.zero_le _)
      simp only [Nat.zero_sub, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
      exact h1
    · have hX := ih i (k + 1) (by omega) hj
      have hY := ih (i + 1) k (by omega) (by omega)
      set currentWeight := fun I : {I // I ⊆ S} =>
        blockOfSubmodules (L.J - (G.ℓ + 4 * L.x) * (i : ℕ)) (G.ℓ + 4 * L.x) I.1 with hzSpec4
      set nextWeight := fun I : {I // I ⊆ S} =>
        blockOfSubmodules (L.J - (G.ℓ + 4 * L.x) * ((i + 1 : ℕ) : ℝ)) (G.ℓ + 4 * L.x) I.1 with hZIm
      set subsetRelation := fun I I' : {I // I ⊆ S} => squarefreeMonomialDerivative G.s I.1 I'.1 with hPairDef
      set currentDeficit := fun I : {I // I ⊆ S} => k + 1 - I.1.card with hWeightDef3
      set nextDeficit := fun I : {I // I ⊆ S} => k - I.1.card with hOrderY
      set currentWeightedSum := ∑ I : {I // I ⊆ S}, ((k + 1 - I.1.card : ℕ) : ℝ) * currentWeight I with hDX
      set nextWeightedSum := ∑ I : {I // I ⊆ S}, ((k - I.1.card : ℕ) : ℝ) * nextWeight I with hDRelation
      set currentBound := (c₀ + 3) * (S.card + 1) ^ (k + 1) - 3 with hConstLe
      set nextBound := (c₀ + 3) * (S.card + 1) ^ k - 3 with hConstMulLe
      have hP1 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
      have hN := linear_bound_of_quadratic_bound hU.sizes2.2.1 hP1 hF.count.2
      have hDeficitSumLe : ∑ I, currentDeficit I ≤ n * (G.r + 1) ^ n := sum_sub_card_subsets_le S (k + 1) (by omega) hj
      have hsY : ∑ I, nextDeficit I ≤ n * (G.r + 1) ^ n := sum_sub_card_subsets_le S k (by omega) (by omega)
      have hNLeMulPow : n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_right _ hP1
      have hpX : (S.card + 1) ^ (k + 1) ≤ (G.r + 1) ^ n :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hj)
      have hCardPowLe : (S.card + 1) ^ k ≤ (G.r + 1) ^ n :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hSpanLe6 : currentBound ≤ (c₀ + 3) * (G.r + 1) ^ n :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hpX)
      have hOtherLe : nextBound ≤ (c₀ + 3) * (G.r + 1) ^ n :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hCardPowLe)
      have hcard : Fintype.card {I // I ⊆ S} ≤ 2 ^ G.r := by
        rw [card_subsets_eq_two_pow]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hFCount := hF.count.1
      have hXAuxRange : ∀ I, L.x ≤ currentWeight I ∧ currentWeight I ≤ L.J := fun I =>
        block_budget_bounds hU hF (by have := Finset.card_le_card I.2; omega)
      have hAuxRange : ∀ I, L.x ≤ nextWeight I ∧ nextWeight I ≤ L.J := fun I =>
        block_budget_bounds hU hF (by have := Finset.card_le_card I.2; omega)
      have hSubsetXRange : 0 ≤ currentWeightedSum ∧ currentWeightedSum ≤ L.J * ((∑ I, currentDeficit I : ℕ) : ℝ) :=
        nat_weighted_sum_bounds currentDeficit currentWeight L.J (fun I => hx0.trans (hXAuxRange I).1) fun I => (hXAuxRange I).2
      have hOtherRange : 0 ≤ nextWeightedSum ∧ nextWeightedSum ≤ L.J * ((∑ I, nextDeficit I : ℕ) : ℝ) :=
        nat_weighted_sum_bounds nextDeficit nextWeight L.J (fun I => hx0.trans (hAuxRange I).1) fun I => (hAuxRange I).2
      have hCardSum5 : ((∑ I, currentDeficit I : ℕ) : ℝ) + ((∑ I, nextDeficit I : ℕ) : ℝ) ≤ 2 * (n * (G.r + 1) ^ n : ℕ) := by
        have : ∑ I, currentDeficit I + ∑ I, nextDeficit I ≤ 2 * (n * (G.r + 1) ^ n) := by omega
        exact_mod_cast this
      have hD : currentWeightedSum + nextWeightedSum ≤ L.J * (2 * (n * (G.r + 1) ^ n : ℕ)) := by nlinarith
      have hCountLeU : (8 * (n * (G.r + 1) ^ n) + 12 : ℕ) ≤ (L.U : ℝ) := by
        exact_mod_cast (show 8 * (n * (G.r + 1) ^ n) + 12 ≤ L.U by omega)
      have hURealPos : (0 : ℝ) < L.U := by exact_mod_cast (show 0 < L.U by omega)
      push_cast at hCountLeU
      have hCombinedWeights : L.withinBounds (Sum.elim currentWeight nextWeight) (orderIndicator (Sum.elim currentDeficit nextDeficit))
          (L.S.κ * (currentWeightedSum + nextWeightedSum) + ((currentBound + nextBound + 1 : ℕ) : ℝ) * L.transferCost) (currentBound + nextBound) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [Fintype.card_sum]
          omega
        · rintro (I | I)
          · exact (hXAuxRange I).1
          · exact (hAuxRange I).1
        · have h := (hO L.S (Sum.elim currentDeficit nextDeficit) (by rintro (I | I) <;> simp [hWeightDef3, hOrderY] <;> omega)).2.1
          rw [Fintype.sum_sum_type] at h
          refine h.trans ?_
          exact_mod_cast (show ∑ I, currentDeficit I + ∑ I, nextDeficit I ≤ L.U by omega)
        · unfold LiftParameters.transferCost LiftParameters.top
          have hc : ((currentBound + nextBound + 1 : ℕ) : ℝ) ≤ L.U := by
            exact_mod_cast (show currentBound + nextBound + 1 ≤ L.U by omega)
          exact weighted_transfer_le hU.lam.2.2 hJNonneg hURealPos (add_nonneg hSubsetXRange.1 hOtherRange.1) hD hc
            (by push_cast; linarith)
        · omega
      have hCombinedAux := ((hSB L hU currentWeight subsetRelation currentDeficit currentWeightedSum currentBound).2 hX).2.2.2.2.2 nextWeight subsetRelation nextDeficit nextWeightedSum nextBound hCombinedWeights hY
      have hCombinedBound : L.HarmonicBalance (Sum.elim currentWeight nextWeight) (Sum.elim currentDeficit nextDeficit) (currentWeightedSum + nextWeightedSum) (currentBound + nextBound + 2) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Fintype.card_sum]
          omega
        · rintro (I | I)
          · exact (hXAuxRange I).1
          · exact (hAuxRange I).1
        · rintro (I | I) <;> simp [hWeightDef3, hOrderY] <;> omega
        · rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr]
          omega
        · rw [abs_of_nonneg (add_nonneg hSubsetXRange.1 hOtherRange.1)]
          have := mul_le_mul_of_nonneg_right
            (show (8 * (n * (G.r + 1) ^ n : ℕ) : ℝ) ≤ L.U by push_cast; linarith) hJNonneg
          push_cast at hD this
          nlinarith
        · omega
      have hPl : IsDisjointPredecessorPairing (Sum.inl : {I // I ⊆ S} → _) Sum.inr (Sum.elim currentDeficit nextDeficit) :=
        ⟨by rw [Sum.elim_inl_inr]; exact Function.injective_id,
          fun β => by simp only [Sum.elim_inl, Sum.elim_inr, hWeightDef3, hOrderY]; omega⟩
      have hCombinedRelation : L.HasLabelSymmetry (Sum.elim currentWeight nextWeight) (blockDiagWeights subsetRelation subsetRelation) Sum.inl Sum.inr (G.ℓ + 2 * L.x) :=
        hM L hU currentWeight nextWeight subsetRelation subsetRelation id id (G.ℓ + 2 * L.x) (by omega) fun N hN b =>
          ⟨fun l => if l = b then N else 0, fun l => by
            by_cases hl : l = b
            · subst hl
              simp only [↓reduceIte]
              calc |(N : ℝ)| * Real.exp (nextWeight l + 2 * L.x)
                  ≤ Real.exp (G.ℓ + 2 * L.x) * Real.exp (nextWeight l + 2 * L.x) :=
                    mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le
                _ = Real.exp (currentWeight l) := by
                    rw [← Real.exp_add]
                    congr 1
                    simp only [hzSpec4, hZIm, blockOfSubmodules]
                    push_cast
                    ring
            · simp [hl, (Real.exp_pos _).le], fun α => by simp [tripleForm, hPairDef, mul_comm]⟩
      have hlh : logHouse (G.s a) ≤ G.ℓ := by
        unfold logHouse
        rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
        exact max_le (Real.one_le_exp G.weight.1) (G.house_le_of_places a)
      have hEllAddTwoXLeTwoJ : G.ℓ + 2 * L.x ≤ 2 * L.J := by
        have hr1 : (1 : ℝ) ≤ G.r := by exact_mod_cast Fin.pos a
        have h1 : G.ℓ ≤ G.ℓ * G.r := le_mul_of_one_le_right G.weight.1 hr1
        have h2 := (sub_step_mul_mem_bounds hU hF (le_refl G.r)).1
        have h3 : G.ℓ + 4 * L.x ≤ (G.ℓ + 4 * L.x) * G.r :=
          le_mul_of_one_le_right (by linarith [G.weight.1]) hr1
        linarith [G.weight.2, hF.size.1]
      have hSpCombined := hSp L hU (Sum.elim currentWeight nextWeight) (blockDiagWeights subsetRelation subsetRelation) (Sum.elim currentDeficit nextDeficit) Sum.inl Sum.inr
        (G.s a) (G.ℓ + 2 * L.x) (currentWeightedSum + nextWeightedSum) (currentBound + nextBound + 2) hCombinedBound hPl hCombinedRelation (by linarith) hEllAddTwoXLeTwoJ
        (fun v hWitness => G.off a v (by exact_mod_cast hWitness)) hCombinedAux
      have hmono := ((hSB L hU _ _ _ _ _).2 hSpCombined).1 (currentWeightedSum + nextWeightedSum)
        ((c₀ + 3) * (S.card + 1 + 1) ^ (k + 1) - 3) le_rfl (scaled_pow_sub_three_recurrence c₀ S.card k)
      have hI : ∀ I : {I // I ⊆ S}, (insert a I.1).card = I.1.card + 1 := fun I =>
        Finset.card_insert_of_notMem fun h => ha (I.2 h)
      have hz : ∀ l, blockOfSubmodules (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) (sumSubsetsEquivSubsetsInsert ha l).1 =
          Sum.elim currentWeight nextWeight l := by
        rintro (I | I)
        · rfl
        · simp only [sumSubsetsEquivSubsetsInsert, Equiv.ofBijective_apply, subsetInsertMap, Sum.elim_inr, hZIm,
            blockOfSubmodules, hI]
          push_cast
          ring
      have ho : ∀ β, k + 1 - (sumSubsetsEquivSubsetsInsert ha β).1.card = Sum.elim currentDeficit nextDeficit β := by
        rintro (I | I)
        · rfl
        · simp only [sumSubsetsEquivSubsetsInsert, Equiv.ofBijective_apply, subsetInsertMap, Sum.elim_inr, hOrderY, hI]
          omega
      have hInsertWeightedSum : ∑ K : {I // I ⊆ insert a S}, ((k + 1 - K.1.card : ℕ) : ℝ) *
          blockOfSubmodules (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) K.1 = currentWeightedSum + nextWeightedSum := by
        rw [← (sumSubsetsEquivSubsetsInsert ha).sum_comp]
        simp_rw [ho, hz]
        rw [Fintype.sum_sum_type]
        rfl
      rw [hInsertWeightedSum]
      exact prime_selection_congr_equiv hB hU (sumSubsetsEquivSubsetsInsert ha) (sumSubsetsEquivSubsetsInsert ha) hmono hz
        (fun β l => derivative_insert_block G.s ha β l) ho

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
