/- Reading edition
For an equation ∑ aᵢxᵢ = 1 in units outside T with no vanishing subsum, prepend −1 to the summands. Check
the subsum condition and bound the logarithmic radical of this enlarged vector, then compare heights.
-/

module
public import P.Roth.U.UnitEquationAndIntegerRadicalReductions
public import P.Roth.S.ScalarHeightsAndFinitePlaceSupport
public import P.Roth.S.SingleCoordinateHeightBound
public import P.Roth.A.AffineHeightCoordinateProducts

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem infinite_place_neg_one (w : InfinitePlace K) : w (-1) = 1 := by
  rw [← w.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one]

private theorem finite_place_neg_one (v : FinitePlace K) : v (-1) = 1 := by
  rw [map_neg_eq_map, map_one]

private theorem sum_unit_equation_vector_eq_zero {n : ℕ} (a x : Fin n → K) (h : ∑ i, a i * x i = 1) :
    ∑ j, augmentedUnitEquation a x j = 0 := by
  rw [Fin.sum_univ_succ]
  simp [augmentedUnitEquation, h]

private theorem no_vanishing_subsum_of_unit_equation {n : ℕ} (a x : Fin n → K) (h : ∑ i, a i * x i = 1)
    (hI : ∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) :
    NoVanishingSubsum (augmentedUnitEquation a x) := by
  classical
  have tail : ∀ J : Finset (Fin (n + 1)), J.Nonempty → (0 : Fin (n + 1)) ∉ J →
      ∑ j ∈ J, augmentedUnitEquation a x j ≠ 0 := by
    intro J hJNonempty h0
    have hinj : Set.InjOn Fin.succ (Fin.succ ⁻¹' (J : Set (Fin (n + 1)))) :=
      (Fin.succ_injective n).injOn
    rw [← Finset.sum_preimage Fin.succ J hinj (augmentedUnitEquation a x)
      (fun j hj hr => absurd (Set.mem_range.2 (Fin.exists_succ_eq.2 fun h' => h0 (h' ▸ hj))) hr)]
    simp only [augmentedUnitEquation, Fin.cons_succ]
    apply hI
    obtain ⟨j, hj⟩ := hJNonempty
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun h' : j = 0 => h0 (h' ▸ hj)
    exact ⟨i, Finset.mem_preimage.2 hj⟩
  intro I hI0 hICond
  by_cases h0 : (0 : Fin (n + 1)) ∈ I
  · have hc : (Iᶜ).Nonempty := Finset.nonempty_iff_ne_empty.2 fun he => hICond ((Finset.compl_eq_empty_iff I).1 he)
    have hc0 : (0 : Fin (n + 1)) ∉ Iᶜ := by simpa [Finset.mem_compl] using h0
    have hs : ∑ j ∈ I, augmentedUnitEquation a x j + ∑ j ∈ Iᶜ, augmentedUnitEquation a x j = 0 := by
      rw [Finset.sum_add_sum_compl]
      exact sum_unit_equation_vector_eq_zero a x h
    intro hZero
    rw [hZero, zero_add] at hs
    exact tail _ hc hc0 hs
  · exact tail I hI0 h0

private theorem affine_height_cons_neg_one_eq {n : ℕ} (a : Fin n → K) :
    absoluteLogProjectiveHeight (Fin.cons (-1) a : Fin (n + 1) → K) = absoluteLogProjectiveHeight (Fin.cons 1 a : Fin (n + 1) → K) := by
  have hw : ∀ w : InfinitePlace K,
      infiniteNorm2 w (Fin.cons (-1) a : Fin (n + 1) → K) = infiniteNorm2 w (Fin.cons 1 a : Fin (n + 1) → K) := by
    intro w
    unfold infiniteNorm2
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [infinite_place_neg_one]
    · simp
  have hWitness : ∀ v : FinitePlace K,
      finiteNorm2 v (Fin.cons (-1) a : Fin (n + 1) → K) = finiteNorm2 v (Fin.cons 1 a : Fin (n + 1) → K) := by
    intro v
    unfold finiteNorm2
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finite_place_neg_one]
    · simp
  simp only [absoluteLogProjectiveHeight, relativeMultiplicativeHeight, hw, hWitness]

private theorem form_height_le_affine_add {n : ℕ} (a x : Fin n → K) (ha : ∀ i, a i ≠ 0) :
    formHeight2 x ≤ absoluteLogProjectiveHeight (augmentedUnitEquation a x) + n * formHeight2 a := by
  have ha' : ∀ i, (Fin.cons (-1) a : Fin (n + 1) → K) i ≠ 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using ha j
  have h := (affine_height_coordwise_mul_bound K n (Fin.cons (-1) a) (Fin.cons 1 x) ha').2
  have e : (fun i => (Fin.cons (-1) a : Fin (n + 1) → K) i * (Fin.cons 1 x : Fin (n + 1) → K) i) =
      augmentedUnitEquation a x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [augmentedUnitEquation]
  rw [e, affine_height_cons_neg_one_eq] at h
  exact h

private theorem ite_le_of_imp_le {P : Prop} [Decidable P] {N G : ℝ} (hG : P → N ≤ G) (hGNonneg : 0 ≤ G) :
    (if P then N else 0) ≤ G := by
  split_ifs with h
  exacts [hG h, hGNonneg]

private theorem log_radical_unit_equation_vector_le {n : ℕ} (T : Finset (FinitePlace K)) (a x : Fin n → K)
    (hx : ∀ i, isUnitOutside T (x i)) (ha : ∀ i, a i ≠ 0) :
    logRadical2 (augmentedUnitEquation a x) ≤ Real.log (placesNormProduct T) / (Module.finrank ℚ K : ℝ) + 2 * n * formHeight2 a := by
  classical
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  let N : FinitePlace K → ℝ := fun v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hNNonneg : ∀ v, 0 ≤ N v := fun v => Real.log_natCast_nonneg _
  let localTerm : FinitePlace K → ℝ := fun v => if v ∈ T then N v else 0
  let g : Fin n → FinitePlace K → ℝ := fun i v => if v (a i) ≠ 1 then N v else 0
  have hg0 : ∀ i v, 0 ≤ g i v := fun i v => by
    dsimp only [g]
    split_ifs
    exacts [hNNonneg v, le_rfl]
  have hTermNonneg : ∀ v, 0 ≤ localTerm v := fun v => by
    dsimp only [localTerm]
    split_ifs
    exacts [hNNonneg v, le_rfl]
  have hGNonneg : ∀ v, 0 ≤ localTerm v + ∑ i, g i v := fun v =>
    add_nonneg (hTermNonneg v) (Finset.sum_nonneg fun i _ => hg0 i v)
  have hgs : ∀ i, Function.HasFiniteSupport (g i) := by
    intro i
    have hS : (Function.mulSupport fun v : FinitePlace K => v (a i)).Finite :=
      FinitePlace.hasFiniteMulSupport (ha i)
    refine hS.subset fun v hWitness => ?_
    by_contra h
    simp only [Function.mem_mulSupport, ne_eq, not_not] at h
    exact hWitness (by simp [g, h])
  have hTs : Function.HasFiniteSupport localTerm := by
    refine T.finite_toSet.subset fun v hWitness => ?_
    by_contra h
    have h' : v ∉ T := fun hm => h (Finset.mem_coe.2 hm)
    exact hWitness (by simp [localTerm, h'])
  have hSumFiniteSupport : Function.HasFiniteSupport fun v => ∑ i, g i v :=
    Function.HasFiniteSupport.sum (fun i => hgs i) Finset.univ
  have hFiniteSupp : Function.HasFiniteSupport fun v => localTerm v + ∑ i, g i v := hTs.add hSumFiniteSupport
  have key : ∀ v : FinitePlace K, (∃ i j, v (augmentedUnitEquation a x i) ≠ v (augmentedUnitEquation a x j)) →
      N v ≤ localTerm v + ∑ i, g i v := by
    intro v hvCond
    by_cases hT : v ∈ T
    · have e : localTerm v = N v := if_pos hT
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hg0 i v
      linarith
    · have hex : ∃ i, v (a i) ≠ 1 := by
        by_contra imported_bound_spec
        push_neg at imported_bound_spec
        obtain ⟨i, j, hij⟩ := hvCond
        have h1 : ∀ k, v (augmentedUnitEquation a x k) = 1 := by
          intro k
          refine Fin.cases ?_ (fun m => ?_) k
          · simp [augmentedUnitEquation, finite_place_neg_one]
          · simp [augmentedUnitEquation, imported_bound_spec m, (hx m).2 v hT]
        exact hij (by rw [h1, h1])
      obtain ⟨i, hi⟩ := hex
      have e : g i v = N v := if_pos hi
      have := Finset.single_le_sum (f := fun k => g k v) (fun k _ => hg0 k v) (Finset.mem_univ i)
      linarith [hTermNonneg v]
  have hFinsumEq : ∑ᶠ v, localTerm v = Real.log (placesNormProduct T) := by
    rw [finsum_eq_sum_of_support_subset localTerm (s := T) fun v hWitness => ?_]
    · rw [placesNormProduct, Real.log_prod fun v _ => ?_]
      · exact Finset.sum_congr rfl fun v hWitness => if_pos hWitness
      · have := HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
        exact Nat.cast_ne_zero.2 (by omega)
    · by_contra h
      have h' : v ∉ T := fun hm => h (Finset.mem_coe.2 hm)
      exact hWitness (by simp [localTerm, h'])
  have hgi : ∀ i, ∑ᶠ v, g i v ≤ 2 * formHeight2 a * (Module.finrank ℚ K : ℝ) := by
    intro i
    have h5 := (scalar_height_and_support_bounds K).2.2.2.2 (a i) (ha i)
    have hc := form_height_single_le K n a i
    rw [div_le_iff₀ hd] at h5
    exact h5.trans (mul_le_mul_of_nonneg_right (by linarith) hd.le)
  unfold logRadical2
  rw [div_le_iff₀ hd]
  refine le_trans (finsum_le_finsum ?_ hFiniteSupp fun v => ite_le_of_imp_le (key v) (hGNonneg v)) ?_
  · refine hFiniteSupp.subset fun v hWitness => ?_
    by_contra h
    have h0 : localTerm v + ∑ i, g i v = 0 := by simpa using h
    apply hWitness
    dsimp only
    split_ifs with hP
    · have := key v hP
      have hNDef : N v = Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := rfl
      linarith [hNNonneg v]
    · rfl
  rw [finsum_add_distrib hTs hSumFiniteSupport, hFinsumEq,
    finsum_sum_comm Finset.univ (fun v i => g i v) fun i _ => hgs i]
  have hsum : ∑ i, ∑ᶠ v, g i v ≤ ∑ _i : Fin n, 2 * formHeight2 a * (Module.finrank ℚ K : ℝ) :=
    Finset.sum_le_sum fun i _ => hgi i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have e : (Real.log (placesNormProduct T) / (Module.finrank ℚ K : ℝ) + 2 * n * formHeight2 a) * (Module.finrank ℚ K : ℝ) =
      Real.log (placesNormProduct T) + n * (2 * formHeight2 a * (Module.finrank ℚ K : ℝ)) := by
    field_simp
  rw [e]
  linarith

theorem unit_equation_height_radical_reduction : UnitEquationHeightRadicalReduction := by
  intro K _ _ n T a x hx hsum hI
  have ha : ∀ i, a i ≠ 0 := fun i h0 => hI {i} (Finset.singleton_nonempty i) (by simp [h0])
  exact ⟨no_vanishing_subsum_of_unit_equation a x hsum hI, log_radical_unit_equation_vector_le T a x hx ha,
    form_height_le_affine_add a x ha⟩

end ArithmeticCore.Roth2.Subspace2
