/- Reading edition
Combines finite and infinite place estimates for a scaled power tuple to bound weighted
prime logarithms by the height of reciprocal differences.
-/

module
public import P.Arithmetic.R.ReciprocalHeightBoundStatements
public import P.Arithmetic.F.FinitePlaceLogarithmsAndPoleOrders
public import P.Arithmetic.P.ProjectiveVanishingOrderOfInverses
public import P.Arithmetic.P.ProjectiveVanishingOrderOfProducts
public import P.Arithmetic.F.FiniteSupportOfProjectiveVanishingOrders

@[expose] public section

noncomputable section

namespace ArithmeticCore.ReciprocalDifferenceHeights

open NumberField Height IsDedekindDomain Real Module ArithmeticCore.ProjectiveVanishingOrders

private def increasingPairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2

private lemma card_increasing_pairs (n : ℕ) : (increasingPairs n).card = n.choose 2 := by
  classical
  set P := increasingPairs n
  have hswap : (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1).card = P.card := by
    refine Finset.card_bij (fun p _ => p.swap) (by simp [P, increasingPairs]) (by simp) ?_
    intro p hp
    exact ⟨p.swap, by simpa [P, increasingPairs] using hp, by simp⟩
  have hunion : P ∪ (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1) =
      (Finset.univ : Finset (Fin n)).offDiag := by
    ext p
    simp only [P, increasingPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag, ne_eq]
    omega
  have hdisj : Disjoint P (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [P, increasingPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    omega
  have h2 : P.card * 2 = n * (n - 1) := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.offDiag_card, hswap, Finset.card_univ, Fintype.card_fin] at this
    rw [Nat.mul_sub, mul_one]
    omega
  rw [Nat.choose_two_right, ← h2, Nat.mul_div_cancel _ two_pos]

section AuxLemmas25

variable {L : Type} [Field L] {n : ℕ}

private lemma abs_vandermonde_product_le (v : AbsoluteValue L ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hWitness : ∀ s t : L, v (s - t) ≤ c * max (v s) (v t)) (β : Fin n → L) {M : ℝ} (hMNonneg36 : 0 ≤ M)
    (hM : ∀ a, v (β a) ≤ M) :
    v ((∏ a, β a) * ∏ p ∈ increasingPairs n, (β p.1 - β p.2)) ≤
      c ^ (increasingPairs n).card * M ^ (n + (increasingPairs n).card) := by
  rw [map_mul, map_prod, map_prod]
  calc (∏ a, v (β a)) * ∏ p ∈ increasingPairs n, v (β p.1 - β p.2)
      ≤ (∏ _a : Fin n, M) * ∏ _p ∈ increasingPairs n, c * M := by
        gcongr with a _ p _
        · exact hM a
        · exact (hWitness _ _).trans (by gcongr; exact max_le (hM _) (hM _))
    _ = c ^ (increasingPairs n).card * M ^ (n + (increasingPairs n).card) := by
        rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, pow_add]
        ring

private lemma sup_scaled_pow_eq_at_max (v : AbsoluteValue L ℝ) (β : Fin n → L) (Q : L) (E : ℕ) (a₀ : Fin n)
    (h₀ : ∀ a, v (β a) ≤ v (β a₀)) :
    ⨆ a, v ((Q⁻¹ • β ^ E) a) = v (Q⁻¹ * β a₀ ^ E) := by
  have : Nonempty (Fin n) := ⟨a₀⟩
  apply le_antisymm
  · refine ciSup_le fun a => ?_
    simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_pow]
    gcongr
    exact h₀ a
  · exact le_ciSup_of_le (Finite.bddAbove_range _) a₀ (by simp)

end AuxLemmas25

section PrimeUnder

variable {L : Type} [Field L] [NumberField L]

private lemma log_height_eq_sum_places2 {n : ℕ} (y : Fin n → L) (a₀ : Fin n) (hy : ∀ a, y a ≠ 0) :
    logHeight y = ∑ w : InfinitePlace L, (w.mult : ℝ) * log (⨆ a, w (y a)) +
      ∑ᶠ v : FinitePlace L, log (⨆ a, v (y a)) := by
  have hy0 : y ≠ 0 := fun h => hy a₀ (by simp [h])
  have hinf : ∀ w : InfinitePlace L, 0 < ⨆ a, w (y a) := fun w =>
    lt_of_lt_of_le (InfinitePlace.pos_iff.2 (hy a₀))
      (le_ciSup (f := fun a => w (y a)) (Finite.bddAbove_range _) a₀)
  have hfin : ∀ v : FinitePlace L, 0 < ⨆ a, v (y a) := fun v =>
    lt_of_lt_of_le (FinitePlace.pos_iff.2 (hy a₀))
      (le_ciSup (f := fun a => v (y a)) (Finite.bddAbove_range _) a₀)
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
    Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ => (pow_pos (hinf w) _).ne')
      (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) hfin).ne',
    Real.log_prod fun w _ => (pow_pos (hinf w) _).ne', log_finprod hfin]
  simp only [Real.log_pow]

private lemma log_finite_place_eq_neg_order_mul_log_norm3 (v : HeightOneSpectrum (𝓞 L)) {z : L} (hz : z ≠ 0) :
    log (FinitePlace.mk v z) = -(projectiveVanishingOrder v z : ℝ) * logNorm2 v := by
  have hinv : FinitePlace.mk v z⁻¹ = (FinitePlace.mk v z)⁻¹ := by
    rw [FinitePlace.coe_apply, map_inv₀]; rfl
  rw [← Real.posLog_sub_posLog_inv, ← hinv, poslog_eq_pole_order_mul_log_norm L v z hz,
    poslog_eq_pole_order_mul_log_norm L v z⁻¹ (inv_ne_zero hz), projective_vanishing_order_inv L v z]
  push_cast
  rw [neg_neg]
  rcases le_total 0 (projectiveVanishingOrder v z : ℝ) with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

private lemma log_norm_pos (v : HeightOneSpectrum (𝓞 L)) : 0 < logNorm2 v :=
  Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)

private lemma projective_vanishing_order_pow6 (v : HeightOneSpectrum (𝓞 L)) {z : L} (hz : z ≠ 0) (e : ℕ) :
    projectiveVanishingOrder v (z ^ e) = e * projectiveVanishingOrder v z := by
  induction e with
  | zero => simp [projectiveVanishingOrder]
  | succ e ih => rw [pow_succ, projective_vanishing_order_mul L v _ _ (pow_ne_zero _ hz) hz, ih]; push_cast; ring

end PrimeUnder

section Local

variable {L : Type} [Field L] [NumberField L] {n : ℕ}

private lemma finite_place_scaled_log_formula [Nonempty (Fin n)] (β : Fin n → L) (hβ : ∀ a, β a ≠ 0) {Q : L} (hQ : Q ≠ 0)
    (hQEq17 : Q = (∏ a, β a) * ∏ p ∈ increasingPairs n, (β p.1 - β p.2)) {E : ℕ}
    (hE : E = n + (increasingPairs n).card) (v : HeightOneSpectrum (𝓞 L)) :
    ∃ a₀, (∀ a, projectiveVanishingOrder v (β a₀) ≤ projectiveVanishingOrder v (β a)) ∧
      log (⨆ a, FinitePlace.mk v ((Q⁻¹ • β ^ E) a)) =
        ((projectiveVanishingOrder v Q - E * projectiveVanishingOrder v (β a₀) : ℤ) : ℝ) * logNorm2 v ∧
      0 ≤ log (⨆ a, FinitePlace.mk v ((Q⁻¹ • β ^ E) a)) := by
  set V := (FinitePlace.mk v).val
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => V (β a)
  have hsup : ⨆ a, FinitePlace.mk v ((Q⁻¹ • β ^ E) a) = V (Q⁻¹ * β a₀ ^ E) :=
    sup_scaled_pow_eq_at_max V β Q E a₀ ha₀
  have hy : Q⁻¹ * β a₀ ^ E ≠ 0 := mul_ne_zero (inv_ne_zero hQ) (pow_ne_zero _ (hβ a₀))
  refine ⟨a₀, fun a => ?_, ?_, ?_⟩
  · have h := Real.log_le_log (FinitePlace.pos_iff.2 (hβ a)) (ha₀ a)
    change log (FinitePlace.mk v (β a)) ≤ log (FinitePlace.mk v (β a₀)) at h
    rw [log_finite_place_eq_neg_order_mul_log_norm3 v (hβ a), log_finite_place_eq_neg_order_mul_log_norm3 v (hβ a₀)] at h
    have h' : (projectiveVanishingOrder v (β a₀) : ℝ) ≤ projectiveVanishingOrder v (β a) := by nlinarith [log_norm_pos v]
    exact_mod_cast h'
  · rw [hsup]
    change log (FinitePlace.mk v (Q⁻¹ * β a₀ ^ E)) = _
    rw [log_finite_place_eq_neg_order_mul_log_norm3 v hy, projective_vanishing_order_mul L v _ _ (inv_ne_zero hQ) (pow_ne_zero _ (hβ a₀)), projective_vanishing_order_inv L v Q,
      projective_vanishing_order_pow6 v (hβ a₀)]
    push_cast
    ring
  · rw [hsup]
    have hWitness : ∀ s t : L, V (s - t) ≤ 1 * max (V s) (V t) := fun s t => by
      rw [one_mul, sub_eq_add_neg]
      have h := FinitePlace.add_le (FinitePlace.mk v) s (-t)
      simpa only [FinitePlace.coe_apply, map_neg_eq_map] using h
    have hVandermonde := abs_vandermonde_product_le V zero_le_one hWitness β (V.nonneg _) ha₀
    rw [← hQEq17, one_pow, one_mul, ← hE] at hVandermonde
    have hVPos5 : 0 < V Q := V.pos hQ
    apply Real.log_nonneg
    rw [map_mul, map_inv₀, map_pow, inv_mul_eq_div, le_div_iff₀ hVPos5, one_mul]
    exact hVandermonde

omit [NumberField L] in
private lemma infinite_place_scaled_log_lower [Nonempty (Fin n)] (β : Fin n → L) (hβ : ∀ a, β a ≠ 0) {Q : L} (hQ : Q ≠ 0)
    (hQEq17 : Q = (∏ a, β a) * ∏ p ∈ increasingPairs n, (β p.1 - β p.2)) {E : ℕ}
    (hE : E = n + (increasingPairs n).card) (w : InfinitePlace L) :
    -((increasingPairs n).card * log 2) ≤ log (⨆ a, w ((Q⁻¹ • β ^ E) a)) := by
  set V := w.val
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => V (β a)
  have hsup : ⨆ a, w ((Q⁻¹ • β ^ E) a) = V (Q⁻¹ * β a₀ ^ E) := sup_scaled_pow_eq_at_max V β Q E a₀ ha₀
  have hWitness : ∀ s t : L, V (s - t) ≤ 2 * max (V s) (V t) := fun s t => by
    rw [sub_eq_add_neg]
    have h := V.add_le s (-t)
    rw [V.map_neg] at h
    linarith [le_max_left (V s) (V t), le_max_right (V s) (V t)]
  have hVandermonde := abs_vandermonde_product_le V zero_le_two hWitness β (V.nonneg _) ha₀
  rw [← hQEq17, ← hE] at hVandermonde
  have hVPos5 : 0 < V Q := V.pos hQ
  have hM : 0 < V (β a₀) := V.pos (hβ a₀)
  have hLogLe := Real.log_le_log hVPos5 hVandermonde
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hLogLe
  rw [hsup, map_mul, map_inv₀, map_pow, Real.log_mul (by positivity) (by positivity), Real.log_inv,
    Real.log_pow]
  linarith

end Local

private lemma reciprocal_vandermonde_eq_prod {L : Type} [Field L] {k : ℕ} (ρ : Fin (k + 1) → L) (x : L) :
    reciprocalVandermondeProduct ρ x = (∏ a, (x - prependZero ρ a)⁻¹) *
      ∏ p ∈ increasingPairs (k + 2), ((x - prependZero ρ p.1)⁻¹ - (x - prependZero ρ p.2)⁻¹) := rfl

private lemma vandermonde_degree_eq_choose (k : ℕ) : k + 2 + (increasingPairs (k + 2)).card = (k + 3).choose 2 := by
  rw [card_increasing_pairs, Nat.choose_succ_succ (k + 2) 1, Nat.choose_one_right]

theorem weighted_prime_log_sum_le : WeightedPrimeLogBound := by
  intro L _ _ k ρ x T w hρ hx hw
  set β : Fin (k + 2) → L := fun a => (x - prependZero ρ a)⁻¹
  set Q := reciprocalVandermondeProduct ρ x
  set P := (increasingPairs (k + 2)).card with hPDef18
  set E := k + 2 + P
  have hβ : ∀ a, β a ≠ 0 := fun a =>
    inv_ne_zero fun h => hx (Finset.prod_eq_zero (Finset.mem_univ a) h)
  have hQEq17 : Q = (∏ a, β a) * ∏ p ∈ increasingPairs (k + 2), (β p.1 - β p.2) := reciprocal_vandermonde_eq_prod ρ x
  have hQ : Q ≠ 0 := by
    rw [hQEq17]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => hβ a)
      (Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 fun h => ?_)
    exact (Finset.mem_filter.1 hp).2.ne (hρ.2 (sub_right_injective (inv_injective h)))
  set y : Fin (k + 2) → L := Q⁻¹ • β ^ E with hyDef2
  have hy : ∀ a, y a ≠ 0 := fun a => by
    simp only [y, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hQ) (pow_ne_zero _ (hβ a))
  set D : HeightOneSpectrum (𝓞 L) → ℝ := fun v => log (⨆ a, FinitePlace.mk v (y a))
  have hH : logHeight y = E * reciprocalDifferenceHeight ρ x := by
    rw [hyDef2, logHeight_smul_eq_logHeight _ (inv_ne_zero hQ), logHeight_pow]
    rfl
  have hsum : logHeight y = ∑ v : InfinitePlace L, (v.mult : ℝ) * log (⨆ a, v (y a)) + ∑ᶠ v, D v := by
    rw [log_height_eq_sum_places2 y 0 hy]
    congr 1
    exact (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun v : FinitePlace L => log (⨆ a, v (y a)))).symm
  have hInfiniteSumLower : -(P * log 2) * finrank ℚ L ≤
      ∑ v : InfinitePlace L, (v.mult : ℝ) * log (⨆ a, v (y a)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (infinite_place_scaled_log_lower β hβ hQ hQEq17 rfl v) (Nat.cast_nonneg _)
  have hloc := fun v => finite_place_scaled_log_formula β hβ hQ hQEq17 (E := E) rfl v
  have hD0 : ∀ v, 0 ≤ D v := fun v => (hloc v).choose_spec.2.2
  have hWeightedOrderLe : ∀ v ∈ T, (w v : ℝ) * logNorm2 v ≤ D v := by
    intro v hWitness
    obtain ⟨a₀, hOrderCondition, hValNe24, -⟩ := hloc v
    have hwv := hw v hWitness (projectiveVanishingOrder v (β a₀)) hOrderCondition
    rw [← vandermonde_degree_eq_choose k] at hwv
    change log (⨆ a, FinitePlace.mk v (y a)) ≥ _
    rw [hValNe24]
    refine mul_le_mul_of_nonneg_right ?_ (log_norm_pos v).le
    exact_mod_cast hwv
  have hSupportFinite : (Function.support D).Finite := by
    refine ((finite_vanishing_order_support L Q hQ).union
      (Set.finite_iUnion fun a => finite_vanishing_order_support L (β a) (hβ a))).subset fun v hWitness => ?_
    obtain ⟨a₀, -, hValNe24, -⟩ := hloc v
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_not] at hnot
    apply hWitness
    change log (⨆ a, FinitePlace.mk v (y a)) = 0
    rw [hValNe24, hnot.1, hnot.2 a₀]
    simp
  have hT : ∑ᶠ v ∈ T, (w v : ℝ) * logNorm2 v ≤ ∑ᶠ v, D v := by
    rw [finsum_mem_def]
    refine finsum_le_finsum (hSupportFinite.subset fun v hWitness => ?_) hSupportFinite fun v => ?_
    · by_cases hvMem25 : v ∈ T
      · rw [Function.mem_support, Set.indicator_of_mem hvMem25] at hWitness
        have h0 : 0 ≤ (w v : ℝ) * logNorm2 v := mul_nonneg (Nat.cast_nonneg _) (log_norm_pos v).le
        exact ((lt_of_le_of_ne h0 (Ne.symm hWitness)).trans_le (hWeightedOrderLe v hvMem25)).ne'
      · exact absurd (Set.indicator_of_notMem hvMem25 _) hWitness
    · by_cases hvMem25 : v ∈ T
      · rw [Set.indicator_of_mem hvMem25]
        exact hWeightedOrderLe v hvMem25
      · rw [Set.indicator_of_notMem hvMem25]
        exact hD0 v
  have hChooseEqE : ((k + 3).choose 2 : ℝ) = E := by rw [← vandermonde_degree_eq_choose k]
  have hP : ((k + 2).choose 2 : ℝ) = P := by rw [hPDef18, card_increasing_pairs]
  rw [hChooseEqE, hP]
  linarith

end ArithmeticCore.ReciprocalDifferenceHeights
