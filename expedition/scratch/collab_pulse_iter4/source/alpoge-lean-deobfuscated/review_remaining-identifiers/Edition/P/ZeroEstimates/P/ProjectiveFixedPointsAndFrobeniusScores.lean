/- Reading edition
Bounds diagonal pair scores using projective fixed points and factors positive-degree
coprime pairs over prime fields into Frobenius powers of pairs with nonzero Wronskian.
-/

module
public import P.PrimeCoordinates.R.RoundedWeightLimitingDensity
public import P.PrimeCoordinates.F.FrobeniusScaledDiagonalScoreLimits

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ZeroEstimates.WeightSum
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

section Field
variable {k : Type} [Field k]

theorem fixed_of_target_vanishing {f g : k[X]} (h : IsCoprime f g) {v : OnePoint k}
    (hWitness : targetPolynomial v f g = 0 ∨ projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g) ≠ 0) : projectivePairEval f g v = v := by
  induction v using OnePoint.rec with
  | infty =>
    have hf : f.coeff (pairDegree f g) = 0 := by
      rcases hWitness with hWitness | hWitness
      · simp only [Congruence3.targetPolynomial_infty] at hWitness
        simp [hWitness]
      · simp only [Congruence3.targetPolynomial_infty, Congruence3.projectiveVanishingOrder_infty] at hWitness
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    simp [projectivePairEval, projectiveRatio, hf]
  | coe v =>
    have hEvalSubMulEqZero : g.eval v - v * f.eval v = 0 := by
      rcases hWitness with hWitness | hWitness
      · simp only [Congruence3.targetPolynomial_coe] at hWitness
        have := congrArg (Polynomial.eval v) hWitness
        simpa using this
      · simp only [Congruence3.targetPolynomial_coe, Congruence3.projectiveVanishingOrder_coe] at hWitness
        have hr := (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero hWitness)).2
        simpa [IsRoot] using hr
    have hf : f.eval v ≠ 0 := by
      intro hErrorNonneg19
      have hg0 : g.eval v = 0 := by rw [hErrorNonneg19, mul_zero, sub_zero] at hEvalSubMulEqZero; exact hEvalSubMulEqZero
      obtain ⟨u, w, huw⟩ := h
      have := congrArg (Polynomial.eval v) huw
      simp [hErrorNonneg19, hg0] at this
    have hg : g.eval v = v * f.eval v := sub_eq_zero.mp hEvalSubMulEqZero
    have hl : projectivePairEval f g (v : OnePoint k) = projectiveRatio (f.eval v) (g.eval v) := rfl
    rw [hl, projectiveRatio, if_neg hf, hg, mul_div_assoc, div_self hf, mul_one]

theorem local_score_eq_neg_of_not_fixed {f g : k[X]} (h : IsCoprime f g) (a : ℕ) {v : OnePoint k}
    (hWitness : projectivePairEval f g v ≠ v) : localPairScore a v v f g = -(a : ℤ) := by
  have h0 : targetPolynomial v f g ≠ 0 := fun h0 => hWitness (fixed_of_target_vanishing h (Or.inl h0))
  have h1 : projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g) = 0 := by
    by_contra h1
    exact hWitness (fixed_of_target_vanishing h (Or.inr h1))
  rw [Congruence3.localPairScore_of_target_ne_zero a v v h0, h1]
  omega

open Classical in
theorem diagonal_score_le_fixed_weight_diff (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) :
    diagonalPairScore a N f g ≤ ∑ v ∈ N with projectivePairEval f g v = v, (a v : ℤ) - ∑ v ∈ N with projectivePairEval f g v ≠ v, (a v : ℤ) -
      2 * pairDegree f g := by
  unfold diagonalPairScore pairScore
  rw [← Finset.sum_filter_add_sum_filter_not N (fun v => projectivePairEval f g v = v)]
  have h1 : ∑ v ∈ N with projectivePairEval f g v = v, localPairScore (a v) (id v) (id v) f g ≤
      ∑ v ∈ N with projectivePairEval f g v = v, (a v : ℤ) :=
    Finset.sum_le_sum fun v _ => Congruence3.localPairScore_le_weight _ _ _ _ _
  have h2 : ∑ v ∈ N with ¬ projectivePairEval f g v = v, localPairScore (a v) (id v) (id v) f g =
      ∑ v ∈ N with ¬ projectivePairEval f g v = v, -(a v : ℤ) :=
    Finset.sum_congr rfl fun v hWitness => local_score_eq_neg_of_not_fixed h (a v) (Finset.mem_filter.mp hWitness).2
  rw [h2, Finset.sum_neg_distrib]
  linarith

open Classical in
theorem card_fixedPoints_le_pairDegree_succ (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hX : g ≠ f * X) :
    (N.filter fun v => projectivePairEval f g v = v).card ≤ pairDegree f g + 1 := by
  set D := pairDegree f g with hDDef
  set q := g - f * X with hq
  have hQNeZero : q ≠ 0 := sub_ne_zero.mpr hX
  have hNatDegreeFLe := Congruence3.nat_degree_left_le_pair_degree2 f g
  have hNatDegreeGLe := Congruence3.nat_degree_right_le_pair_degree2 f g
  have hcoeff : ∀ M, D ≤ M → q.coeff (M + 1) = - f.coeff M := by
    intro M hM
    rw [hq, coeff_sub, coeff_mul_X, coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < M + 1), zero_sub]
  have hNatDegreeQLe : q.natDegree ≤ D + 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro M hM
    obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [hcoeff M (by omega), coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < M), neg_zero]
  have hFixedPointOrderGeOne : ∀ v ∈ N.filter fun v => projectivePairEval f g v = v, 1 ≤ projectiveVanishingOrder v (D + 1) q := by
    intro v hWitness
    have hfix := (Finset.mem_filter.mp hWitness).2
    induction v using OnePoint.rec with
    | infty =>
      have hf : f.coeff D = 0 := by
        by_contra hf
        have hl : projectivePairEval f g OnePoint.infty = projectiveRatio (f.coeff D) (g.coeff D) := rfl
        rw [hl, projectiveRatio, if_neg hf] at hfix
        exact OnePoint.coe_ne_infty _ hfix
      have hNatDegreeLe : q.natDegree ≤ D := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro M hM
        obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        rcases Nat.eq_or_lt_of_le (by omega : D ≤ M) with hDEqM | hDEqM
        · rw [hcoeff M (by omega), ← hDEqM, hf, neg_zero]
        · rw [hcoeff M (by omega), coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < M), neg_zero]
      rw [Congruence3.projectiveVanishingOrder_infty]
      omega
    | coe v =>
      have hl : projectivePairEval f g (v : OnePoint k) = projectiveRatio (f.eval v) (g.eval v) := rfl
      have hf : f.eval v ≠ 0 := by
        intro hErrorNonneg19
        rw [hl, projectiveRatio, if_pos hErrorNonneg19] at hfix
        exact OnePoint.coe_ne_infty _ hfix.symm
      rw [hl, projectiveRatio, if_neg hf, OnePoint.coe_eq_coe] at hfix
      have hg : g.eval v = v * f.eval v := (div_eq_iff hf).mp hfix
      rw [Congruence3.projectiveVanishingOrder_coe]
      apply Nat.one_le_iff_ne_zero.mpr
      apply Nat.pos_iff_ne_zero.mp
      apply (rootMultiplicity_pos hQNeZero).mpr
      simp [hq, IsRoot, hg, mul_comm]
  calc (N.filter fun v => projectivePairEval f g v = v).card
      = ∑ v ∈ N.filter (fun v => projectivePairEval f g v = v), 1 := by rw [Finset.card_eq_sum_ones]
    _ ≤ ∑ v ∈ N.filter (fun v => projectivePairEval f g v = v), projectiveVanishingOrder v (D + 1) q := Finset.sum_le_sum hFixedPointOrderGeOne
    _ ≤ D + 1 := Congruence3.sum_projectiveVanishingOrder_le hQNeZero hNatDegreeQLe _

theorem ne_mul_X_of_pairDegree_zero {f g : k[X]} (h : IsCoprime f g) (hD : pairDegree f g = 0) : g ≠ f * X := by
  rintro rfl
  have h1 : IsCoprime f (f * X ^ 1) := by rwa [pow_one]
  have := Congruence3.pairDegree_mul_X_pow h1
  rw [pow_one] at this
  omega

end Field

section Frobenius
variable {p : ℕ} [Fact p.Prime]

private theorem pow_prime_pow_eq_expand (f : (ZMod p)[X]) (i : ℕ) : f ^ p ^ i = expand (ZMod p) (p ^ i) f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, ← ZMod.expand_card, ← expand_mul, mul_comm]

private theorem projectivePairEval_prime_pow (f g : (ZMod p)[X]) (i : ℕ) : projectivePairEval (f ^ p ^ i) (g ^ p ^ i) = projectivePairEval f g := by
  rw [pow_prime_pow_eq_expand, pow_prime_pow_eq_expand, FiberCount.projectivePairEval_expand_prime_pow]

private theorem one_le_pairDegree_of_wronskian_ne_zero {f g : (ZMod p)[X]} (hW : wronskian f g ≠ 0) : 1 ≤ pairDegree f g := by
  have := Congruence3.natDegree_wronskian_add_two_le hW
  omega

theorem exists_frobenius_decomposition {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : pairDegree f g ≠ 0) :
    ∃ (r : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ r ∧ g = g₀ ^ p ^ r ∧ IsCoprime f₀ g₀ ∧
      wronskian f₀ g₀ ≠ 0 ∧ 1 ≤ pairDegree f₀ g₀ ∧ pairDegree f g = p ^ r * pairDegree f₀ g₀ ∧ projectivePairEval f g = projectivePairEval f₀ g₀ ∧
      ∀ v, projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g) = p ^ r * projectiveVanishingOrder v (pairDegree f₀ g₀) (targetPolynomial v f₀ g₀) := by
  obtain ⟨r, f₀, g₀, rfl, rfl, h₀, hW⟩ := Congruence3.exists_frobenius_pair_wronskian_ne h hD
  have h1 := one_le_pairDegree_of_wronskian_ne_zero hW
  refine ⟨r, f₀, g₀, rfl, rfl, h₀, hW, h1, Congruence3.pairDegree_pow _ _ _, projectivePairEval_prime_pow _ _ _, ?_⟩
  intro v
  exact Congruence3.target_order_frobenius h₀ (by omega) r v

private theorem targetPolynomial_ne_zero_of_degree_ne {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : pairDegree f g ≠ 0)
    (v : OnePoint (ZMod p)) : targetPolynomial v f g ≠ 0 :=
  fun hl => hD (Congruence3.pairDegree_zero_of_target_zero h hl)

theorem frobenius_score_le_card_sub_two_mul (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) {r : ℕ}
    {f₀ g₀ : (ZMod p)[X]} (h : IsCoprime f₀ g₀) (hW : wronskian f₀ g₀ ≠ 0) :
    diagonalPairScore a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤ ((N.card : ℤ) - 2) * p ^ r := by
  have h1 := one_le_pairDegree_of_wronskian_ne_zero hW
  have hFG : IsCoprime (f₀ ^ p ^ r) (g₀ ^ p ^ r) := h.pow
  have hIndexWeightEq := Congruence3.pairDegree_pow f₀ g₀ (p ^ r)
  have hpr : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hD : pairDegree (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≠ 0 := by
    rw [hIndexWeightEq]; exact (Nat.mul_pos hpr (by omega)).ne'
  have hPairEstimate := Congruence3.sum_target_order_add_two_le hW N
  have hPairScoreLe : ∀ v ∈ N, localPairScore (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      ((p ^ r : ℕ) : ℤ) * (projectiveVanishingOrder v (pairDegree f₀ g₀) (targetPolynomial v f₀ g₀) : ℤ) := by
    intro v _
    simp only [id]
    rw [Congruence3.localPairScore_of_target_ne_zero _ _ _ (targetPolynomial_ne_zero_of_degree_ne hFG hD v),
      Congruence3.target_order_frobenius h (by omega) r v]
    push_cast
    rcases le_total (a v : ℤ) ((p : ℤ) ^ r * (projectiveVanishingOrder v (pairDegree f₀ g₀) (targetPolynomial v f₀ g₀) : ℤ)) with hc | hc
    · exact (min_le_left _ _).trans hc
    · exact (min_le_right _ _).trans (by linarith)
  unfold diagonalPairScore pairScore
  have hsum := Finset.sum_le_sum hPairScoreLe
  rw [← Finset.mul_sum] at hsum
  have hOrderSumBound : (∑ v ∈ N, (projectiveVanishingOrder v (pairDegree f₀ g₀) (targetPolynomial v f₀ g₀) : ℤ)) + 2 ≤ 2 * pairDegree f₀ g₀ + N.card := by
    exact_mod_cast hPairEstimate
  rw [hIndexWeightEq]
  push_cast at hsum ⊢
  have hp0 : (0 : ℤ) ≤ (p : ℤ) ^ r := by positivity
  nlinarith

theorem frobenius_score_le_sum_sub_degree (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (r : ℕ)
    (f₀ g₀ : (ZMod p)[X]) :
    diagonalPairScore a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤ ∑ v ∈ N, (a v : ℤ) - 2 * p ^ r * pairDegree f₀ g₀ := by
  unfold diagonalPairScore pairScore
  rw [Congruence3.pairDegree_pow]
  have := Finset.sum_le_sum fun v (_ : v ∈ N) =>
    Congruence3.localPairScore_le_weight (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r)
  push_cast
  linarith

theorem frobenius_score_le_min_of_degree_one (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (r : ℕ)
    {f₀ g₀ : (ZMod p)[X]} (h : IsCoprime f₀ g₀) (h1 : pairDegree f₀ g₀ = 1) :
    diagonalPairScore a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      ∑ v ∈ N, min (a v : ℤ) (2 * p ^ r - a v) - 2 * p ^ r := by
  have hFG : IsCoprime (f₀ ^ p ^ r) (g₀ ^ p ^ r) := h.pow
  have hIndexWeightEq : pairDegree (f₀ ^ p ^ r) (g₀ ^ p ^ r) = p ^ r := by
    rw [Congruence3.pairDegree_pow, h1, mul_one]
  have hpr : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hD : pairDegree (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≠ 0 := by rw [hIndexWeightEq]; exact hpr.ne'
  unfold diagonalPairScore pairScore
  rw [hIndexWeightEq]
  push_cast
  have hPairScoreLe : ∀ v ∈ N, localPairScore (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      min (a v : ℤ) (2 * (p : ℤ) ^ r - a v) := by
    intro v _
    simp only [id]
    rw [Congruence3.localPairScore_of_target_ne_zero _ _ _ (targetPolynomial_ne_zero_of_degree_ne hFG hD v)]
    have ho := Congruence3.target_order_le_pairDegree hFG hD v
    rw [hIndexWeightEq] at ho
    have ho' : (projectiveVanishingOrder v (p ^ r) (targetPolynomial v (f₀ ^ p ^ r) (g₀ ^ p ^ r)) : ℤ) ≤ (p : ℤ) ^ r := by exact_mod_cast ho
    rw [hIndexWeightEq]
    exact min_le_min le_rfl (by linarith)
  linarith [Finset.sum_le_sum hPairScoreLe]

end Frobenius

end ZeroEstimates.WeightSum
