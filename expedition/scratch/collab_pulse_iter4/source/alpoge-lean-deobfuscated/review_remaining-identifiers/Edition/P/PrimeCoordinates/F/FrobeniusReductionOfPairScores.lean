/- Reading edition
Over ZMod p, strips p-th powers from a coprime pair until its Wronskian is nonzero and
tracks how vanishing orders scale by pⁱ. Deduces that either 5·score ≤ 3a or g equals
f·X^{pᵉ} within a narrow range.
-/

module
public import P.PrimeCoordinates.W.WronskianVanishingBounds

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Congruence3

variable {p : ℕ} [Fact p.Prime]

theorem constant_pow_prime_pow (v : ZMod p) (i : ℕ) : (C v : (ZMod p)[X]) ^ p ^ i = C v := by
  rw [← C_pow, ZMod.pow_card_pow]

theorem targetPolynomial_frobenius (v : OnePoint (ZMod p)) (f g : (ZMod p)[X]) (i : ℕ) :
    targetPolynomial v (f ^ p ^ i) (g ^ p ^ i) = targetPolynomial v f g ^ p ^ i := by
  induction v using OnePoint.rec with
  | infty => simp
  | coe v => simp [sub_pow_char_pow, mul_pow, constant_pow_prime_pow]

theorem exists_prime_pow_of_derivative_zero {f : (ZMod p)[X]} (hf : derivative f = 0) : ∃ f₀, f = f₀ ^ p :=
  ⟨contract p f, by rw [← ZMod.expand_card, expand_contract p hf (Fact.out : p.Prime).ne_zero]⟩

theorem exists_frobenius_pair_wronskian_ne {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : pairDegree f g ≠ 0) :
    ∃ (i : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ i ∧ g = g₀ ^ p ^ i ∧ IsCoprime f₀ g₀ ∧ wronskian f₀ g₀ ≠ 0 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨n, hn⟩ : ∃ n, pairDegree f g = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
  by_cases hW : wronskian f g = 0
  · obtain ⟨hf, hg⟩ := h.wronskian_eq_zero_iff.1 hW
    obtain ⟨f₁, rfl⟩ := exists_prime_pow_of_derivative_zero hf
    obtain ⟨g₁, rfl⟩ := exists_prime_pow_of_derivative_zero hg
    rw [pairDegree_pow] at hD hn
    have hRightNe := right_ne_zero_of_mul hD
    have hlt : pairDegree f₁ g₁ < n := by
      have := hp.two_le
      have := Nat.pos_of_ne_zero hRightNe
      rw [← hn]
      nlinarith
    obtain ⟨i, f₀, g₀, rfl, rfl, h₀, hMonic10⟩ :=
      ih _ hlt ((IsCoprime.pow_iff hp.pos hp.pos).1 h) hRightNe rfl
    exact ⟨i + 1, f₀, g₀, by rw [← pow_mul, pow_succ], by rw [← pow_mul, pow_succ], h₀, hMonic10⟩
  · exact ⟨0, f, g, by simp, by simp, h, hW⟩

theorem target_order_frobenius {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : pairDegree f g ≠ 0) (i : ℕ)
    (v : OnePoint (ZMod p)) : projectiveVanishingOrder v (pairDegree (f ^ p ^ i) (g ^ p ^ i)) (targetPolynomial v (f ^ p ^ i) (g ^ p ^ i)) =
      p ^ i * projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g) := by
  rw [pairDegree_pow, targetPolynomial_frobenius, projectiveVanishingOrder_pow fun h0 => hD (pairDegree_zero_of_target_zero h h0)]

theorem three_point_frobenius_score_bound (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) (hW : wronskian f g ≠ 0) (i : ℕ) :
    (2 * pairDegree f g + 1) * diagonalPairScore (fun _ => a) N (f ^ p ^ i) (g ^ p ^ i) ≤ 3 * a := by
  have hp := (Fact.out : p.Prime)
  have hD : pairDegree f g ≠ 0 := by
    intro h0
    apply hW
    have hf := nat_degree_left_le_pair_degree2 f g
    have hg := nat_degree_right_le_pair_degree2 f g
    rw [h0, Nat.le_zero] at hf hg
    simp [wronskian, derivative_of_natDegree_zero hf, derivative_of_natDegree_zero hg]
  have hW2 := sum_target_order_add_two_le hW N
  rw [diagonalScore_eq_of_degree_ne_zero a N h.pow (by rw [pairDegree_pow]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hD)]
  simp_rw [target_order_frobenius h hD i, pairDegree_pow]
  rw [h3] at hW2
  set D := pairDegree f g
  have key : ∀ x ∈ N, (2 * (D : ℤ) + 1) * min (a : ℤ) (2 * ↑(p ^ i * projectiveVanishingOrder x D (targetPolynomial x f g)) - a)
      ≤ a + 2 * D * ↑(p ^ i * projectiveVanishingOrder x D (targetPolynomial x f g)) := by
    intro x _
    generalize ((p ^ i * projectiveVanishingOrder x D (targetPolynomial x f g) : ℕ) : ℤ) = y
    have : (0 : ℤ) ≤ D := Nat.cast_nonneg _
    rcases min_cases (a : ℤ) (2 * y - a) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> nlinarith
  have hsum := Finset.sum_le_sum key
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, h3, ← Finset.mul_sum] at hsum
  have hS : (∑ x ∈ N, ((p ^ i * projectiveVanishingOrder x D (targetPolynomial x f g) : ℕ) : ℤ)) ≤ p ^ i * (2 * D + 1) := by
    have : ∑ x ∈ N, p ^ i * projectiveVanishingOrder x D (targetPolynomial x f g) ≤ p ^ i * (2 * D + 1) := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast this
  have hMulLe := mul_le_mul_of_nonneg_left hS (show (0 : ℤ) ≤ 2 * D by positivity)
  simp only [nsmul_eq_mul] at hsum
  push_cast at hsum hMulLe ⊢
  linarith

theorem three_point_score_nonpos_of_order_zero {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    {f g : k[X]} (h : IsCoprime f g) (hD : pairDegree f g ≠ 0) {v : OnePoint k} (hWitness : v ∈ N)
    (ho : projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g) = 0) : diagonalPairScore (fun _ => a) N f g ≤ 0 := by
  classical
  rw [diagonalScore_eq_of_degree_ne_zero a N h hD, ← Finset.add_sum_erase N _ hWitness, ho]
  have hle : ∀ w ∈ N.erase v, min (a : ℤ) (2 * projectiveVanishingOrder w (pairDegree f g) (targetPolynomial w f g) - a) ≤ pairDegree f g := by
    intro w _
    have := target_order_le_pairDegree h hD w
    omega
  have := Finset.sum_le_card_nsmul _ _ _ hle
  rw [Finset.card_erase_of_mem hWitness, h3] at this
  simp at this
  omega

theorem pairDegree_mul_X_pow {k : Type} [Field k] {f : k[X]} {n : ℕ} (h : IsCoprime f (f * X ^ n)) :
    pairDegree f (f * X ^ n) = n := by
  have hu : IsUnit f := h.isUnit_of_dvd' dvd_rfl (dvd_mul_right f _)
  rw [pairDegree, natDegree_mul hu.ne_zero (pow_ne_zero _ X_ne_zero), natDegree_eq_zero_of_isUnit hu,
    natDegree_X_pow]
  simp

theorem three_point_score_mul_X_pow_le {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3) {f : k[X]}
    {n : ℕ} (hn : n ≠ 0) (h : IsCoprime f (f * X ^ n)) :
    diagonalPairScore (fun _ => a) N f (f * X ^ n) ≤ min (3 * a - 2 * n : ℤ) (4 * n - 3 * a) := by
  have hD := pairDegree_mul_X_pow h
  have := diagonalScore_le_degree_bound a N h (by rw [hD]; exact hn)
  rw [hD, h3] at this
  push_cast at this
  omega

theorem three_point_score_le_or_frobenius (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) :
    5 * diagonalPairScore (fun _ => a) N f g ≤ 3 * a ∨ ∃ e, g = f * X ^ p ^ e ∧ 2 * p ^ e < 3 * a ∧ 3 * a < 4 * p ^ e := by
  have hp := (Fact.out : p.Prime)
  by_cases hD : pairDegree f g = 0
  · have := diagonalScore_le_of_degree_zero a N h hD
    rw [h3] at this
    left
    push_cast at this
    omega
  obtain ⟨i, f₀, g₀, rfl, rfl, h₀, hMonic10⟩ := exists_frobenius_pair_wronskian_ne h hD
  have hDegNe : pairDegree f₀ g₀ ≠ 0 := by
    rw [pairDegree_pow] at hD
    exact right_ne_zero_of_mul hD
  have hb := three_point_frobenius_score_bound a h3 h₀ hMonic10 i
  by_cases h1 : pairDegree f₀ g₀ = 1
  · by_cases hz : ∃ v ∈ N, projectiveVanishingOrder v (pairDegree f₀ g₀) (targetPolynomial v f₀ g₀) = 0
    · obtain ⟨v, hWitness, ho⟩ := hz
      have := three_point_score_nonpos_of_order_zero a h3 h hD hWitness (by rw [target_order_frobenius h₀ hDegNe, ho, mul_zero])
      left
      omega
    · push Not at hz
      obtain rfl := eq_mul_X_of_three_fixed_targets h1 h3 fun v hWitness => h1 ▸ hz v hWitness
      rw [mul_pow] at h ⊢
      have := three_point_score_mul_X_pow_le a h3 (pow_ne_zero i hp.ne_zero) h
      by_cases hw : 2 * p ^ i < 3 * a ∧ 3 * a < 4 * p ^ i
      · exact Or.inr ⟨i, rfl, hw⟩
      · left
        generalize p ^ i = q at *
        omega
  · left
    have h2 : (2 : ℤ) ≤ pairDegree f₀ g₀ := by omega
    rcases le_or_gt 0 (diagonalPairScore (fun _ => a) N (f₀ ^ p ^ i) (g₀ ^ p ^ i)) with hg | hg <;> nlinarith

theorem diagonalScore_one_X_prime_pow (a e : ℕ) (N : Finset (OnePoint (ZMod p))) :
    diagonalPairScore (fun _ => a) N 1 (X ^ p ^ e) = N.card * min (a : ℤ) (2 * p ^ e - a) - 2 * p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hD : pairDegree (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [pairDegree]
  have ho : ∀ v : OnePoint (ZMod p), projectiveVanishingOrder v (p ^ e) (targetPolynomial v 1 (X ^ p ^ e)) = p ^ e := by
    intro v
    induction v using OnePoint.rec with
    | infty => simp
    | coe v =>
      rw [targetPolynomial_coe, projectiveVanishingOrder_coe, mul_one, ← constant_pow_prime_pow v e, ← sub_pow_char_pow,
        rootMultiplicity_X_sub_C_pow]
  rw [diagonalScore_eq_of_degree_ne_zero a N isCoprime_one_left (by rw [hD]; exact hq), hD]
  simp [ho]

theorem projectivePairEval_one_X_prime_pow (e : ℕ) : projectivePairEval (1 : (ZMod p)[X]) (X ^ p ^ e) = id := by
  funext s
  induction s using OnePoint.rec with
  | infty => simp [projectivePairEval, pairDegree, projectiveRatio, coeff_one, (Fact.out : p.Prime).ne_zero]
  | coe v => simp [projectivePairEval, projectiveRatio, ZMod.pow_card_pow]

end AuxiliaryTheory.PrimeCoordinates.Congruence3
