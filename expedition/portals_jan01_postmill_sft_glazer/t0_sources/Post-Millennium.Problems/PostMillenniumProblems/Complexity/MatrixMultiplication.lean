/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Matrix Multiplication Exponent `ω = 2` (Problem 15)

Formalizes Strassen's 1969 rank-7 decomposition of $2 \times 2$ matrix multiplication
over any commutative ring `R`, proving `strassenMul_eq_mul : strassenMul A B = A * B`.
-/

namespace PostMillenniumProblems.Complexity

/-- Strassen's 7-product algorithm for $2 \times 2$ matrix multiplication over a ring `R`. -/
def strassenMul {R : Type*} [Ring R] (A B : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  let m1 := (A 0 0 + A 1 1) * (B 0 0 + B 1 1)
  let m2 := (A 1 0 + A 1 1) * B 0 0
  let m3 := A 0 0 * (B 0 1 - B 1 1)
  let m4 := A 1 1 * (B 1 0 - B 0 0)
  let m5 := (A 0 0 + A 0 1) * B 1 1
  let m6 := (A 1 0 - A 0 0) * (B 0 0 + B 0 1)
  let m7 := (A 0 1 - A 1 1) * (B 1 0 + B 1 1)
  Matrix.of fun i j => match i, j with
  | 0, 0 => m1 + m4 - m5 + m7
  | 0, 1 => m3 + m5
  | 1, 0 => m2 + m4
  | 1, 1 => m1 - m2 + m3 + m6

/-- **Strassen's 7-product identity:** `strassenMul A B = A * B` for all $2 \times 2$ matrices
over any ring `R` (showing 7 bilinear products suffice; Winograd's lower bound that 6 do not
is not shown here). -/
theorem strassenMul_eq_mul {R : Type*} [Ring R] (A B : Matrix (Fin 2) (Fin 2) R) :
    strassenMul A B = A * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [strassenMul, Matrix.mul_apply, Fin.sum_univ_two] <;> noncomm_ring

/-- `MatMulRank R n r` holds if `n × n` matrix multiplication over `R` can be computed
with `r` bilinear multiplications. -/
def MatMulRank (R : Type*) [CommRing R] (n r : ℕ) : Prop :=
  ∃ (a b c : Fin r → Fin n → Fin n → R),
    ∀ (A B : Matrix (Fin n) (Fin n) R) (i j : Fin n),
      (A * B) i j =
        ∑ t : Fin r,
          (∑ p : Fin n, ∑ q : Fin n, a t p q * A p q) *
          (∑ p : Fin n, ∑ q : Fin n, b t p q * B p q) *
          c t i j

/-- Strassen's 7-product decomposition witnesses `MatMulRank R 2 7` over any `CommRing R`. -/
theorem matMulRank_two_seven (R : Type*) [CommRing R] : MatMulRank R 2 7 := by
  let a : Fin 7 → Fin 2 → Fin 2 → R := fun t p q =>
    match t.1, p.1, q.1 with
    | 0, 0, 0 => 1 | 0, 1, 1 => 1
    | 1, 1, 0 => 1 | 1, 1, 1 => 1
    | 2, 0, 0 => 1
    | 3, 1, 1 => 1
    | 4, 0, 0 => 1 | 4, 0, 1 => 1
    | 5, 1, 0 => 1 | 5, 0, 0 => -1
    | 6, 0, 1 => 1 | 6, 1, 1 => -1
    | _, _, _ => 0
  let b : Fin 7 → Fin 2 → Fin 2 → R := fun t p q =>
    match t.1, p.1, q.1 with
    | 0, 0, 0 => 1 | 0, 1, 1 => 1
    | 1, 0, 0 => 1
    | 2, 0, 1 => 1 | 2, 1, 1 => -1
    | 3, 1, 0 => 1 | 3, 0, 0 => -1
    | 4, 1, 1 => 1
    | 5, 0, 0 => 1 | 5, 0, 1 => 1
    | 6, 1, 0 => 1 | 6, 1, 1 => 1
    | _, _, _ => 0
  let c : Fin 7 → Fin 2 → Fin 2 → R := fun t i j =>
    match t.1, i.1, j.1 with
    | 0, 0, 0 => 1 | 0, 1, 1 => 1
    | 1, 1, 0 => 1 | 1, 1, 1 => -1
    | 2, 0, 1 => 1 | 2, 1, 1 => 1
    | 3, 0, 0 => 1 | 3, 1, 0 => 1
    | 4, 0, 0 => -1 | 4, 0, 1 => 1
    | 5, 1, 1 => 1
    | 6, 0, 0 => 1
    | _, _, _ => 0
  refine ⟨a, b, c, fun A B i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_seven, a, b, c] <;> ring

private lemma sum_fin_dite_lt {R : Type*} [AddCommMonoid R] {n m : ℕ} (hnm : n ≤ m)
    (f : Fin n → R) :
    (∑ p : Fin m, if hp : p.1 < n then f ⟨p.1, hp⟩ else 0) = ∑ p : Fin n, f p := by
  have hfilt : (∑ p : Fin m, if hp : p.1 < n then f ⟨p.1, hp⟩ else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin m => p.1 < n),
        if hp : p.1 < n then f ⟨p.1, hp⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => by by_cases hp : p.1 < n <;> simp [hp]
  rw [hfilt]
  symm
  refine Finset.sum_nbij (fun p : Fin n => (⟨p.1, lt_of_lt_of_le p.2 hnm⟩ : Fin m))
    (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
    (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
    (fun p hp => by
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      exact ⟨⟨p.1, hp.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun p _ => by simp [p.2])

/-- Padding with zeros: if `n ≤ m`, then `MatMulRank R m r → MatMulRank R n r`. -/
theorem matMulRank_mono {R : Type*} [CommRing R] {n m r : ℕ} (hnm : n ≤ m)
    (h : MatMulRank R m r) : MatMulRank R n r := by
  rcases h with ⟨a, b, c, habc⟩
  refine ⟨fun t p q => a t ⟨p.1, lt_of_lt_of_le p.2 hnm⟩ ⟨q.1, lt_of_lt_of_le q.2 hnm⟩,
    fun t p q => b t ⟨p.1, lt_of_lt_of_le p.2 hnm⟩ ⟨q.1, lt_of_lt_of_le q.2 hnm⟩,
    fun t i j => c t ⟨i.1, lt_of_lt_of_le i.2 hnm⟩ ⟨j.1, lt_of_lt_of_le j.2 hnm⟩,
    fun A B i j => ?_⟩
  let A' : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun p q => if hp : p.1 < n then if hq : q.1 < n then A ⟨p.1, hp⟩ ⟨q.1, hq⟩ else 0 else 0
  let B' : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun p q => if hp : p.1 < n then if hq : q.1 < n then B ⟨p.1, hp⟩ ⟨q.1, hq⟩ else 0 else 0
  have hmul : (A * B) i j = (A' * B') ⟨i.1, lt_of_lt_of_le i.2 hnm⟩ ⟨j.1, lt_of_lt_of_le j.2 hnm⟩ := by
    simp only [Matrix.mul_apply, A', B', Matrix.of_apply, i.2, j.2, ↓reduceDIte]
    rw [← sum_fin_dite_lt hnm (fun k => A i k * B k j)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.1 < n <;> simp [hk]
  rw [hmul, habc A' B' ⟨i.1, lt_of_lt_of_le i.2 hnm⟩ ⟨j.1, lt_of_lt_of_le j.2 hnm⟩]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 2
  · rw [← sum_fin_dite_lt hnm]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 < n
    · simp only [hp, ↓reduceDIte, A', Matrix.of_apply]
      rw [← sum_fin_dite_lt hnm]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : q.1 < n <;> simp [hq]
    · simp [hp, A']
  · rw [← sum_fin_dite_lt hnm]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 < n
    · simp only [hp, ↓reduceDIte, B', Matrix.of_apply]
      rw [← sum_fin_dite_lt hnm]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : q.1 < n <;> simp [hq]
    · simp [hp, B']

/-- Tensor product of bilinear matrix multiplication algorithms:
`MatMulRank R m r₁ → MatMulRank R n r₂ → MatMulRank R (m * n) (r₁ * r₂)`. -/
theorem matMulRank_mul {R : Type*} [CommRing R] {m n r₁ r₂ : ℕ}
    (h₁ : MatMulRank R m r₁) (h₂ : MatMulRank R n r₂) :
    MatMulRank R (m * n) (r₁ * r₂) := by
  rcases h₁ with ⟨a₁, b₁, c₁, habc₁⟩
  rcases h₂ with ⟨a₂, b₂, c₂, habc₂⟩
  let eR : Fin (r₁ * r₂) ≃ Fin r₁ × Fin r₂ := finProdFinEquiv.symm
  let eMN : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  refine ⟨fun t p q => a₁ (eR t).1 (eMN p).1 (eMN q).1 * a₂ (eR t).2 (eMN p).2 (eMN q).2,
    fun t p q => b₁ (eR t).1 (eMN p).1 (eMN q).1 * b₂ (eR t).2 (eMN p).2 (eMN q).2,
    fun t i j => c₁ (eR t).1 (eMN i).1 (eMN j).1 * c₂ (eR t).2 (eMN i).2 (eMN j).2,
    fun A B i j => ?_⟩
  let A_blk : Fin m → Fin m → Matrix (Fin n) (Fin n) R :=
    fun p₁ q₁ => Matrix.of fun p₂ q₂ => A (eMN.symm (p₁, p₂)) (eMN.symm (q₁, q₂))
  let B_blk : Fin m → Fin m → Matrix (Fin n) (Fin n) R :=
    fun p₁ q₁ => Matrix.of fun p₂ q₂ => B (eMN.symm (p₁, p₂)) (eMN.symm (q₁, q₂))
  have hmul : (A * B) i j =
      ∑ k₁ : Fin m, (A_blk (eMN i).1 k₁ * B_blk k₁ (eMN j).1) (eMN i).2 (eMN j).2 := by
    simp only [Matrix.mul_apply, A_blk, B_blk, Matrix.of_apply]
    rw [← Equiv.sum_comp eMN.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
    simp
  rw [hmul]
  have h2 : ∀ k₁ : Fin m,
      (A_blk (eMN i).1 k₁ * B_blk k₁ (eMN j).1) (eMN i).2 (eMN j).2 =
        ∑ t₂ : Fin r₂,
          (∑ p₂ : Fin n, ∑ q₂ : Fin n, a₂ t₂ p₂ q₂ * A_blk (eMN i).1 k₁ p₂ q₂) *
          (∑ p₂ : Fin n, ∑ q₂ : Fin n, b₂ t₂ p₂ q₂ * B_blk k₁ (eMN j).1 p₂ q₂) *
          c₂ t₂ (eMN i).2 (eMN j).2 :=
    fun k₁ => habc₂ (A_blk (eMN i).1 k₁) (B_blk k₁ (eMN j).1) (eMN i).2 (eMN j).2
  simp_rw [h2]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  rw [← Equiv.sum_comp eR.symm, Fintype.sum_prod_type]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r₁)))]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  let A_t2 : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun p₁ q₁ => ∑ p₂ : Fin n, ∑ q₂ : Fin n, a₂ t₂ p₂ q₂ * A_blk p₁ q₁ p₂ q₂
  let B_t2 : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun p₁ q₁ => ∑ p₂ : Fin n, ∑ q₂ : Fin n, b₂ t₂ p₂ q₂ * B_blk p₁ q₁ p₂ q₂
  have h1 := habc₁ A_t2 B_t2 (eMN i).1 (eMN j).1
  simp only [Matrix.mul_apply, A_t2, B_t2, Matrix.of_apply] at h1
  rw [← Finset.sum_mul, h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  have hA : (∑ p₁ : Fin m, ∑ q₁ : Fin m,
      a₁ t₁ p₁ q₁ * ∑ p₂ : Fin n, ∑ q₂ : Fin n, a₂ t₂ p₂ q₂ * A_blk p₁ q₁ p₂ q₂) =
      ∑ p : Fin (m * n), ∑ q : Fin (m * n),
        a₁ t₁ (eMN p).1 (eMN q).1 * a₂ t₂ (eMN p).2 (eMN q).2 * A p q := by
    rw [← Equiv.sum_comp eMN.symm]
    simp_rw [← Equiv.sum_comp eMN.symm, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply, A_blk, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₁ _ =>
      Finset.sum_congr rfl fun q₂ _ => by ring
  have hB : (∑ p₁ : Fin m, ∑ q₁ : Fin m,
      b₁ t₁ p₁ q₁ * ∑ p₂ : Fin n, ∑ q₂ : Fin n, b₂ t₂ p₂ q₂ * B_blk p₁ q₁ p₂ q₂) =
      ∑ p : Fin (m * n), ∑ q : Fin (m * n),
        b₁ t₁ (eMN p).1 (eMN q).1 * b₂ t₂ (eMN p).2 (eMN q).2 * B p q := by
    rw [← Equiv.sum_comp eMN.symm]
    simp_rw [← Equiv.sum_comp eMN.symm, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply, B_blk, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₁ _ =>
      Finset.sum_congr rfl fun q₂ _ => by ring
  rw [hA, hB]
  simp only [Equiv.apply_symm_apply]
  ring

/-- Recursive Strassen bound: `2^k × 2^k` matrix multiplication has bilinear rank at most `7^k`. -/
theorem matMulRank_pow_two (R : Type*) [CommRing R] (k : ℕ) :
    MatMulRank R (2 ^ k) (7 ^ k) := by
  induction k with
  | zero =>
    refine ⟨fun _ _ _ => 1, fun _ _ _ => 1, fun _ _ _ => 1, fun A B i j => ?_⟩
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact matMulRank_mul ih (matMulRank_two_seven R)

/-- The matrix multiplication exponent `ω` over `R`: the infimum of `ω : ℝ` such that
`n × n` matrix multiplication has bilinear rank `O(n^ω)`. -/
noncomputable def matrixMulExponent (R : Type*) [CommRing R] : ℝ :=
  sInf { ω : ℝ | ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ r : ℕ, MatMulRank R n r ∧ (r : ℝ) ≤ C * (n : ℝ) ^ ω }

/-- **Matrix Multiplication Exponent Conjecture:** `ω = 2` over a commutative ring `R`. -/
def MatrixMultiplicationConjecture (R : Type*) [CommRing R] : Prop :=
  matrixMulExponent R = 2

/-- **Strassen's upper bound:** `ω ≤ log 7 / log 2` over any nontrivial commutative ring `R`. -/
theorem matrixMulExponent_le_log2_7 (R : Type*) [CommRing R] [Nontrivial R] :
    matrixMulExponent R ≤ Real.log 7 / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2pow : (2 : ℝ) ^ (Real.log 7 / Real.log 2) = 7 := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog2_pos.ne', Real.exp_log (by norm_num)]
  apply csInf_le
  · refine ⟨0, fun ω hω => ?_⟩
    rcases hω with ⟨C, hC, h⟩
    by_contra hω_neg
    push Not at hω_neg
    obtain ⟨N, hN⟩ := exists_nat_gt (C ^ (1 / (-ω)))
    have hN1 : 1 ≤ N := by
      have : 0 < C ^ (1 / (-ω)) := Real.rpow_pos_of_pos hC _
      exact_mod_cast (by linarith : (0 : ℝ) < N)
    obtain ⟨r, hr_rank, hr_le⟩ := h N hN1
    have hr_pos : 1 ≤ r := by
      by_contra hr0
      have hr_eq0 : r = 0 := by omega
      subst hr_eq0
      rcases hr_rank with ⟨a, b, c, habc⟩
      have h1 := habc 1 1 ⟨0, hN1⟩ ⟨0, hN1⟩
      simp at h1
    have h1_le : (1 : ℝ) ≤ C * (N : ℝ) ^ ω := le_trans (by exact_mod_cast hr_pos) hr_le
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hlt : C * (N : ℝ) ^ ω < 1 := by
      rw [show ω = -(-ω) by ring, Real.rpow_neg hN_pos.le,
        mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hN_pos _), one_mul]
      have hpow : (C ^ (1 / (-ω))) ^ (-ω) < (N : ℝ) ^ (-ω) :=
        Real.rpow_lt_rpow (Real.rpow_pos_of_pos hC _).le hN (by linarith)
      rw [← Real.rpow_mul hC.le, one_div_mul_cancel (by linarith : -ω ≠ 0), Real.rpow_one] at hpow
      exact hpow
    linarith
  · refine ⟨7, by norm_num, fun n hn => ?_⟩
    let k := Nat.clog 2 n
    have hk_le : n ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) n
    refine ⟨7 ^ k, matMulRank_mono hk_le (matMulRank_pow_two R k), ?_⟩
    have h2k_lt : (2 ^ k : ℝ) ≤ 2 * (n : ℝ) := by
      cases hk0 : k with
      | zero =>
        simp only [pow_zero]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      | succ k' =>
        have hlt : 2 ^ k' < n := by
          by_contra hle
          push Not at hle
          have := Nat.clog_le_of_le_pow (b := 2) hle
          omega
        have hltR : (2 ^ k' : ℝ) < (n : ℝ) := by exact_mod_cast hlt
        rw [pow_succ']
        linarith
    have h7k_eq : ((7 ^ k : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) ^ (Real.log 7 / Real.log 2) := by
      push_cast
      rw [← Real.rpow_natCast 7 k, ← Real.rpow_natCast 2 k, ← Real.rpow_mul (by norm_num),
        mul_comm (k : ℝ), Real.rpow_mul (by norm_num), h2pow]
    rw [h7k_eq]
    push_cast at h2k_lt ⊢
    have hpow_le : ((2 : ℝ) ^ k) ^ (Real.log 7 / Real.log 2) ≤
        (2 * (n : ℝ)) ^ (Real.log 7 / Real.log 2) := by
      apply Real.rpow_le_rpow (by positivity) h2k_lt
      exact div_nonneg (Real.log_nonneg (by norm_num)) hlog2_pos.le
    have hmul_pow : (2 * (n : ℝ)) ^ (Real.log 7 / Real.log 2) =
        (2 : ℝ) ^ (Real.log 7 / Real.log 2) * (n : ℝ) ^ (Real.log 7 / Real.log 2) :=
      Real.mul_rpow (by norm_num) (by positivity)
    rw [← Real.rpow_natCast 2 k]
    rw [← Real.rpow_natCast 2 k] at hpow_le
    rw [hmul_pow, h2pow] at hpow_le
    exact hpow_le

/-- **Strassen's theorem:** `ω < 3` over any nontrivial commutative ring `R`. -/
theorem matrixMulExponent_lt_three (R : Type*) [CommRing R] [Nontrivial R] :
    matrixMulExponent R < 3 := by
  refine lt_of_le_of_lt (matrixMulExponent_le_log2_7 R) ?_
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlog2_pos]
  have h78 : Real.log 7 < Real.log (2 ^ 3) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h78
  norm_num at h78
  linarith

/-- **Dimension lower bound:** any bilinear algorithm for `n × n` matrix multiplication
over a field `R` requires at least `n ^ 2` multiplications. -/
theorem matMulRank_ge_sq {R : Type*} [Field R] {n r : ℕ} (h : MatMulRank R n r) :
    n ^ 2 ≤ r := by
  rcases h with ⟨a, b, c, habc⟩
  let β : Fin r → R := fun t => ∑ p : Fin n, ∑ q : Fin n, b t p q * (1 : Matrix (Fin n) (Fin n) R) p q
  let M : Fin r → Matrix (Fin n) (Fin n) R := fun t => Matrix.of fun i j => β t * c t i j
  have hspan : Submodule.span R (Set.range M) = ⊤ := by
    rw [eq_top_iff]
    intro A _
    have hA : A = ∑ t : Fin r, (∑ p : Fin n, ∑ q : Fin n, a t p q * A p q) • M t := by
      ext i j
      have h1 := habc A 1 i j
      rw [mul_one] at h1
      rw [h1]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, M, Matrix.of_apply, β]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hA]
    exact Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have hrank : Module.finrank R (Matrix (Fin n) (Fin n) R) ≤ r := by
    classical
    have hrange : Set.range M = ↑(Finset.univ.image M) := by ext x; simp
    calc Module.finrank R (Matrix (Fin n) (Fin n) R)
        = Module.finrank R (⊤ : Submodule R (Matrix (Fin n) (Fin n) R)) :=
          (finrank_top R _).symm
      _ = Module.finrank R (Submodule.span R (Set.range M)) := by rw [hspan]
      _ = Module.finrank R (Submodule.span R (Finset.univ.image M : Set (Matrix (Fin n) (Fin n) R))) := by
          rw [hrange]
      _ ≤ (Finset.univ.image M).card := finrank_span_finset_le_card _
      _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := Finset.card_fin r
  have hdim : Module.finrank R (Matrix (Fin n) (Fin n) R) = n ^ 2 := by
    change Module.finrank R (Fin n → Fin n → R) = n ^ 2
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, sq]
    simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Module.finrank_self, mul_one]
  omega

/-- **Lower bound on `ω`:** `2 ≤ matrixMulExponent R` over any field `R`. -/
theorem two_le_matrixMulExponent (R : Type*) [Field R] :
    2 ≤ matrixMulExponent R := by
  apply le_csInf
  · refine ⟨Real.log 7 / Real.log 2, ?_⟩
    -- Already proved in `matrixMulExponent_le_log2_7`
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2pow : (2 : ℝ) ^ (Real.log 7 / Real.log 2) = 7 := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog2_pos.ne', Real.exp_log (by norm_num)]
    refine ⟨7, by norm_num, fun n hn => ?_⟩
    let k := Nat.clog 2 n
    have hk_le : n ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) n
    refine ⟨7 ^ k, matMulRank_mono hk_le (matMulRank_pow_two R k), ?_⟩
    have h2k_lt : (2 ^ k : ℝ) ≤ 2 * (n : ℝ) := by
      cases hk0 : k with
      | zero =>
        simp only [pow_zero]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      | succ k' =>
        have hlt : 2 ^ k' < n := by
          by_contra hle
          push Not at hle
          have := Nat.clog_le_of_le_pow (b := 2) hle
          omega
        have hltR : (2 ^ k' : ℝ) < (n : ℝ) := by exact_mod_cast hlt
        rw [pow_succ']
        linarith
    have h7k_eq : ((7 ^ k : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) ^ (Real.log 7 / Real.log 2) := by
      push_cast
      rw [← Real.rpow_natCast 7 k, ← Real.rpow_natCast 2 k, ← Real.rpow_mul (by norm_num),
        mul_comm (k : ℝ), Real.rpow_mul (by norm_num), h2pow]
    rw [h7k_eq]
    push_cast at h2k_lt ⊢
    have hpow_le : ((2 : ℝ) ^ k) ^ (Real.log 7 / Real.log 2) ≤
        (2 * (n : ℝ)) ^ (Real.log 7 / Real.log 2) := by
      apply Real.rpow_le_rpow (by positivity) h2k_lt
      exact div_nonneg (Real.log_nonneg (by norm_num)) hlog2_pos.le
    have hmul_pow : (2 * (n : ℝ)) ^ (Real.log 7 / Real.log 2) =
        (2 : ℝ) ^ (Real.log 7 / Real.log 2) * (n : ℝ) ^ (Real.log 7 / Real.log 2) :=
      Real.mul_rpow (by norm_num) (by positivity)
    rw [← Real.rpow_natCast 2 k]
    rw [← Real.rpow_natCast 2 k] at hpow_le
    rw [hmul_pow, h2pow] at hpow_le
    exact hpow_le
  · intro ω hω
    rcases hω with ⟨C, hC, h⟩
    by_contra hω_lt
    push Not at hω_lt
    obtain ⟨N, hN⟩ := exists_nat_gt (C ^ (1 / (2 - ω)))
    have hN1 : 1 ≤ N := by
      have : 0 < C ^ (1 / (2 - ω)) := Real.rpow_pos_of_pos hC _
      exact_mod_cast (by linarith : (0 : ℝ) < N)
    obtain ⟨r, hr_rank, hr_le⟩ := h N hN1
    have hr_sq : (N : ℝ) ^ 2 ≤ (r : ℝ) := by exact_mod_cast matMulRank_ge_sq hr_rank
    have h_le : (N : ℝ) ^ 2 ≤ C * (N : ℝ) ^ ω := le_trans hr_sq hr_le
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
    have h_div : (N : ℝ) ^ (2 - ω) ≤ C := by
      rw [Real.rpow_sub hN_pos, Real.rpow_two]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hN_pos ω)).mpr h_le
    have hpow : C < (N : ℝ) ^ (2 - ω) := by
      have h1 : (C ^ (1 / (2 - ω))) ^ (2 - ω) < (N : ℝ) ^ (2 - ω) :=
        Real.rpow_lt_rpow (Real.rpow_pos_of_pos hC _).le hN (by linarith)
      rw [← Real.rpow_mul hC.le, one_div_mul_cancel (by linarith : 2 - ω ≠ 0), Real.rpow_one] at h1
      exact h1
    linarith

/-- **Strassen's bracket:** `2 ≤ ω ≤ log 7 / log 2 < 3` over any field `R`. -/
theorem matrixMulExponent_bounds (R : Type*) [Field R] :
    2 ≤ matrixMulExponent R ∧ matrixMulExponent R ≤ Real.log 7 / Real.log 2 :=
  ⟨two_le_matrixMulExponent R, matrixMulExponent_le_log2_7 R⟩

end PostMillenniumProblems.Complexity
