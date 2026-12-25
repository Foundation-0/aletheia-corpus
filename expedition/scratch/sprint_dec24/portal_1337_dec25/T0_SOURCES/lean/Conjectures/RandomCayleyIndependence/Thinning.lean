import Conjectures.RandomCayleyIndependence.Prob
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.Complex.Basic

/-!
# Thinning a matching and truncating at two
-/

namespace RandomCayleyIndependence

open Finset

set_option linter.unusedSectionVars false

/-- The probability of at most one success in `n` trials of probability `s`. -/
def atMostOne (s : ℝ) (n : ℕ) : ℝ := (1 - s) ^ n + n * s * (1 - s) ^ (n - 1)

/-- The expectation of `min 2 (Bin(k, s))`. -/
def trunc (s : ℝ) (k : ℕ) : ℝ := 2 - 2 * (1 - s) ^ k - k * s * (1 - s) ^ (k - 1)

lemma trunc_zero (s : ℝ) : trunc s 0 = 0 := by norm_num [trunc]

lemma trunc_succ (s : ℝ) (n : ℕ) : trunc s (n + 1) - trunc s n = s * atMostOne s n := by
  cases n with
  | zero => simp [trunc, atMostOne]; ring
  | succ n =>
    simp only [trunc, atMostOne, Nat.add_sub_cancel]
    push_cast
    ring

lemma atMostOne_le_one {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (n : ℕ) : atMostOne s n ≤ 1 := by
  cases n with
  | zero => simp [atMostOne]
  | succ n =>
    have e : atMostOne s (n + 1) = (1 - s) ^ n * (1 + n * s) := by
      simp only [atMostOne, Nat.add_sub_cancel]; push_cast; ring
    rw [e]
    have b : 1 + n * s ≤ (1 + s) ^ n := one_add_mul_le_pow (by linarith) n
    refine (mul_le_mul_of_nonneg_left b (pow_nonneg (by linarith) n)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)

lemma one_sub_atMostOne_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (n : ℕ) :
    1 - atMostOne s n ≤ ((n + 1) * s) ^ 2 := by
  cases n with
  | zero => simp [atMostOne, sq_nonneg]
  | succ n =>
    have e : atMostOne s (n + 1) = (1 - s) ^ n * (1 + n * s) := by
      simp only [atMostOne, Nat.add_sub_cancel]; push_cast; ring
    have b : 1 + n * (-s) ≤ (1 + -s) ^ n := one_add_mul_le_pow (by linarith) n
    rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at b
    have hn : (0:ℝ) ≤ n * s := by positivity
    have le : (n:ℝ) * s ≤ (((n+1 : ℕ) : ℝ) + 1) * s := by
      push_cast; nlinarith
    have sq : (n * s) ^ 2 ≤ ((((n+1 : ℕ) : ℝ) + 1) * s) ^ 2 := pow_le_pow_left₀ hn le 2
    have h3 : (1 - n * s) * (1 + n * s) ≤ atMostOne s (n + 1) := by
      rw [e]
      exact mul_le_mul_of_nonneg_right b (by positivity)
    nlinarith

/-- The increment of the residual `k - R · trunc(1/R, k)`. -/
noncomputable def incr (s : ℝ) (n : ℕ) : ℝ := 1 - atMostOne s n

lemma incr_nonneg {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (n : ℕ) : 0 ≤ incr s n := by
  have := atMostOne_le_one h0 h1 n
  unfold incr; linarith

lemma incr_le_one {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (n : ℕ) : incr s n ≤ 1 := by
  have : 0 ≤ atMostOne s n := by
    unfold atMostOne
    have : 0 ≤ 1 - s := by linarith
    positivity
  unfold incr; linarith

lemma sum_incr {R : ℝ} (hR : R ≠ 0) (k : ℕ) :
    ∑ n ∈ range k, incr (1 / R) n = k - R * trunc (1 / R) k := by
  induction k with
  | zero => simp [trunc_zero]
  | succ k ih =>
    rw [sum_range_succ, ih]
    have := trunc_succ (1 / R) k
    have e : trunc (1 / R) (k + 1) = trunc (1 / R) k + 1 / R * atMostOne (1 / R) k := by linarith
    rw [e, incr]
    push_cast
    field_simp
    ring

/-- The quadratic decay of the increments gives a sum of size `1/R`. -/
lemma sum_incr_div_le {R : ℝ} (hR : 1 ≤ R) (K : ℕ) :
    ∑ n ∈ range K, incr (1 / R) n / ((n : ℝ) + 1) ^ 2 ≤ 4 / R := by
  have hR0 : 0 < R := by linarith
  have s0 : 0 ≤ 1 / R := by positivity
  have s1 : 1 / R ≤ 1 := by rw [div_le_one hR0]; exact hR
  have term : ∀ n : ℕ, incr (1 / R) n / ((n : ℝ) + 1) ^ 2
      ≤ 4 / (n + R) - 4 / (((n + 1 : ℕ) : ℝ) + R) := by
    intro n
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have d1 : 0 < (n:ℝ) + R := by linarith
    have d2 : 0 < (n:ℝ) + 1 + R := by linarith
    have e : 4 / ((n:ℝ) + R) - 4 / (((n + 1 : ℕ) : ℝ) + R)
        = 4 / ((n + R) * (n + 1 + R)) := by
      push_cast
      rw [div_sub_div _ _ d1.ne' d2.ne']
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    rcases le_total ((n:ℝ) + 1) R with h | h
    · have hi : incr (1 / R) n ≤ ((n + 1) * (1 / R)) ^ 2 := one_sub_atMostOne_le s0 s1 n
      have prod : ((n:ℝ) + R) * (n + 1 + R) ≤ 4 * R ^ 2 := by
        have a : (n:ℝ) + R ≤ 2 * R := by linarith
        have b : (n:ℝ) + 1 + R ≤ 2 * R := by linarith
        exact (mul_le_mul a b d2.le (by linarith)).trans_eq (by ring)
      refine (mul_le_mul hi prod (by positivity) (by positivity)).trans_eq ?_
      field_simp
    · have hi : incr (1 / R) n ≤ 1 := incr_le_one s0 s1 n
      have prod : ((n:ℝ) + R) * (n + 1 + R) ≤ 4 * ((n:ℝ) + 1) ^ 2 := by
        have a : (n:ℝ) + R ≤ 2 * (n + 1) := by linarith
        have b : (n:ℝ) + 1 + R ≤ 2 * (n + 1) := by linarith
        exact (mul_le_mul a b d2.le (by linarith)).trans_eq (by ring)
      refine (mul_le_mul hi prod (by positivity) zero_le_one).trans_eq ?_
      ring
  refine (sum_le_sum fun n _ => term n).trans ?_
  rw [sum_range_sub' (fun n : ℕ => 4 / ((n:ℝ) + R))]
  have : (0:ℝ) ≤ 4 / ((K:ℝ) + R) := by positivity
  simp only [Nat.cast_zero, zero_add]
  linarith

section Matching

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The number of edges of `E` with both ends retained. -/
def kept (E : Finset (α × β)) (ζ : α → Bool) (ζ' : β → Bool) : ℕ :=
  (E.filter fun q => ζ q.1 ∧ ζ' q.2).card

lemma pow_kept (E : Finset (α × β)) (ζ : α → Bool) (ζ' : β → Bool) (z : ℝ) :
    z ^ kept E ζ ζ' = ∏ q ∈ E, (1 + (z - 1) * bit (ζ q.1) * bit (ζ' q.2)) := by
  unfold kept
  rw [← prod_const, prod_filter]
  refine prod_congr rfl fun q _ => ?_
  cases h1 : ζ q.1 <;> cases h2 : ζ' q.2 <;> simp [bit]

lemma Ex_pow_kept (E : Finset (α × β)) (h1 : Set.InjOn Prod.fst (E : Set (α × β)))
    (h2 : Set.InjOn Prod.snd (E : Set (α × β))) (qA qB z : ℝ) :
    Ex qA (fun ζ => Ex qB (fun ζ' => z ^ kept E ζ ζ'))
      = (1 - qA * qB + qA * qB * z) ^ E.card := by
  have swap : Ex qA (fun ζ => Ex qB (fun ζ' => z ^ kept E ζ ζ'))
      = Ex qB (fun ζ' => Ex qA (fun ζ => z ^ kept E ζ ζ')) := by
    unfold Ex
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have inner : ∀ ζ' : β → Bool, Ex qA (fun ζ => z ^ kept E ζ ζ')
      = ∏ q ∈ E, (1 + qA * (z - 1) * bit (ζ' q.2)) := by
    intro ζ'
    simp_rw [pow_kept]
    rw [Ex_prod_injOn qA E Prod.fst h1 (fun q b => 1 + (z - 1) * bit b * bit (ζ' q.2))]
    refine prod_congr rfl fun q _ => ?_
    simp only [bit, ite_true, Bool.false_eq_true, ite_false]
    ring
  rw [swap]
  simp_rw [inner]
  rw [Ex_prod_injOn qB E Prod.snd h2 (fun _ b => 1 + qA * (z - 1) * bit b), ← prod_const]
  refine prod_congr rfl fun q _ => ?_
  simp only [bit, ite_true, Bool.false_eq_true, ite_false]
  ring

open Polynomial in
/-- A matching retains `min 2` of its edges with expectation `trunc`. -/
lemma Ex_min_kept (E : Finset (α × β)) (h1 : Set.InjOn Prod.fst (E : Set (α × β)))
    (h2 : Set.InjOn Prod.snd (E : Set (α × β))) (qA qB : ℝ) :
    Ex qA (fun ζ => Ex qB (fun ζ' => min 2 (kept E ζ ζ' : ℝ))) = trunc (qA * qB) E.card := by
  set s := qA * qB with hs
  let P : ℝ[X] := ∑ ζ : α → Bool, ∑ ζ' : β → Bool,
    C (wt qA ζ * wt qB ζ') * X ^ kept E ζ ζ'
  let Q : ℝ[X] := (C (1 - s) + C s * X) ^ E.card
  have PQ : P = Q := by
    refine Polynomial.funext fun z => ?_
    have := Ex_pow_kept E h1 h2 qA qB z
    rw [← hs] at this
    simp only [P, Q, eval_finsetSum, eval_mul, eval_pow, eval_C, eval_X, eval_add]
    rw [← this]
    unfold Ex
    refine sum_congr rfl fun ζ _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun ζ' _ => by ring
  have ev0 : ∑ ζ : α → Bool, ∑ ζ' : β → Bool,
      wt qA ζ * wt qB ζ' * (0:ℝ) ^ kept E ζ ζ' = (1 - s) ^ E.card := by
    have := congrArg (eval 0) PQ
    simpa [P, Q, eval_finsetSum] using this
  have ev1 : ∑ ζ : α → Bool, ∑ ζ' : β → Bool,
      wt qA ζ * wt qB ζ' * ((kept E ζ ζ' : ℝ) * (0:ℝ) ^ (kept E ζ ζ' - 1))
        = E.card * (1 - s) ^ (E.card - 1) * s := by
    have := congrArg (fun p => (derivative p).eval 0) PQ
    simpa [P, Q, derivative_sum, derivative_mul, derivative_X_pow, derivative_pow,
      eval_finsetSum] using this
  have mn : ∀ k : ℕ, min 2 (k:ℝ) = 2 - 2 * (0:ℝ) ^ k - (k:ℝ) * (0:ℝ) ^ (k - 1) := by
    intro k
    match k with
    | 0 => norm_num
    | 1 => norm_num
    | k + 2 =>
      have : (2:ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [min_eq_left this]
      simp
  have mass : ∑ ζ : α → Bool, ∑ ζ' : β → Bool, wt qA ζ * wt qB ζ' = 1 := by
    have a : ∑ ζ : α → Bool, wt qA ζ = 1 := by simpa [Ex] using Ex_const (ι := α) qA 1
    have b : ∑ ζ : β → Bool, wt qB ζ = 1 := by simpa [Ex] using Ex_const (ι := β) qB 1
    rw [← sum_mul_sum, a, b, one_mul]
  have expand : Ex qA (fun ζ => Ex qB (fun ζ' => min 2 (kept E ζ ζ' : ℝ)))
      = 2 * (∑ ζ : α → Bool, ∑ ζ' : β → Bool, wt qA ζ * wt qB ζ')
        - 2 * (∑ ζ : α → Bool, ∑ ζ' : β → Bool,
          wt qA ζ * wt qB ζ' * (0:ℝ) ^ kept E ζ ζ')
        - ∑ ζ : α → Bool, ∑ ζ' : β → Bool,
          wt qA ζ * wt qB ζ' * ((kept E ζ ζ' : ℝ) * (0:ℝ) ^ (kept E ζ ζ' - 1)) := by
    simp only [Ex, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun ζ _ => sum_congr rfl fun ζ' _ => ?_
    rw [mn]
    ring
  rw [expand, mass, ev0, ev1, trunc]
  ring

end Matching

end RandomCayleyIndependence
