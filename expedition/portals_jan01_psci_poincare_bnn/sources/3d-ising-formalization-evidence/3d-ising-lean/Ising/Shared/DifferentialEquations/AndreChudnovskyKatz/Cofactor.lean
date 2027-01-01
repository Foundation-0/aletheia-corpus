import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.OpDefs

/-!
# André–Chudnovsky–Katz over `ℚ`, stage C: the cofactor identity

`ack_cofactor_identity` (L-B2): in any algebra with two elements `x`, `d` such that
`d * x = x * d + 1`, the operators `L = Σ_{i ≤ n} c i ∂ ^ i`, `W_m = Σ_i (ackCofW c n m i) ∂ ^ i`
and `U_m = Σ_{i < n} (ackRemU c n m i) ∂ ^ i` satisfy `(c n) ^ m ∂ ^ m = W_m L + U_m`.
-/

open Polynomial

namespace Ising3D

/-- In a ring with `d * x = x * d + 1`: `d x ^ (n + 1) = x ^ (n + 1) d + (n + 1) x ^ n`. -/
theorem ack_d_mul_pow {A : Type*} [Ring A] (x d : A) (hxd : d * x = x * d + 1) (n : ℕ) :
    d * x ^ (n + 1) = x ^ (n + 1) * d + ((n + 1 : ℕ) : A) * x ^ n := by
  induction n with
  | zero => simpa using hxd
  | succ n ih =>
    rw [pow_succ x (n + 1), ← mul_assoc, ih, add_mul, mul_assoc (x ^ (n + 1)) d x, hxd, mul_add,
      mul_one, ← mul_assoc, mul_assoc _ (x ^ n) x, ← pow_succ]
    push_cast
    noncomm_ring

/-- In an algebra with `d * x = x * d + 1`, the element `d` differentiates polynomials in `x`:
`d f(x) = f(x) d + f'(x)`. -/
theorem ack_d_mul_aeval {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (x d : A)
    (hxd : d * x = x * d + 1) (f : R[X]) :
    d * aeval x f = aeval x f * d + aeval x (derivative f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, mul_add, hp, hq, derivative_add, map_add, add_mul]
    abel
  | monomial n r =>
    rw [aeval_monomial, derivative_monomial, aeval_monomial, ← mul_assoc,
      ← Algebra.commutes r d, mul_assoc, mul_assoc]
    rcases n with _ | n
    · simp
    · rw [ack_d_mul_pow x d hxd n, mul_add, map_mul, map_natCast]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_assoc]

/-- The remainders above the diagonal vanish: for `m < i < n` the coefficient of `∂ ^ i` in the
remainder of `(c n) ^ m ∂ ^ m` is zero. -/
theorem ackRemU_eq_zero_of_lt {R : Type*} [CommRing R] (c : ℕ → R[X]) (n m i : ℕ)
    (hmi : m < i) (hin : i < n) : ackRemU c n m i = 0 := by
  induction m generalizing i with
  | zero =>
    have : i ≠ 0 := by omega
    simp [ackRemU, this]
  | succ m ih =>
    have hi0 : i ≠ 0 := by omega
    have h1 : ackRemU c n m i = 0 := ih i (by omega) hin
    have h2 : ackRemU c n m (i - 1) = 0 := ih (i - 1) (by omega) (by omega)
    have h3 : ackRemU c n m (n - 1) = 0 := ih (n - 1) (by omega) (by omega)
    simp [ackRemU, hi0, h1, h2, h3]

/-- The cofactor `W_m` has order at most `m - n`: `ackCofW c n m i = 0` when `m < i + n`. -/
theorem ackCofW_eq_zero_of_lt {R : Type*} [CommRing R] (c : ℕ → R[X]) (n m i : ℕ)
    (h : m < i + n) : ackCofW c n m i = 0 := by
  induction m generalizing i with
  | zero => simp [ackCofW]
  | succ m ih =>
    have h1 : ackCofW c n m i = 0 := ih i (by omega)
    by_cases hi0 : i = 0
    · subst hi0
      have h3 : ackRemU c n m (n - 1) = 0 :=
        ackRemU_eq_zero_of_lt c n m (n - 1) (by omega) (by omega)
      simp [ackCofW, h1, h3]
    · have h2 : ackCofW c n m (i - 1) = 0 := ih (i - 1) (by omega)
      simp [ackCofW, hi0, h1, h2]

/-- Left multiplication of an operator by `T(x) d - m T'(x)`. -/
theorem ack_step_mul_opEval {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (x d : A)
    (hxd : d * x = x * d + 1) (T : R[X]) (m : ℕ) (y : ℕ → R[X]) (N : ℕ) :
    (aeval x T * d - (m : A) * aeval x (derivative T)) * ackOpEval x d y N =
      ackOpEval x d (fun i ↦ T * derivative (y i) - (m : R[X]) * derivative T * y i) N +
        ∑ i ∈ Finset.range N, aeval x (T * y i) * d ^ (i + 1) := by
  rw [ackOpEval, ackOpEval, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : d * aeval x (y i) = aeval x (y i) * d + aeval x (derivative (y i)) :=
    ack_d_mul_aeval x d hxd (y i)
  rw [sub_mul, mul_assoc (aeval x T) d, ← mul_assoc d, h1]
  simp only [map_sub, map_mul, map_natCast, pow_succ']
  noncomm_ring

/-- **L-B2 (cofactor identity).** In any `R`-algebra `A` with elements `x`, `d` such that
`d * x = x * d + 1`, and for `n ≥ 1`:
`(c n) ^ m (x) d ^ m = W_m L + U_m`, where `L = Σ_{i ≤ n} (c i)(x) d ^ i`,
`W_m = Σ_{i ≤ m} (ackCofW c n m i)(x) d ^ i` and `U_m = Σ_{i < n} (ackRemU c n m i)(x) d ^ i`.

Proof: induction on `m`; multiply the identity for `m` on the left by `T(x) d - m T'(x)`,
`T = c n`, use `ack_d_mul_aeval` to move `d` to the right, and replace `T(x) d ^ n` by
`L - Σ_{i < n} (c i)(x) d ^ i` in the top term of `T(x) d · U_m`; the recursions defining
`ackCofW` and `ackRemU` are exactly the resulting coefficients (referee report, L-B2). -/
theorem ack_cofactor_identity {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (x d : A)
    (hxd : d * x = x * d + 1) (c : ℕ → R[X]) (n : ℕ) (hn : 0 < n) (m : ℕ) :
    aeval x (c n ^ m) * d ^ m =
      ackOpEval x d (ackCofW c n m) (m + 1) * ackOpEval x d c (n + 1) +
        ackOpEval x d (ackRemU c n m) n := by
  induction m with
  | zero =>
    have h1 : ackOpEval x d (ackCofW c n 0) (0 + 1) = 0 := by
      simp [ackOpEval, ackCofW]
    have h2 : ackOpEval x d (ackRemU c n 0) n = 1 := by
      rw [ackOpEval, Finset.sum_eq_single 0]
      · simp [ackRemU]
      · intro i _ hi
        simp [ackRemU, hi]
      · intro h
        exact absurd (Finset.mem_range.mpr hn) h
    rw [h1, h2]
    simp
  | succ m ih =>
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    -- the three ingredients
    have hT : (aeval x (c (n' + 1)) * d - (m : A) * aeval x (derivative (c (n' + 1)))) *
        (aeval x (c (n' + 1) ^ m) * d ^ m) = aeval x (c (n' + 1) ^ (m + 1)) * d ^ (m + 1) := by
      have h1 := ack_d_mul_aeval x d hxd (c (n' + 1) ^ m)
      have h2 : c (n' + 1) * derivative (c (n' + 1) ^ m) =
          (m : R[X]) * derivative (c (n' + 1)) * c (n' + 1) ^ m := by
        rw [derivative_pow]
        rcases m with _ | k
        · simp
        · simp only [Nat.add_sub_cancel, map_natCast, pow_succ]
          ring
      have h3 := congrArg (aeval x) h2
      simp only [map_mul, map_natCast] at h3
      rw [sub_mul, mul_assoc (aeval x (c (n' + 1))) d, ← mul_assoc d, h1,
        pow_succ (c (n' + 1)) m, map_mul, pow_succ' d m]
      have h4 : aeval x (c (n' + 1)) * ((aeval x (c (n' + 1) ^ m) * d +
          aeval x (derivative (c (n' + 1) ^ m))) * d ^ m) =
          aeval x (c (n' + 1)) * aeval x (c (n' + 1) ^ m) * d * d ^ m +
            aeval x (c (n' + 1)) * aeval x (derivative (c (n' + 1) ^ m)) * d ^ m := by
        noncomm_ring
      rw [h4, h3]
      have h5 : aeval x (c (n' + 1) ^ m) * aeval x (c (n' + 1)) =
          aeval x (c (n' + 1)) * aeval x (c (n' + 1) ^ m) := by
        rw [← map_mul, ← map_mul, mul_comm]
      rw [h5]
      noncomm_ring
    have hW : ackOpEval x d (ackCofW c (n' + 1) (m + 1)) (m + 1 + 1) =
        (aeval x (c (n' + 1)) * d - (m : A) * aeval x (derivative (c (n' + 1)))) *
          ackOpEval x d (ackCofW c (n' + 1) m) (m + 1) +
          aeval x (ackRemU c (n' + 1) m n') := by
      rw [ack_step_mul_opEval x d hxd, ackOpEval, ackOpEval]
      have hsplit : ∀ i, aeval x (ackCofW c (n' + 1) (m + 1) i) * d ^ i =
          aeval x (c (n' + 1) * derivative (ackCofW c (n' + 1) m i) -
            (m : R[X]) * derivative (c (n' + 1)) * ackCofW c (n' + 1) m i) * d ^ i +
          aeval x (if i = 0 then ackRemU c (n' + 1) m n'
            else c (n' + 1) * ackCofW c (n' + 1) m (i - 1)) * d ^ i := by
        intro i
        rw [← add_mul, ← map_add]
        simp [ackCofW]
      rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib,
        Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ' _ (m + 1)]
      have h0 : ackCofW c (n' + 1) m (m + 1) = 0 :=
        ackCofW_eq_zero_of_lt c (n' + 1) m (m + 1) (by omega)
      simp only [h0, mul_zero, sub_self, map_zero, zero_mul, add_zero,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, pow_zero,
        mul_one, map_mul, map_sub, map_natCast]
      abel
    have hU : (aeval x (c (n' + 1)) * d - (m : A) * aeval x (derivative (c (n' + 1)))) *
        ackOpEval x d (ackRemU c (n' + 1) m) (n' + 1) =
        ackOpEval x d (ackRemU c (n' + 1) (m + 1)) (n' + 1) +
          aeval x (ackRemU c (n' + 1) m n') * ackOpEval x d c (n' + 1 + 1) := by
      rw [ack_step_mul_opEval x d hxd, ackOpEval, ackOpEval, ackOpEval]
      have hsplit : ∀ i, aeval x (ackRemU c (n' + 1) (m + 1) i) * d ^ i =
          aeval x (c (n' + 1) * derivative (ackRemU c (n' + 1) m i) -
            (m : R[X]) * derivative (c (n' + 1)) * ackRemU c (n' + 1) m i) * d ^ i +
          aeval x (if i = 0 then 0 else c (n' + 1) * ackRemU c (n' + 1) m (i - 1)) * d ^ i -
          aeval x (ackRemU c (n' + 1) m n') * (aeval x (c i) * d ^ i) := by
        intro i
        rw [← mul_assoc, ← map_mul, ← add_mul, ← sub_mul, ← map_add, ← map_sub]
        simp [ackRemU, mul_comm]
      rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_range_succ' (fun i ↦ aeval x (if i = 0 then 0
          else c (n' + 1) * ackRemU c (n' + 1) m (i - 1)) * d ^ i) n',
        Finset.sum_range_succ (fun i ↦ aeval x (c (n' + 1) * ackRemU c (n' + 1) m i) *
          d ^ (i + 1)) n',
        Finset.sum_range_succ (fun i ↦ aeval x (c i) * d ^ i) (n' + 1), ← Finset.mul_sum]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        map_zero, zero_mul, add_zero, map_mul, mul_add]
      have hcomm : aeval x (c (n' + 1)) * aeval x (ackRemU c (n' + 1) m n') =
          aeval x (ackRemU c (n' + 1) m n') * aeval x (c (n' + 1)) := by
        rw [← map_mul, ← map_mul, mul_comm]
      rw [hcomm]
      noncomm_ring
    rw [← hT, ih, mul_add, ← mul_assoc, hU, hW, add_mul]
    abel

end Ising3D
