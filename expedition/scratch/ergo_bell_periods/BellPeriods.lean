import Mathlib
import Touchard

/-!
# Periods of Bell numbers

This file is self-contained apart from Mathlib and the accompanying
`Touchard.lean`.  It proves the first five values of OEIS A054767.  The
proofs for 2, 3 and 5 use the exact Touchard state and a kernel-checkable
finite order certificate.  The proof for 4 is the Pascal-shift certificate
used in formal-conjectures PR #10278.
-/

namespace BellPeriods

/-- Bell numbers modulo `p`. -/
def b (p n : ℕ) : ℕ := Nat.bell n % p

/-- The least positive period of the Bell sequence modulo `n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k | 0 < k ∧ ∀ m, b n (m + k) = b n m}

/-- Touchard's recurrence in `ZMod p`. -/
theorem touchard_recurrence (p n : ℕ) [Fact p.Prime] :
    (Nat.bell (n + p) : ZMod p) = Nat.bell n + Nat.bell (n + 1) :=
  Touchard.bell_add_prime p n

/-- The length-`p` state whose shift is controlled by Touchard's recurrence. -/
def state (p n : ℕ) : Fin p → ZMod p := fun i => Nat.bell (n + i)

def T2 (v : Fin 2 → ZMod 2) : Fin 2 → ZMod 2 := ![v 1, v 0 + v 1]
def T3 (v : Fin 3 → ZMod 3) : Fin 3 → ZMod 3 := ![v 1, v 2, v 0 + v 1]
def T5 (v : Fin 5 → ZMod 5) : Fin 5 → ZMod 5 :=
  ![v 1, v 2, v 3, v 4, v 0 + v 1]

lemma state_T2 (n : ℕ) : state 2 (n + 1) = T2 (state 2 n) := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  funext i
  fin_cases i
  · simp [state, T2, Nat.add_assoc]
  · simpa [state, T2, Nat.add_assoc, Nat.add_comm] using
      (touchard_recurrence 2 n)

lemma state_T3 (n : ℕ) : state 3 (n + 1) = T3 (state 3 n) := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  funext i
  fin_cases i
  · simp [state, T3, Nat.add_assoc]
  · simp [state, T3, Nat.add_assoc]
  · simpa [state, T3, Nat.add_assoc, Nat.add_comm] using
      (touchard_recurrence 3 n)

lemma state_T5 (n : ℕ) : state 5 (n + 1) = T5 (state 5 n) := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  funext i
  fin_cases i
  · simp [state, T5, Nat.add_assoc]
  · simp [state, T5, Nat.add_assoc]
  · simp [state, T5, Nat.add_assoc]
  · simp [state, T5, Nat.add_assoc]
  · simpa [state, T5, Nat.add_assoc, Nat.add_comm] using
      (touchard_recurrence 5 n)

lemma iterate_state {p : ℕ} (T : (Fin p → ZMod p) → (Fin p → ZMod p))
    (hstep : ∀ n, state p (n + 1) = T (state p n)) (n k : ℕ) :
    T^[k] (state p n) = state p (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, ← hstep]
      congr 2
      omega

lemma periodic_of_shift {p P : ℕ} (T : (Fin p → ZMod p) → (Fin p → ZMod p))
    (hstep : ∀ n, state p (n + 1) = T (state p n))
    (hT : ∀ v, T^[P] v = v) (n : ℕ) : b p (n + P) = b p n := by
  have h := congrFun (hT (state p n)) 0
  rw [iterate_state T hstep n P] at h
  exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp (by simpa [state] using h)

lemma a_eq_of_shift {p P : ℕ} (hP : 0 < P)
    (T : (Fin p → ZMod p) → (Fin p → ZMod p))
    (hstep : ∀ n, state p (n + 1) = T (state p n))
    (hT : ∀ v, T^[P] v = v)
    (hmin : ∀ k : Fin P, k.val ≠ 0 → T^[k.val] (state p 0) ≠ state p 0) :
    a p = P := by
  have hper : Function.Periodic (b p) P := periodic_of_shift T hstep hT
  refine IsLeast.csInf_eq ⟨⟨hP, hper⟩, ?_⟩
  rintro k ⟨hk0, hk⟩
  by_contra hknot
  have hklt : k < P := by omega
  have hstate : state p k = state p 0 := by
    funext i
    have hi : (Nat.bell (i + k) : ZMod p) = Nat.bell i :=
      (ZMod.natCast_eq_natCast_iff' _ _ p).mpr (hk i)
    simpa [state, Nat.add_comm] using hi
  have heq : T^[k] (state p 0) = state p 0 := by
    rw [iterate_state T hstep 0 k]
    simpa using hstate
  let kf : Fin P := ⟨k, hklt⟩
  exact hmin kf (by simpa [kf] using Nat.ne_of_gt hk0) (by simpa [kf] using heq)

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by
  refine IsLeast.csInf_eq ⟨⟨Nat.one_pos, fun _ => by simp [b, Nat.mod_one]⟩, ?_⟩
  intro k hk
  exact hk.1

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by
  apply a_eq_of_shift (p := 2) (P := 3) (by decide) T2 state_T2
  · decide +kernel
  · decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 13 := by
  apply a_eq_of_shift (p := 3) (P := 13) (by decide) T3 state_T3
  · decide +kernel
  · decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 781 := by
  apply a_eq_of_shift (p := 5) (P := 781) (by decide) T5 state_T5
  · decide +kernel
  · decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 12 := by
  let v : ZMod 12 → ZMod 4 := ![1, 1, 2, 1, 3, 0, 3, 1, 0, 3, 3, 2]
  -- Adding each entry to its predecessor gives the binomial sums in the Bell recurrence.
  let row (i : ZMod 12) :=
    (fun f : ZMod 12 → ZMod 4 => fun j => f j + f (j - 1))^[i.val] v
  have step : ∀ i j : ZMod 12, row (i + 1) j = row i j + row i (j - 1) := by
    decide +kernel
  have diag : ∀ i : ZMod 12, row i i = v (i + 1) := by decide +kernel
  have transform (n : ℕ) (j : ZMod 12) :
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ZMod 4) * v (j - i)) = row n j := by
    induction n generalizing j with
    | zero => simp [show row 0 = v from rfl]
    | succ n ih =>
      rw [Finset.sum_choose_succ_mul (fun i _ => v (j - i)), Nat.cast_succ, step, ih]
      simp only [Nat.cast_add, Nat.cast_one, ← sub_sub, sub_right_comm j _ (1 : ZMod 12), ih]
  have hb (n : ℕ) : (n.bell : ZMod 4) = v n := by
    induction n using Nat.caseStrongRecOn with
    | zero => rw [Nat.bell_zero, Nat.cast_one, Nat.cast_zero]; rfl
    | ind n ih =>
      rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Nat.cast_sum, Nat.cast_succ, ← diag,
        ← transform]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.cast_mul, ih _ (Nat.sub_le _ _), Nat.cast_sub (show i ≤ n by simpa using hi)]
  simp only [a, b, ← ZMod.natCast_eq_natCast_iff', hb, Nat.cast_add]
  refine IsLeast.csInf_eq ⟨⟨by decide, fun m => by rw [ZMod.natCast_self, add_zero]⟩, ?_⟩
  rintro k ⟨hk, h⟩
  have small : ∀ k : ℕ, k < 12 → 0 < k → v k = v 0 → v (1 + k) ≠ v 1 := by
    decide +kernel
  exact le_of_not_gt fun hlt => small k hlt hk (by simpa using h 0) (by simpa using h 1)

end BellPeriods