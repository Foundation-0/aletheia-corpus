import Init

/-! # Finite sums and matrices for the rank arguments -/

namespace Door25.LA

open Lean.Grind

abbrev Mat (K : Type) (n m : Nat) := Fin n → Fin m → K

variable {K : Type} [Field K] {n m p : Nat}

def fsum : {n : Nat} → (Fin n → K) → K
  | 0, _ => 0
  | n+1, f => f 0 + fsum (n := n) (fun i => f i.succ)

def mv (A : Mat K n m) (x : Fin m → K) (i : Fin n) := fsum fun j => A i j * x j

def mm (A : Mat K n m) (B : Mat K m p) (i : Fin n) (j : Fin p) := fsum fun k => A i k * B k j

def ident (i j : Fin n) : K := if i = j then 1 else 0

def Independent (A : Mat K n m) : Prop :=
  ∀ x : Fin m → K, (∀ i, mv A x i = 0) → ∀ j, x j = 0

open Semiring CommSemiring Ring
open AddCommMonoid (zero_add add_left_comm)
open AddCommGroup (neg_zero neg_add)

theorem fsum_zero : fsum (fun _ : Fin n => (0 : K)) = 0 := by
  induction n <;> simp_all [fsum, add_zero]

theorem fsum_add (f g : Fin n → K) :
    fsum (fun i => f i + g i) = fsum f + fsum g := by
  induction n with
  | zero => simp [fsum, add_zero]
  | succ n ih =>
    simp only [fsum, ih, add_assoc]
    rw [add_left_comm (g 0)]

theorem fsum_neg (f : Fin n → K) : fsum (fun i => -f i) = -fsum f := by
  induction n with
  | zero => simp [fsum, neg_zero]
  | succ n ih => simp only [fsum, ih, neg_add]

theorem fsum_sub (f g : Fin n → K) :
    fsum (fun i => f i - g i) = fsum f - fsum g := by
  simp only [sub_eq_add_neg, fsum_add, fsum_neg]

theorem fsum_mul_left (a : K) (f : Fin n → K) :
    fsum (fun i => a * f i) = a * fsum f := by
  induction n with
  | zero => simp [fsum, mul_zero]
  | succ n ih => simp only [fsum, ih, left_distrib]

theorem fsum_mul_right (f : Fin n → K) (a : K) :
    fsum (fun i => f i * a) = fsum f * a := by
  induction n with
  | zero => simp [fsum, zero_mul]
  | succ n ih => simp only [fsum, ih, right_distrib]

theorem fsum_comm (f : Mat K n m) :
    fsum (fun i => fsum (fun j => f i j)) = fsum (fun j => fsum (fun i => f i j)) := by
  induction n with
  | zero => simp [fsum, fsum_zero]
  | succ n ih =>
    simp only [fsum, fsum_add]
    rw [ih (fun i j => f i.succ j)]

theorem ident_symm (i j : Fin n) : (ident i j : K) = ident j i := by
  simp [ident, eq_comm]

theorem fsum_ident (i : Fin n) (f : Fin n → K) :
    fsum (fun j => ident i j * f j) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [fsum, ident, one_mul, Ne.symm (Fin.succ_ne_zero _), zero_mul, fsum_zero, add_zero]
    · have h := ih k (fun j => f j.succ)
      simp only [ident] at h
      simp [fsum, ident, Fin.succ_ne_zero, zero_mul, zero_add, h]

theorem fsum_ident_right (f : Fin n → K) (i : Fin n) :
    fsum (fun j => f j * ident j i) = f i := by
  simp only [mul_comm _ (ident _ _), ident_symm _ i]
  exact fsum_ident i f

theorem mv_ident (x : Fin n → K) : mv ident x = x := by
  funext i
  exact fsum_ident i x

theorem mv_zero (A : Mat K n m) : mv A (fun _ => 0) = fun _ => 0 := by
  funext i
  simp only [mv, mul_zero, fsum_zero]

theorem mv_mm (A : Mat K n m) (B : Mat K m p) (x : Fin p → K) :
    mv (mm A B) x = mv A (mv B x) := by
  funext i
  simp only [mv, mm, ← fsum_mul_right, ← fsum_mul_left, mul_assoc]
  exact fsum_comm (fun j k => A i k * (B k j * x j))

theorem mm_ident (A : Mat K n m) : mm A ident = A := by
  funext i j
  exact fsum_ident_right (A i) j

theorem ident_mm (A : Mat K n m) : mm ident A = A := by
  funext i j
  exact fsum_ident i (fun k => A k j)

theorem mm_assoc {r : Nat} (A : Mat K n m) (B : Mat K m p) (C : Mat K p r) :
    mm (mm A B) C = mm A (mm B C) := by
  funext i j
  exact congrFun (mv_mm A B (fun k => C k j)) i

end Door25.LA
