import Door29.SplitRank
import Door29.OrderedRank
import Door29.ZornPullback

/-! # Lower bound in the stored Zorn basis and after scalar extension -/

namespace Door25.Lower

open Lean.Grind Semiring CommSemiring Ring
open Door25.LA
open Door25.Pencil (Decomposes Embedding)

attribute [local instance] Ring.intCast

variable {K R : Type} [Field K] [Field R] {m : Nat}

def pull (x : Fin 8 → K) (i : Fin 8) : K :=
  fsum fun j => Int.cast (P j i) * x j

def hit (a b c : Mat K m 8) (i j k : Fin 8) :=
  fsum fun s => a s i * (b s j * c s k)

theorem pull_cycle (a b c : Mat K m 8) (i j k : Fin 8) :
    pull (fun z => hit a b c z j k) i = hit b c (fun s => pull (a s)) j k i := by
  simp only [pull, hit, ← fsum_mul_left]
  rw [fsum_comm (fun z s => Int.cast (P z i) * (a s z * (b s j * c s k)))]
  apply congrArg fsum
  funext s
  apply congrArg fsum
  funext z
  simp only [mul_assoc, mul_left_comm, mul_comm]

theorem pullback_cast (i j k : Fin 8) :
    (pull (fun w => pull (fun u => pull (fun v =>
      Int.cast (zornTensor u v w)) j) i) k : K) = 2 * Int.cast (splitLCoeff i k j) := by
  have t := congrArg (fun z => (Int.cast z : K)) (zorn_pullback i j k)
  simp only [pullInputs, splitSumZ_cast, intCast_mul] at t
  rw [show (Int.cast 2 : K) = 2 from Ring.intCast_ofNat 2] at t
  exact t

variable {A : Mat K m 8} {U : Mat K 8 m} {W : Mat K m 8}

theorem zorn_expansion (h : Decomposes zorn A U W) (u v w : Fin 8) :
    (Int.cast (zornTensor u v w) : K) = hit W A (transpose U) v u w := by
  refine (h u w v).trans ?_
  apply congrArg fsum
  funext s
  simp only [transpose, mul_comm, mul_left_comm]

theorem zorn_hit (h : Decomposes zorn A U W) (i j k : Fin 8) :
    hit (fun s => pull (W s)) (fun s => pull (A s))
      (fun s => pull (transpose U s)) j i k = 2 * Int.cast (splitLCoeff i k j) := by
  rw [← pullback_cast]
  simp only [zorn_expansion h, pull_cycle]

theorem map_sum {n : Nat} (e : Embedding R K) (f : Fin n → R) :
    e.toFun (fsum f) = fsum (fun i => e.toFun (f i)) := by
  induction n with
  | zero => exact e.zero
  | succ n ih => rw [fsum, e.add, ih, fsum]

theorem map_int (e : Embedding R K) (z : Int) :
    e.toFun (Int.cast z) = Int.cast z := by
  have pos (n : Nat) : e.toFun (Int.cast (Int.ofNat n)) = Int.cast (Int.ofNat n) := by
    induction n with
    | zero => exact (congrArg e.toFun intCast_zero).trans (e.zero.trans intCast_zero.symm)
    | succ n ih =>
      have succ : Int.ofNat (n+1) = Int.ofNat n + 1 := rfl
      rw [succ, intCast_add, intCast_add, e.add, ih, intCast_one, intCast_one, e.one]
  cases z with
  | ofNat n => exact pos n
  | negSucc n =>
    have neg (x : R) : e.toFun (-x) = -e.toFun x := by
      apply cancel_sum (a := e.toFun x)
      rw [← e.add, AddCommGroup.add_neg_cancel, e.zero, AddCommGroup.add_neg_cancel]
    have ne : Int.negSucc n = -Int.ofNat (n+1) := rfl
    rw [ne, intCast_neg, intCast_neg, neg, pos]

theorem map_decomposition {n : Nat} {A : Mat R m n} {U : Mat R n m} {W : Mat R m n}
    {op : Pencil.Law} (e : Embedding R K) (h : Decomposes op A U W) :
    Decomposes op (fun i j => e.toFun (A i j)) (fun i j => e.toFun (U i j))
      (fun i j => e.toFun (W i j)) := by
  intro i j k
  have t := congrArg e.toFun (h i j k)
  change e.toFun (Int.cast _) = _ at t
  rw [map_int, map_sum] at t
  simp only [e.mul] at t
  exact t

variable [IsCharP K 0]

theorem zorn_rank_ge_17 (sq : ∀ z : K, ∃ r, r*r = z) (h : Decomposes zorn A U W) :
    17 ≤ m := by
  apply split_rank (a := fun s => pull (A s))
    (x := fun s k => (2 : K)⁻¹ * pull (transpose U s) k)
    (y := fun s => pull (W s)) sq
  intro i j k
  have t := congrArg (fun x => (2 : K)⁻¹ * x) (zorn_hit h i j k)
  rw [← mul_assoc (2 : K)⁻¹ 2, Field.inv_mul_cancel two_ne_zero, one_mul] at t
  rw [← t, hit, ← fsum_mul_left]
  apply congrArg fsum
  funext s
  simp only [mul_comm, mul_left_comm]

theorem split_rank_ge_17 (sq : ∀ z : K, ∃ r, r*r = z) (h : Decomposes split A U W) :
    17 ≤ m := by
  apply split_rank (a := A) (x := transpose U) (y := W) sq
  intro i j k
  refine (h i k j).trans ?_
  apply congrArg fsum
  funext s
  rw [mul_comm (U k s), mul_assoc]
  rfl

theorem zorn_base (e : Embedding R K) (sq : ∀ z : K, ∃ r, r*r = z)
    {A : Mat R m 8} {U : Mat R 8 m} {W : Mat R m 8}
    (h : Decomposes zorn A U W) : 17 ≤ m :=
  zorn_rank_ge_17 sq (map_decomposition e h)

theorem split_base (e : Embedding R K) (sq : ∀ z : K, ∃ r, r*r = z)
    {A : Mat R m 8} {U : Mat R 8 m} {W : Mat R m 8}
    (h : Decomposes split A U W) : 17 ≤ m :=
  split_rank_ge_17 sq (map_decomposition e h)

end Door25.Lower
