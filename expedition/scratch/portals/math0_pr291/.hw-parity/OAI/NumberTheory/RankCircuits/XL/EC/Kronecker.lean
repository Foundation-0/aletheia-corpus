/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Tactic.Ring

/-!
# A fast tactic for polynomial identities with few variables: mathematical core

Assign bases adaptively. Comparing at one huge point exactly proves the identity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Kron

abbrev Values := ℕ → ℕ
abbrev Weight := Values → ℕ

/-! `row w j` assigns values to the first j variables. -/

def step (w : Weight) (j : ℕ) (r : Values) : Values := fun i =>
  cond (Nat.beq j i) (Nat.add (w r) 1) (r i)

def row (w : Weight) (j : ℕ) : Values := Nat.rec (fun _ => 1) (step w) j

theorem row_succ (w : Weight) (j i : ℕ) :
    row w (j+1) i = if j = i then w (row w j) + 1 else row w j i := by
  change cond (Nat.beq j i) (w (row w j) + 1) (row w j i) = _
  simp [Bool.cond_eq_ite]

/-- Positive binary exponents. -/
inductive Bin
| one
| twice (b : Bin)
| plus (b : Bin)

def Bin.val (b : Bin) : ℕ :=
  Bin.rec 1 (fun _ k => Nat.add k k) (fun _ k => Nat.add (Nat.add k k) 1) b

/-! The peel lemma: a polynomial of cost at most c can't be a
nonzero multiple of `X - B` for `B > c`. The cost will interface
with polynomial multiplication via an operator norm. -/

open MvPolynomial AddMonoidAlgebra
abbrev U := MvPolynomial ℕ ℤ

def Small (p : U) (k : ℕ) := ∀ m, (p.coeff m).natAbs ≤ k
def Cost (p : U) (c : ℕ) :=
  ∀ {g k}, Small g k → Small (p*g) (c*k)

private theorem coeff_k (k : ℕ) (g : U) (m) :
    ((k : U) * g).coeff m = k * g.coeff m := by
  simpa using coeff_C_mul m (k:ℤ) g

namespace Cost
variable {p q : U} {c d : ℕ}

private theorem nat (c : ℕ) : Cost c c := by
  intro g k h m
  rw [coeff_k, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (h m)

private theorem var (i : ℕ) : Cost (X i) 1 := by
  intro g k h m
  rw [one_mul, coeff_X_mul']
  split
  · exact h _
  · simp

private theorem neg (hp : Cost p c) : Cost (-p) c := by
  intro g k h m
  rw [neg_mul, coeff_neg, Int.natAbs_neg]
  exact hp h m

private theorem add (hp : Cost p c) (hq : Cost q d) :
    Cost (p+q) (c+d) := by
  intro g k h m
  rw [add_mul, add_mul, coeff_add]
  exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (hp h m) (hq h m))

private theorem mul (hp : Cost p c) (hq : Cost q d) :
    Cost (p*q) (c*d) := by
  intro g k h
  rw [mul_assoc, mul_assoc]
  exact hp (hq h)

private theorem small (hp : Cost p c) : Small p c := by
  have hu : Small 1 1 := by intro m; rw [coeff_one]; split <;> simp
  simpa using hp hu

private theorem peel (hp : Cost p c) {B i : ℕ}
    (hB : c < B) (h : (X i:U) - (B:U) ∣ p) : p = 0 := by
  obtain ⟨g,rfl⟩ := h
  suffices gz : g = 0 by rw [gz, mul_zero]
  ext m
  rw [coeff_zero]
  induction hm : (m i) using Nat.strong_induction_on generalizing m with
  | _ k ih =>
    have prev : (X i * g).coeff m = 0 := by
      rw [coeff_X_mul']
      split
      · rename_i hi
        rw [Finsupp.mem_support_iff, hm] at hi
        exact ih (k-1) (by omega) _ (by simp [hm])
      · rfl
    have ht := hp.small m
    rw [sub_mul, coeff_sub, prev, coeff_k, zero_sub, Int.natAbs_neg,
      Int.natAbs_mul, Int.natAbs_natCast] at ht
    by_contra hn
    have hp' : 1 ≤ (g.coeff m).natAbs := Int.natAbs_pos.mpr hn
    exact (not_lt_of_ge ((Nat.le_mul_of_pos_right _ hp').trans ht)) hB

end Cost

/-- The absolute bound and the signed value at any choice of bases. -/
structure Form where
  cost : Weight
  val : Values → ℤ

namespace Form

def num (k : ℕ) : Form := ⟨fun _ => k, fun _ => k⟩
def atom (i : ℕ) : Form := ⟨fun r => r i, fun r => r i⟩
def neg (a : Form) : Form := ⟨a.cost, fun r => -a.val r⟩
def add (a b : Form) : Form :=
  ⟨fun r => Nat.add (a.cost r) (b.cost r), fun r => a.val r + b.val r⟩
def sub (a b : Form) := add a (neg b)
def mul (a b : Form) : Form :=
  ⟨fun r => Nat.mul (a.cost r) (b.cost r), fun r => a.val r * b.val r⟩
def pow (a : Form) (b : Bin) : Form :=
  Bin.rec a (fun _ p => mul p p) (fun _ p => mul (mul p p) a) b

end Form

variable {R : Type*} [CommRing R] (n : ℕ) (xs : ℕ → R)

def Rep (x : R) (a : Form) : Prop :=
  ∀ w : Weight, ∃ p : ℕ → U,
    aeval xs (p 0) = x ∧
    p n = (a.val (row w n) : U) ∧
    (∀ j, Cost (p j) (a.cost (row w j))) ∧
    (∀ j, (X j:U) - (↑(w (row w j) + 1) : U) ∣ p j - p (j+1))

namespace Rep

theorem num (k : ℕ) : Rep n xs k (.num k) :=
  fun _ => ⟨fun _ => k, map_natCast _ _, by simp [Form.num], fun _ => Cost.nat _, by simp⟩

theorem zero : Rep n xs 0 (.num 0) := by simpa using num n xs 0
theorem one : Rep n xs 1 (.num 1) := by simpa using num n xs 1

theorem neg (x a) (hx : Rep n xs x a) : Rep n xs (-x) a.neg := by
  intro w
  obtain ⟨p,b,t,c,d⟩ := hx w
  refine ⟨fun j => -p j, by rw [map_neg, b], by simp [t, Form.neg],
    fun j => Cost.neg (c j), fun j => ?_⟩
  rw [neg_sub_neg, ← neg_sub (p j), dvd_neg]
  exact d j

theorem add (x a y b) (hx : Rep n xs x a) (hy : Rep n xs y b) :
    Rep n xs (x+y) (a.add b) := by
  intro w
  obtain ⟨p,bp,tp,cp,dp⟩ := hx w
  obtain ⟨q,bq,tq,cq,dq⟩ := hy w
  refine ⟨fun j => p j + q j, by rw [map_add, bp, bq], by simp [tp,tq,Form.add],
    fun j => Cost.add (cp j) (cq j), fun j => ?_⟩
  rw [add_sub_add_comm]
  exact dvd_add (dp j) (dq j)

theorem sub (x a y b) (hx : Rep n xs x a) (hy : Rep n xs y b) :
    Rep n xs (x-y) (a.sub b) := by
  rw [sub_eq_add_neg]
  exact add _ _ _ _ _ _ hx (neg _ _ _ _ hy)

variable {n xs} in
theorem mul {x a y b} (hx : Rep n xs x a) (hy : Rep n xs y b) :
    Rep n xs (x*y) (a.mul b) := by
  intro w
  obtain ⟨p,bp,tp,cp,dp⟩ := hx w
  obtain ⟨q,bq,tq,cq,dq⟩ := hy w
  refine ⟨fun j => p j * q j, by rw [map_mul, bp, bq], by simp [tp,tq,Form.mul],
    fun j => Cost.mul (cp j) (cq j), fun j => ?_⟩
  rw [← sub_add_sub_cancel (p j * q j) (p (j+1) * q j), ← sub_mul, ← mul_sub]
  exact dvd_add (dvd_mul_of_dvd_left (dp j) _) (dvd_mul_of_dvd_right (dq j) _)

theorem powZ (x : R) : Rep n xs (x ^ 0) (.num 1) := by simpa using one n xs

theorem pow (x a) (b : Bin) (h : Rep n xs x a) :
    Rep n xs (x ^ b.val) (a.pow b) := by
  induction b with
  | one => change Rep n xs (x ^ 1) a; simpa
  | twice b ih =>
    change Rep n xs (x ^ (b.val + b.val)) _
    rw [pow_add]
    exact ih.mul ih
  | plus b ih =>
    change Rep n xs (x ^ (b.val + b.val + 1)) _
    rw [pow_succ, pow_add]
    exact (ih.mul ih).mul h

theorem finish (x a y b) (hx : Rep n xs x a) (hy : Rep n xs y b)
    (pass : ((a.sub b).val (row (a.sub b).cost n) == 0) = true) : x = y := by
  obtain ⟨p,h,t,c,d⟩ := sub _ _ _ _ _ _ hx hy (a.sub b).cost
  have unify (k) : p k = 0 → p 0 = 0 := by
    induction k with
    | zero => exact id
    | succ k ih =>
      intro hz
      have hd := d k
      rw [hz, sub_zero] at hd
      exact ih (Cost.peel (c k) (Nat.lt_succ_self _) hd)
  apply sub_eq_zero.mp
  rw [← h, unify n (by rw [t,eq_of_beq pass,Int.cast_zero]), map_zero]

theorem atom (i : ℕ) (hi : Nat.ble (Nat.add i 1) n = true) :
    Rep n xs (xs i) (.atom i) := by
  have hin : i < n := Nat.le_of_ble_eq_true hi
  intro w
  have unused (j : ℕ) (hj : j ≤ i) : row w j i = 1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [row_succ, ite_eq_right (by omega)]
      exact ih (by omega)
  refine ⟨fun j => if i < j then (row w j i : U) else X i, ?_, ?_, fun j => ?_, fun j => ?_⟩
  · simp
  · simp [Form.atom, hin]
  · change Cost _ (row w j i)
    dsimp only
    split
    · exact Cost.nat _
    · rw [unused _ (by omega)]
      exact Cost.var _
  · dsimp only
    rcases lt_trichotomy i j with h|h|h
    · rw [ite_eq_left h, ite_eq_left (by omega), row_succ, ite_eq_right h.ne', sub_self]
      exact dvd_zero _
    · subst j
      rw [ite_eq_right (by omega), ite_eq_left (by omega), row_succ, ite_eq_left rfl]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
      exact dvd_zero _

end Rep

-- For building xs.
def fallback (R : Type*) [CommRing R] (_ : ℕ) : R := 0
def push (R : Type*) (x : R) (s : ℕ → R) (n : ℕ) : R := Nat.casesOn n x s
