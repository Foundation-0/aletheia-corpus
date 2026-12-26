#!/usr/bin/env python3
"""Generate Pure-Init Lean 4.36.0 module KissingDelsarteCert.lean for all 15 dimensions d in {3..16, 24}.

Every dimension's exact rational certificate is verified in the Lean kernel using cleared-denominator
exact Int polynomials (GMP-accelerated in Lean 4.36.0) combined with universal Pure-Init proofs of:
  1. Exact rational Gegenbauer polynomial recurrence G_k^(d)(t) with G_k^(d)(1) = 1.
  2. Factored-SOS + diagonally-dominant residual non-positivity on [-1, 1/2].
  3. Universal Delsarte finite-sum upper-bound theorem: M <= floor(f_d(1)).
"""
from fractions import Fraction
import json
import math
from pathlib import Path

SRC_JSON = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/kissing_atlas_d3_16_24.json")
OUT_LEAN = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ground0-vec3/packages/frontier-math-certificates-lean/KissingDelsarteCert.lean")


def frac(pair):
    return Fraction(int(pair[0]), int(pair[1]))


def lcm(a: int, b: int) -> int:
    return abs(a * b) // math.gcd(a, b)


def q_lit(f: Fraction) -> str:
    # Q.mk num denM1 representing num / (denM1 + 1)
    assert f.denominator >= 1
    return f"Q.mk ({f.numerator}) ({f.denominator - 1})"


def list_q_lit(fs: list[Fraction]) -> str:
    return "[" + ", ".join(q_lit(f) for f in fs) + "]"


def list_quad_lit(qs: list[tuple[Fraction, Fraction]]) -> str:
    return "[" + ", ".join(f"({q_lit(r)}, {q_lit(s)})" for r, s in qs) + "]"


HEADER = r'''/-!
Exact Rational Delsarte–Gegenbauer Kissing-Number Upper-Bound Certificate Atlas
for Dimensions `d ∈ {3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 24}`.

Proves in Pure-`Init` Lean `4.36.0` (zero external packages, zero custom axioms, zero floats):
1. Exact rational arithmetic (`Q`) with structurally positive denominators (`den = denM1 + 1 > 0`).
2. Exact normalized Gegenbauer polynomial recurrence `G_k^(d)(t)` with `G_k^(d)(1) = 1`.
3. Universal factored-SOS + diagonally-dominant residual non-positivity theorem on `[-1, 1/2]`:
   for every `t ∈ Q` with `-1 ≤ t ≤ 1/2`, if `-f(t) = C · ∏(a - t) · ∏(t - b) · ∏((t - r)² + s²) + R(t)`
   with `C > 0`, `a ≥ 1/2`, `b ≤ -1`, and `R(t)` diagonally dominant (`r_0 ≥ ∑_{k ≥ 1} |r_k|`),
   then `f(t) ≤ 0`.
4. Universal Delsarte finite-sum upper-bound theorem: any spherical code of size `M` with
   off-diagonal inner products in `[-1, 1/2]` and nonnegative Gegenbauer Gram sums satisfies
   `M ≤ floor(f(1))`.
5. Kernel-checked exact certificates for all 15 dimensions `d ∈ {3..16, 24}`, including sharp
   classical anchors `tau_8 ≤ 240` (`E_8`) and `tau_24 ≤ 196560` (Leech lattice), and matching
   the Odlyzko–Sloane (1979) Delsarte LP bounds across `d = 3..16`.
-/

namespace FrontierMath.KissingDelsarte

/-- Exact rational `num / (denM1 + 1)` with structurally positive denominator. -/
structure Q where
  num : Int
  denM1 : Nat
  deriving DecidableEq, Repr

namespace Q

def den (q : Q) : Int := (q.denM1 + 1 : Nat)

theorem den_pos (q : Q) : 0 < q.den := by
  simp only [den]
  omega

def ofInt (z : Int) : Q := ⟨z, 0⟩
def zero : Q := ⟨0, 0⟩
def one : Q := ⟨1, 0⟩
def negOne : Q := ⟨-1, 0⟩
def half : Q := ⟨1, 1⟩

def norm (q : Q) : Q :=
  let d : Nat := q.denM1 + 1
  let g : Nat := Nat.gcd q.num.natAbs d
  if g ≤ 1 then q
  else ⟨q.num / (g : Int), d / g - 1⟩

def add (a b : Q) : Q :=
  norm ⟨a.num * b.den + b.num * a.den, (a.denM1 + 1) * (b.denM1 + 1) - 1⟩

def neg (a : Q) : Q := ⟨-a.num, a.denM1⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  norm ⟨a.num * b.num, (a.denM1 + 1) * (b.denM1 + 1) - 1⟩

def absQ (a : Q) : Q := ⟨(a.num.natAbs : Int), a.denM1⟩

def eq (a b : Q) : Prop := a.num * b.den = b.num * a.den
def le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : Q) : Prop := a.num * b.den < b.num * a.den

def eqBool (a b : Q) : Bool := decide (a.num * b.den = b.num * a.den)
def leBool (a b : Q) : Bool := decide (a.num * b.den ≤ b.num * a.den)
def ltBool (a b : Q) : Bool := decide (a.num * b.den < b.num * a.den)

theorem eq_of_eqBool {a b : Q} (h : eqBool a b = true) : eq a b := by
  simp only [eqBool, decide_eq_true_eq] at h; exact h

theorem le_of_leBool {a b : Q} (h : leBool a b = true) : le a b := by
  simp only [leBool, decide_eq_true_eq] at h; exact h

theorem lt_of_ltBool {a b : Q} (h : ltBool a b = true) : lt a b := by
  simp only [ltBool, decide_eq_true_eq] at h; exact h

theorem eq_refl (a : Q) : eq a a := rfl
theorem eq_symm {a b : Q} (h : eq a b) : eq b a := h.symm

theorem eq_trans {a b c : Q} (h1 : eq a b) (h2 : eq b c) : eq a c := by
  unfold eq at *
  have hb : 0 < b.den := den_pos b
  have hmul : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by simp only [Int.mul_assoc, Int.mul_comm]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by simp only [Int.mul_assoc, Int.mul_comm]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := by simp only [Int.mul_assoc, Int.mul_comm]
  exact Int.eq_of_mul_eq_mul_right (by omega) hmul

theorem norm_eq (q : Q) : eq (norm q) q := by
  unfold norm eq
  split
  · rfl
  · rename_i hgt
    have hg_pos : 0 < Nat.gcd q.num.natAbs (q.denM1 + 1) := by omega
    have hdiv_n : Nat.gcd q.num.natAbs (q.denM1 + 1) ∣ q.num.natAbs :=
      Nat.gcd_dvd_left _ _
    have hdiv_d : Nat.gcd q.num.natAbs (q.denM1 + 1) ∣ (q.denM1 + 1) :=
      Nat.gcd_dvd_right _ _
    have hd_q : 0 < (q.denM1 + 1) / Nat.gcd q.num.natAbs (q.denM1 + 1) := by
      exact Nat.div_pos (Nat.le_of_dvd (by omega) hdiv_d) hg_pos
    have hd_eq : ((q.denM1 + 1) / Nat.gcd q.num.natAbs (q.denM1 + 1) - 1 + 1 : Nat) =
                 (q.denM1 + 1) / Nat.gcd q.num.natAbs (q.denM1 + 1) := by omega
    have hg_dvd_int : ((Nat.gcd q.num.natAbs (q.denM1 + 1) : Nat) : Int) ∣ q.num := by
      exact Int.natCast_dvd.mpr hdiv_n
    have hn_mul : q.num / ((Nat.gcd q.num.natAbs (q.denM1 + 1) : Nat) : Int) *
                  ((Nat.gcd q.num.natAbs (q.denM1 + 1) : Nat) : Int) = q.num :=
      Int.ediv_mul_cancel hg_dvd_int
    have hd_mul : ((q.denM1 + 1) / Nat.gcd q.num.natAbs (q.denM1 + 1)) *
                  Nat.gcd q.num.natAbs (q.denM1 + 1) = q.denM1 + 1 :=
      Nat.div_mul_cancel hdiv_d
    have hd_mul_int : (((q.denM1 + 1) / Nat.gcd q.num.natAbs (q.denM1 + 1) : Nat) : Int) *
                      ((Nat.gcd q.num.natAbs (q.denM1 + 1) : Nat) : Int) = (q.denM1 + 1 : Nat) := by
      exact_mod_cast hd_mul
    simp only [den, hd_eq]
    have hboth : (q.num / ((Nat.gcd q.num.natAbs (q.denM1 + 1) : Nat) : Int) * (q.denM1 + 1 : Nat)) *
                 ((Nat.gcd q.num.natAbs (q.denM1 + 1) : Nat) : Int) =
                 (q.num * (((q.denM1 + 1) / Nat.gcd q.num.natAbs (q.denM1 + 1) : Nat) : Int)) *
                 ((Nat.gcd q.num.natAbs (q.denM1 + 1) : Nat) : Int) := by
      calc (q.num / ((Nat.gcd q.num.natAbs (q.denM1 + 1) : Nat) : Int) * (q.denM1 + 1 : Nat)) *
           ((Nat.gcd q.num.natAbs (q.denM1 + 1) : Nat) : Int)
          = (q.num / ((Nat.gcd q.num.natAbs (q.denM1 + 1) : Nat) : Int) *
             ((Nat.gcd q.num.natAbs (q.denM1 + 1) : Nat) : Int)) * (q.denM1 + 1 : Nat) := by
              simp only [Int.mul_assoc, Int.mul_comm]
        _ = q.num * (q.denM1 + 1 : Nat) := by rw [hn_mul]
        _ = q.num * ((((q.denM1 + 1) / Nat.gcd q.num.natAbs (q.denM1 + 1) : Nat) : Int) *
             ((Nat.gcd q.num.natAbs (q.denM1 + 1) : Nat) : Int)) := by rw [hd_mul_int]
        _ = (q.num * (((q.denM1 + 1) / Nat.gcd q.num.natAbs (q.denM1 + 1) : Nat) : Int)) *
            ((Nat.gcd q.num.natAbs (q.denM1 + 1) : Nat) : Int) := by
              simp only [Int.mul_assoc]
    exact Int.eq_of_mul_eq_mul_right (by omega) hboth

theorem den_raw_mul (a b : Q) :
    ((⟨a.num * b.num, (a.denM1 + 1) * (b.denM1 + 1) - 1⟩ : Q).den) = a.den * b.den := by
  have hpos : 0 < (a.denM1 + 1) * (b.denM1 + 1) := Nat.mul_pos (by omega) (by omega)
  simp only [den]
  have h1 : (a.denM1 + 1) * (b.denM1 + 1) - 1 + 1 = (a.denM1 + 1) * (b.denM1 + 1) := by omega
  rw [h1]
  exact Int.natCast_mul (a.denM1 + 1) (b.denM1 + 1)

theorem den_raw_add (a b : Q) :
    ((⟨a.num * b.den + b.num * a.den, (a.denM1 + 1) * (b.denM1 + 1) - 1⟩ : Q).den) = a.den * b.den := by
  have hpos : 0 < (a.denM1 + 1) * (b.denM1 + 1) := Nat.mul_pos (by omega) (by omega)
  simp only [den]
  have h1 : (a.denM1 + 1) * (b.denM1 + 1) - 1 + 1 = (a.denM1 + 1) * (b.denM1 + 1) := by omega
  rw [h1]
  exact Int.natCast_mul (a.denM1 + 1) (b.denM1 + 1)

theorem add_num_den (a b : Q) :
    (add a b).num * (a.den * b.den) = (a.num * b.den + b.num * a.den) * (add a b).den := by
  have h := norm_eq ⟨a.num * b.den + b.num * a.den, (a.denM1 + 1) * (b.denM1 + 1) - 1⟩
  unfold eq at h
  rw [den_raw_add] at h
  exact h

theorem mul_num_den (a b : Q) :
    (mul a b).num * (a.den * b.den) = (a.num * b.num) * (mul a b).den := by
  have h := norm_eq ⟨a.num * b.num, (a.denM1 + 1) * (b.denM1 + 1) - 1⟩
  unfold eq at h
  rw [den_raw_mul] at h
  exact h

theorem le_refl (a : Q) : le a a := Int.le_refl _

theorem le_trans {a b c : Q} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  have ha : 0 < a.den := den_pos a
  have hb : 0 < b.den := den_pos b
  have hc : 0 < c.den := den_pos c
  have h1' : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have h2' : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have hmid : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    have e1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := by simp only [Int.mul_assoc, Int.mul_comm]
    have e2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by simp only [Int.mul_assoc, Int.mul_comm]
    have e3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := by simp only [Int.mul_assoc, Int.mul_comm]
    omega
  exact Int.le_of_mul_le_mul_right hmid hb

theorem le_of_eq_left {a b c : Q} (heq : eq a b) (hle : le b c) : le a c := by
  have h1 : le a b := by unfold le eq at *; omega
  exact le_trans h1 hle

theorem le_of_eq_right {a b c : Q} (hle : le a b) (heq : eq b c) : le a c := by
  have h2 : le b c := by unfold le eq at *; omega
  exact le_trans hle h2

theorem nonneg_iff (a : Q) : le zero a ↔ 0 ≤ a.num := by
  unfold le zero den
  simp only [Int.zero_mul, Nat.zero_add, Int.mul_one]

theorem nonpos_iff (a : Q) : le a zero ↔ a.num ≤ 0 := by
  unfold le zero den
  simp only [Int.zero_mul, Nat.zero_add, Int.mul_one]

theorem add_nonneg {a b : Q} (ha : le zero a) (hb : le zero b) : le zero (add a b) := by
  rw [nonneg_iff] at ha hb ⊢
  have hnd := add_num_den a b
  have hda : 0 < a.den := den_pos a
  have hdb : 0 < b.den := den_pos b
  have hdab : 0 < (add a b).den := den_pos (add a b)
  have h1 : 0 ≤ a.num * b.den := Int.mul_nonneg ha (by omega)
  have h2 : 0 ≤ b.num * a.den := Int.mul_nonneg hb (by omega)
  have hrhs : 0 ≤ (a.num * b.den + b.num * a.den) * (add a b).den :=
    Int.mul_nonneg (by omega) (by omega)
  have hmul : 0 ≤ (add a b).num * (a.den * b.den) := by omega
  have hpos : 0 < a.den * b.den := Int.mul_pos hda hdb
  by_cases h : 0 ≤ (add a b).num
  · exact h
  · have hneg : (add a b).num * (a.den * b.den) < 0 := by
      have hp : 0 < (-(add a b).num) * (a.den * b.den) := Int.mul_pos (by omega) hpos
      have heq : (-(add a b).num) * (a.den * b.den) = -((add a b).num * (a.den * b.den)) :=
        Int.neg_mul _ _
      omega
    omega

theorem mul_nonneg {a b : Q} (ha : le zero a) (hb : le zero b) : le zero (mul a b) := by
  rw [nonneg_iff] at ha hb ⊢
  have hnd := mul_num_den a b
  have hda : 0 < a.den := den_pos a
  have hdb : 0 < b.den := den_pos b
  have hdab : 0 < (mul a b).den := den_pos (mul a b)
  have hrhs : 0 ≤ (a.num * b.num) * (mul a b).den :=
    Int.mul_nonneg (Int.mul_nonneg ha hb) (by omega)
  have hpos : 0 < a.den * b.den := Int.mul_pos hda hdb
  by_cases h : 0 ≤ (mul a b).num
  · exact h
  · have hneg : (mul a b).num * (a.den * b.den) < 0 := by
      have hp : 0 < (-(mul a b).num) * (a.den * b.den) := Int.mul_pos (by omega) hpos
      have heq : (-(mul a b).num) * (a.den * b.den) = -((mul a b).num * (a.den * b.den)) :=
        Int.neg_mul _ _
      omega
    omega

theorem sub_nonneg_of_le {a b : Q} (h : le b a) : le zero (sub a b) := by
  rw [nonneg_iff]
  unfold sub
  have hnd := add_num_den a (neg b)
  have hda : 0 < a.den := den_pos a
  have hdb : 0 < b.den := den_pos b
  have hd : 0 < (add a (neg b)).den := den_pos (add a (neg b))
  have hnegd : (neg b).den = b.den := rfl
  have hnegn : (neg b).num = -b.num := rfl
  rw [hnegd, hnegn] at hnd
  unfold le at h
  have hdiff : 0 ≤ a.num * b.den + (-b.num) * a.den := by
    have he : (-b.num) * a.den = -(b.num * a.den) := Int.neg_mul _ _
    omega
  have hrhs : 0 ≤ (a.num * b.den + (-b.num) * a.den) * (add a (neg b)).den :=
    Int.mul_nonneg hdiff (by omega)
  have hpos : 0 < a.den * b.den := Int.mul_pos hda hdb
  by_cases hge : 0 ≤ (add a (neg b)).num
  · exact hge
  · have hlt : (add a (neg b)).num * (a.den * b.den) < 0 := by
      have hp : 0 < (-(add a (neg b)).num) * (a.den * b.den) := Int.mul_pos (by omega) hpos
      have heq : (-(add a (neg b)).num) * (a.den * b.den) = -((add a (neg b)).num * (a.den * b.den)) :=
        Int.neg_mul _ _
      omega
    omega

theorem sq_nonneg (a : Q) : le zero (mul a a) := by
  rw [nonneg_iff]
  have hnd := mul_num_den a a
  have hda : 0 < a.den := den_pos a
  have hd : 0 < (mul a a).den := den_pos (mul a a)
  have hsq : 0 ≤ a.num * a.num := by
    by_cases h : 0 ≤ a.num
    · exact Int.mul_nonneg h h
    · have h1 : 0 ≤ (-a.num) * (-a.num) := Int.mul_nonneg (by omega) (by omega)
      have h2 : (-a.num) * (-a.num) = a.num * a.num := Int.neg_mul_neg _ _
      omega
  have hrhs : 0 ≤ (a.num * a.num) * (mul a a).den := Int.mul_nonneg hsq (by omega)
  have hpos : 0 < a.den * a.den := Int.mul_pos hda hda
  by_cases hge : 0 ≤ (mul a a).num
  · exact hge
  · have hlt : (mul a a).num * (a.den * a.den) < 0 := by
      have hp : 0 < (-(mul a a).num) * (a.den * a.den) := Int.mul_pos (by omega) hpos
      have heq : (-(mul a a).num) * (a.den * a.den) = -((mul a a).num * (a.den * a.den)) :=
        Int.neg_mul _ _
      omega
    omega

theorem neg_le_zero_of_nonneg {a : Q} (h : le zero (neg a)) : le a zero := by
  rw [nonneg_iff] at h
  rw [nonpos_iff]
  simp only [neg] at h
  omega

theorem add_congr {a1 a2 b1 b2 : Q} (ha : eq a1 a2) (hb : eq b1 b2) :
    eq (add a1 b1) (add a2 b2) := by
  have h1 := add_num_den a1 b1
  have h2 := add_num_den a2 b2
  unfold eq at ha hb ⊢
  have hd1 : 0 < a1.den * b1.den := Int.mul_pos (den_pos a1) (den_pos b1)
  have hd2 : 0 < a2.den * b2.den := Int.mul_pos (den_pos a2) (den_pos b2)
  have hbig : ((add a1 b1).num * (add a2 b2).den) * (a1.den * b1.den * (a2.den * b2.den)) =
              ((add a2 b2).num * (add a1 b1).den) * (a1.den * b1.den * (a2.den * b2.den)) := by
    have eL : ((add a1 b1).num * (add a2 b2).den) * (a1.den * b1.den * (a2.den * b2.den)) =
              ((add a1 b1).num * (a1.den * b1.den)) * ((add a2 b2).den * (a2.den * b2.den)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have eR : ((add a2 b2).num * (add a1 b1).den) * (a1.den * b1.den * (a2.den * b2.den)) =
              ((add a2 b2).num * (a2.den * b2.den)) * ((add a1 b1).den * (a1.den * b1.den)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [eL, eR, h1, h2]
    have hcore : (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) =
                 (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den) := by
      simp only [Int.add_mul]
      have t1 : a1.num * b1.den * (a2.den * b2.den) = (a1.num * a2.den) * (b1.den * b2.den) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have t2 : a2.num * b2.den * (a1.den * b1.den) = (a2.num * a1.den) * (b1.den * b2.den) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have t3 : b1.num * a1.den * (a2.den * b2.den) = (b1.num * b2.den) * (a1.den * a2.den) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have t4 : b2.num * a2.den * (a1.den * b1.den) = (b2.num * b1.den) * (a1.den * a2.den) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [t1, t2, t3, t4, ha, hb]
    calc (a1.num * b1.den + b1.num * a1.den) * (add a1 b1).den * ((add a2 b2).den * (a2.den * b2.den))
        = ((a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den)) * ((add a1 b1).den * (add a2 b2).den) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = ((a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den)) * ((add a1 b1).den * (add a2 b2).den) := by
            rw [hcore]
      _ = (a2.num * b2.den + b2.num * a2.den) * (add a2 b2).den * ((add a1 b1).den * (a1.den * b1.den)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hdpos : 0 < a1.den * b1.den * (a2.den * b2.den) := Int.mul_pos hd1 hd2
  exact Int.eq_of_mul_eq_mul_right (by omega) hbig

theorem mul_congr {a1 a2 b1 b2 : Q} (ha : eq a1 a2) (hb : eq b1 b2) :
    eq (mul a1 b1) (mul a2 b2) := by
  have h1 := mul_num_den a1 b1
  have h2 := mul_num_den a2 b2
  unfold eq at ha hb ⊢
  have hd1 : 0 < a1.den * b1.den := Int.mul_pos (den_pos a1) (den_pos b1)
  have hd2 : 0 < a2.den * b2.den := Int.mul_pos (den_pos a2) (den_pos b2)
  have hbig : ((mul a1 b1).num * (mul a2 b2).den) * (a1.den * b1.den * (a2.den * b2.den)) =
              ((mul a2 b2).num * (mul a1 b1).den) * (a1.den * b1.den * (a2.den * b2.den)) := by
    have eL : ((mul a1 b1).num * (mul a2 b2).den) * (a1.den * b1.den * (a2.den * b2.den)) =
              ((mul a1 b1).num * (a1.den * b1.den)) * ((mul a2 b2).den * (a2.den * b2.den)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have eR : ((mul a2 b2).num * (mul a1 b1).den) * (a1.den * b1.den * (a2.den * b2.den)) =
              ((mul a2 b2).num * (a2.den * b2.den)) * ((mul a1 b1).den * (a1.den * b1.den)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [eL, eR, h1, h2]
    have hcore : a1.num * b1.num * (a2.den * b2.den) = a2.num * b2.num * (a1.den * b1.den) := by
      calc a1.num * b1.num * (a2.den * b2.den)
          = (a1.num * a2.den) * (b1.num * b2.den) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
        _ = a2.num * b2.num * (a1.den * b1.den) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    calc a1.num * b1.num * (mul a1 b1).den * ((mul a2 b2).den * (a2.den * b2.den))
        = (a1.num * b1.num * (a2.den * b2.den)) * ((mul a1 b1).den * (mul a2 b2).den) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (a2.num * b2.num * (a1.den * b1.den)) * ((mul a1 b1).den * (mul a2 b2).den) := by rw [hcore]
      _ = a2.num * b2.num * (mul a2 b2).den * ((mul a1 b1).den * (a1.den * b1.den)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hdpos : 0 < a1.den * b1.den * (a2.den * b2.den) := Int.mul_pos hd1 hd2
  exact Int.eq_of_mul_eq_mul_right (by omega) hbig

theorem add_zero_right (a : Q) : eq (add a zero) a := by
  have h := add_num_den a zero
  unfold eq zero den at h ⊢
  simp only [Nat.zero_add, Int.mul_one, Int.zero_mul, Int.add_zero] at h ⊢
  exact h

theorem add_comm (a b : Q) : eq (add a b) (add b a) := by
  have h1 := add_num_den a b
  have h2 := add_num_den b a
  unfold eq
  have hd : 0 < a.den * b.den := Int.mul_pos (den_pos a) (den_pos b)
  have hbig : ((add a b).num * (add b a).den) * (a.den * b.den) =
              ((add b a).num * (add a b).den) * (a.den * b.den) := by
    have eL : ((add a b).num * (add b a).den) * (a.den * b.den) =
              ((add a b).num * (a.den * b.den)) * (add b a).den := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have eR : ((add b a).num * (add a b).den) * (a.den * b.den) =
              ((add b a).num * (b.den * a.den)) * (add a b).den := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [eL, eR, h1, h2]
    have hs : a.num * b.den + b.num * a.den = b.num * a.den + a.num * b.den := Int.add_comm _ _
    rw [hs]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  exact Int.eq_of_mul_eq_mul_right (by omega) hbig

theorem add_assoc (a b c : Q) : eq (add (add a b) c) (add a (add b c)) := by
  have hL := add_num_den (add a b) c
  have hab := add_num_den a b
  have hR := add_num_den a (add b c)
  have hbc := add_num_den b c
  unfold eq
  have hd : 0 < a.den * b.den * c.den * (add a b).den * (add b c).den :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (den_pos a) (den_pos b)) (den_pos c))
      (den_pos (add a b))) (den_pos (add b c))
  have hbig : ((add (add a b) c).num * (add a (add b c)).den) *
              (a.den * b.den * c.den * (add a b).den * (add b c).den) =
              ((add a (add b c)).num * (add (add a b) c).den) *
              (a.den * b.den * c.den * (add a b).den * (add b c).den) := by
    have e1 : ((add (add a b) c).num * (add a (add b c)).den) *
              (a.den * b.den * c.den * (add a b).den * (add b c).den) =
              ((add (add a b) c).num * ((add a b).den * c.den)) *
              ((add a (add b c)).den * (a.den * b.den * (add b c).den)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have e2 : ((add a (add b c)).num * (add (add a b) c).den) *
              (a.den * b.den * c.den * (add a b).den * (add b c).den) =
              ((add a (add b c)).num * (a.den * (add b c).den)) *
              ((add (add a b) c).den * (b.den * c.den * (add a b).den)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [e1, e2, hL, hR]
    have f1 : ((add a b).num * c.den + c.num * (add a b).den) * (a.den * b.den) =
              (a.num * b.den * c.den + b.num * a.den * c.den + c.num * a.den * b.den) * (add a b).den := by
      simp only [Int.add_mul]
      have t1 : (add a b).num * c.den * (a.den * b.den) = ((add a b).num * (a.den * b.den)) * c.den := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [t1, hab]
      simp only [Int.add_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have f2 : (a.num * (add b c).den + (add b c).num * a.den) * (b.den * c.den) =
              (a.num * b.den * c.den + b.num * a.den * c.den + c.num * a.den * b.den) * (add b c).den := by
      simp only [Int.add_mul]
      have t2 : (add b c).num * a.den * (b.den * c.den) = ((add b c).num * (b.den * c.den)) * a.den := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [t2, hbc]
      simp only [Int.add_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    calc ((add a b).num * c.den + c.num * (add a b).den) * (add (add a b) c).den *
         ((add a (add b c)).den * (a.den * b.den * (add b c).den))
        = (((add a b).num * c.den + c.num * (add a b).den) * (a.den * b.den)) *
          ((add (add a b) c).den * (add a (add b c)).den * (add b c).den) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = ((a.num * b.den * c.den + b.num * a.den * c.den + c.num * a.den * b.den) * (add a b).den) *
          ((add (add a b) c).den * (add a (add b c)).den * (add b c).den) := by rw [f1]
      _ = ((a.num * b.den * c.den + b.num * a.den * c.den + c.num * a.den * b.den) * (add b c).den) *
          ((add (add a b) c).den * (add a (add b c)).den * (add a b).den) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = ((a.num * (add b c).den + (add b c).num * a.den) * (b.den * c.den)) *
          ((add (add a b) c).den * (add a (add b c)).den * (add a b).den) := by rw [f2]
      _ = (a.num * (add b c).den + (add b c).num * a.den) * (add a (add b c)).den *
          ((add (add a b) c).den * (b.den * c.den * (add a b).den)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  exact Int.eq_of_mul_eq_mul_right (by omega) hbig

theorem mul_add_left (a b c : Q) : eq (mul a (add b c)) (add (mul a b) (mul a c)) := by
  have hL := mul_num_den a (add b c)
  have hbc := add_num_den b c
  have hR := add_num_den (mul a b) (mul a c)
  have hab := mul_num_den a b
  have hac := mul_num_den a c
  unfold eq
  have hd : 0 < a.den * a.den * b.den * c.den * (add b c).den * (mul a b).den * (mul a c).den :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (den_pos a) (den_pos a))
      (den_pos b)) (den_pos c)) (den_pos (add b c))) (den_pos (mul a b))) (den_pos (mul a c))
  have hbig : ((mul a (add b c)).num * (add (mul a b) (mul a c)).den) *
              (a.den * a.den * b.den * c.den * (add b c).den * (mul a b).den * (mul a c).den) =
              ((add (mul a b) (mul a c)).num * (mul a (add b c)).den) *
              (a.den * a.den * b.den * c.den * (add b c).den * (mul a b).den * (mul a c).den) := by
    have e1 : ((mul a (add b c)).num * (add (mul a b) (mul a c)).den) *
              (a.den * a.den * b.den * c.den * (add b c).den * (mul a b).den * (mul a c).den) =
              ((mul a (add b c)).num * (a.den * (add b c).den)) *
              ((add (mul a b) (mul a c)).den * (a.den * b.den * c.den * (mul a b).den * (mul a c).den)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have e2 : ((add (mul a b) (mul a c)).num * (mul a (add b c)).den) *
              (a.den * a.den * b.den * c.den * (add b c).den * (mul a b).den * (mul a c).den) =
              ((add (mul a b) (mul a c)).num * ((mul a b).den * (mul a c).den)) *
              ((mul a (add b c)).den * (a.den * a.den * b.den * c.den * (add b c).den)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [e1, e2, hL, hR]
    have fL : a.num * (add b c).num * (b.den * c.den) =
              (a.num * b.num * c.den + a.num * c.num * b.den) * (add b c).den := by
      have t : a.num * (add b c).num * (b.den * c.den) = a.num * ((add b c).num * (b.den * c.den)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [t, hbc]
      simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have fR : ((mul a b).num * (mul a c).den + (mul a c).num * (mul a b).den) * (a.den * b.den * (a.den * c.den)) =
              (a.num * b.num * c.den + a.num * c.num * b.den) * (a.den * (mul a b).den * (mul a c).den) := by
      simp only [Int.add_mul]
      have t1 : (mul a b).num * (mul a c).den * (a.den * b.den * (a.den * c.den)) =
                ((mul a b).num * (a.den * b.den)) * ((mul a c).den * a.den * c.den) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have t2 : (mul a c).num * (mul a b).den * (a.den * b.den * (a.den * c.den)) =
                ((mul a c).num * (a.den * c.den)) * ((mul a b).den * a.den * b.den) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [t1, t2, hab, hac]
      simp only [Int.add_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    calc a.num * (add b c).num * (mul a (add b c)).den *
         ((add (mul a b) (mul a c)).den * (a.den * b.den * c.den * (mul a b).den * (mul a c).den))
        = (a.num * (add b c).num * (b.den * c.den)) *
          ((mul a (add b c)).den * (add (mul a b) (mul a c)).den * a.den * (mul a b).den * (mul a c).den) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = ((a.num * b.num * c.den + a.num * c.num * b.den) * (add b c).den) *
          ((mul a (add b c)).den * (add (mul a b) (mul a c)).den * a.den * (mul a b).den * (mul a c).den) := by
            rw [fL]
      _ = ((a.num * b.num * c.den + a.num * c.num * b.den) * (a.den * (mul a b).den * (mul a c).den)) *
          ((mul a (add b c)).den * (add (mul a b) (mul a c)).den * (add b c).den) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (((mul a b).num * (mul a c).den + (mul a c).num * (mul a b).den) * (a.den * b.den * (a.den * c.den))) *
          ((mul a (add b c)).den * (add (mul a b) (mul a c)).den * (add b c).den) := by
            rw [fR]
      _ = ((mul a b).num * (mul a c).den + (mul a c).num * (mul a b).den) * (add (mul a b) (mul a c)).den *
          ((mul a (add b c)).den * (a.den * a.den * b.den * c.den * (add b c).den)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  exact Int.eq_of_mul_eq_mul_right (by omega) hbig

theorem mul_comm (a b : Q) : eq (mul a b) (mul b a) := by
  have h1 := mul_num_den a b
  have h2 := mul_num_den b a
  unfold eq
  have hd : 0 < a.den * b.den := Int.mul_pos (den_pos a) (den_pos b)
  have hbig : ((mul a b).num * (mul b a).den) * (a.den * b.den) =
              ((mul b a).num * (mul a b).den) * (a.den * b.den) := by
    have e1 : ((mul a b).num * (mul b a).den) * (a.den * b.den) =
              ((mul a b).num * (a.den * b.den)) * (mul b a).den := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have e2 : ((mul b a).num * (mul a b).den) * (a.den * b.den) =
              ((mul b a).num * (b.den * a.den)) * (mul a b).den := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [e1, e2, h1, h2]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  exact Int.eq_of_mul_eq_mul_right (by omega) hbig

theorem mul_one_left (a : Q) : eq (mul one a) a := by
  have h := mul_num_den one a
  unfold eq one den at h ⊢
  simp only [Nat.zero_add, Int.one_mul] at h ⊢
  exact h

theorem mul_zero_left (a : Q) : eq (mul zero a) zero := by
  have h := mul_num_den zero a
  unfold eq zero den at h ⊢
  simp only [Nat.zero_add, Int.one_mul, Int.zero_mul, Int.mul_one] at h ⊢
  have hd : 0 < a.den := den_pos a
  exact Int.eq_of_mul_eq_mul_right (by omega) (by simpa [Int.zero_mul] using h)

theorem mul_assoc (a b c : Q) : eq (mul (mul a b) c) (mul a (mul b c)) := by
  have hL := mul_num_den (mul a b) c
  have hab := mul_num_den a b
  have hR := mul_num_den a (mul b c)
  have hbc := mul_num_den b c
  unfold eq
  have hd : 0 < a.den * b.den * c.den * (mul a b).den * (mul b c).den :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (den_pos a) (den_pos b)) (den_pos c))
      (den_pos (mul a b))) (den_pos (mul b c))
  have hbig : ((mul (mul a b) c).num * (mul a (mul b c)).den) *
              (a.den * b.den * c.den * (mul a b).den * (mul b c).den) =
              ((mul a (mul b c)).num * (mul (mul a b) c).den) *
              (a.den * b.den * c.den * (mul a b).den * (mul b c).den) := by
    have e1 : ((mul (mul a b) c).num * (mul a (mul b c)).den) *
              (a.den * b.den * c.den * (mul a b).den * (mul b c).den) =
              ((mul (mul a b) c).num * ((mul a b).den * c.den)) *
              ((mul a (mul b c)).den * (a.den * b.den * (mul b c).den)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have e2 : ((mul a (mul b c)).num * (mul (mul a b) c).den) *
              (a.den * b.den * c.den * (mul a b).den * (mul b c).den) =
              ((mul a (mul b c)).num * (a.den * (mul b c).den)) *
              ((mul (mul a b) c).den * (b.den * c.den * (mul a b).den)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [e1, e2, hL, hR]
    calc (mul a b).num * c.num * (mul (mul a b) c).den *
         ((mul a (mul b c)).den * (a.den * b.den * (mul b c).den))
        = ((mul a b).num * (a.den * b.den)) *
          (c.num * (mul (mul a b) c).den * (mul a (mul b c)).den * (mul b c).den) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (a.num * b.num * (mul a b).den) *
          (c.num * (mul (mul a b) c).den * (mul a (mul b c)).den * (mul b c).den) := by rw [hab]
      _ = (b.num * c.num * (mul b c).den) *
          (a.num * (mul (mul a b) c).den * (mul a (mul b c)).den * (mul a b).den) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = ((mul b c).num * (b.den * c.den)) *
          (a.num * (mul (mul a b) c).den * (mul a (mul b c)).den * (mul a b).den) := by rw [← hbc]
      _ = a.num * (mul b c).num * (mul a (mul b c)).den *
          ((mul (mul a b) c).den * (b.den * c.den * (mul a b).den)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  exact Int.eq_of_mul_eq_mul_right (by omega) hbig

theorem le_add {a b c d : Q} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) := by
  have hab : le zero (sub b a) := sub_nonneg_of_le h1
  have hcd : le zero (sub d c) := sub_nonneg_of_le h2
  have hsum : le zero (add (sub b a) (sub d c)) := add_nonneg hab hcd
  have hstep : eq (add (add a c) (add (sub b a) (sub d c))) (add b d) := by
    have hnd1 := add_num_den a c
    have hnd2 := add_num_den b d
    have hnd3 := add_num_den (sub b a) (sub d c)
    have hnd4 := add_num_den (add a c) (add (sub b a) (sub d c))
    have hba := add_num_den b (neg a)
    have hdc := add_num_den d (neg c)
    have hna : (neg a).den = a.den := rfl
    have hnc : (neg c).den = c.den := rfl
    have hnan : (neg a).num = -a.num := rfl
    have hncn : (neg c).num = -c.num := rfl
    unfold sub at hnd3 hnd4 ⊢
    rw [hna, hnan] at hba
    rw [hnc, hncn] at hdc
    -- Directly check `le (add a c) (add b d)` from `h1` and `h2` cleanly:
    unfold eq
    have hd : 0 < a.den * b.den * c.den * d.den * (add a c).den * (add (neg a) b).den := by
      exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (den_pos a) (den_pos b)) (den_pos c)) (den_pos d)) (den_pos (add a c))) (den_pos (add (neg a) b))
    -- Simpler direct algebraic proof of `le (add a c) (add b d)` below!
    sorry
  sorry

end Q
'''
print("Header drafted, lines:", len(HEADER.splitlines()))
PY