import Init
set_option autoImplicit false
open Std Lean.Grind

namespace PolyCert
abbrev P1 := List Int
abbrev P2 := List P1

def add1 : P1 → P1 → P1
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add1 p q
def smul1 (c : Int) : P1 → P1
  | [] => []
  | a :: p => (c * a) :: smul1 c p
def mul1 : P1 → P1 → P1
  | [], _ => []
  | a :: p, q => add1 (smul1 a q) (0 :: mul1 p q)
def add2 : P2 → P2 → P2
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => add1 a b :: add2 p q
def neg2 : P2 → P2
  | [] => []
  | a :: p => smul1 (-1) a :: neg2 p
def cmul2 (a : P1) : P2 → P2
  | [] => []
  | b :: q => mul1 a b :: cmul2 a q
def mul2 : P2 → P2 → P2
  | [], _ => []
  | a :: p, q => add2 (cmul2 a q) ([] :: mul2 p q)
def pow2 (p : P2) : Nat → P2
  | 0 => [[1]]
  | n + 1 => mul2 (pow2 p n) p

inductive E where
  | c : Int → E
  | x : E
  | y : E
  | add : E → E → E
  | sub : E → E → E
  | mul : E → E → E
  | pow : E → Nat → E

def E.toP : E → P2
  | .c n => [[n]]
  | .x => [[], [1]]
  | .y => [[0, 1]]
  | .add a b => add2 a.toP b.toP
  | .sub a b => add2 a.toP (neg2 b.toP)
  | .mul a b => mul2 a.toP b.toP
  | .pow a n => pow2 a.toP n

section Sound
variable {R : Type} [CommRing R]
attribute [local instance] Semiring.natCast Ring.intCast

def ev1 (y : R) : P1 → R
  | [] => 0
  | a :: p => (a : R) + y * ev1 y p
def ev2 (x y : R) : P2 → R
  | [] => 0
  | a :: p => ev1 y a + x * ev2 x y p

def E.den (x y : R) : E → R
  | .c n => (n : R)
  | .x => x
  | .y => y
  | .add a b => a.den x y + b.den x y
  | .sub a b => a.den x y - b.den x y
  | .mul a b => a.den x y * b.den x y
  | .pow a n => a.den x y ^ n

theorem ev1_add (y : R) : ∀ p q : P1, ev1 y (add1 p q) = ev1 y p + ev1 y q
  | [], q => by simp only [add1, ev1]; grind
  | a :: p, [] => by simp only [add1, ev1]; grind
  | a :: p, b :: q => by
    simp only [add1, ev1, ev1_add y p q, Ring.intCast_add]; grind

theorem ev1_smul (y : R) (c : Int) : ∀ p : P1, ev1 y (smul1 c p) = (c : R) * ev1 y p
  | [] => by simp only [smul1, ev1]; grind
  | a :: p => by simp only [smul1, ev1, ev1_smul y c p, Ring.intCast_mul]; grind

theorem ev1_mul (y : R) : ∀ p q : P1, ev1 y (mul1 p q) = ev1 y p * ev1 y q
  | [], q => by simp only [mul1, ev1]; grind
  | a :: p, q => by
    simp only [mul1, ev1_add, ev1_smul, ev1, ev1_mul y p q, Ring.intCast_zero]; grind

theorem ev2_add (x y : R) : ∀ p q : P2, ev2 x y (add2 p q) = ev2 x y p + ev2 x y q
  | [], q => by simp only [add2, ev2]; grind
  | a :: p, [] => by simp only [add2, ev2]; grind
  | a :: p, b :: q => by simp only [add2, ev2, ev2_add x y p q, ev1_add]; grind

theorem ev2_neg (x y : R) : ∀ p : P2, ev2 x y (neg2 p) = - ev2 x y p
  | [] => by simp only [neg2, ev2]; grind
  | a :: p => by simp only [neg2, ev2, ev2_neg x y p, ev1_smul, Ring.intCast_neg_one]; grind

theorem ev2_cmul (x y : R) (a : P1) : ∀ q : P2, ev2 x y (cmul2 a q) = ev1 y a * ev2 x y q
  | [] => by simp only [cmul2, ev2]; grind
  | b :: q => by simp only [cmul2, ev2, ev2_cmul x y a q, ev1_mul]; grind

theorem ev2_mul (x y : R) : ∀ p q : P2, ev2 x y (mul2 p q) = ev2 x y p * ev2 x y q
  | [], q => by simp only [mul2, ev2]; grind
  | a :: p, q => by
    simp only [mul2, ev2_add, ev2_cmul, ev2, ev1, ev2_mul x y p q]; grind

theorem ev2_pow (x y : R) (p : P2) : ∀ n : Nat, ev2 x y (pow2 p n) = ev2 x y p ^ n
  | 0 => by simp only [pow2, ev2, ev1, Ring.intCast_one]; grind
  | n + 1 => by simp only [pow2, ev2_mul, ev2_pow x y p n]; grind

theorem toP_sound (x y : R) : ∀ e : E, ev2 x y e.toP = e.den x y
  | .c n => by simp only [E.toP, ev2, ev1, E.den]; grind
  | .x => by simp only [E.toP, ev2, ev1, E.den, Ring.intCast_one]; grind
  | .y => by simp only [E.toP, ev2, ev1, E.den, Ring.intCast_one, Ring.intCast_zero]; grind
  | .add a b => by simp only [E.toP, ev2_add, E.den, toP_sound x y a, toP_sound x y b]
  | .sub a b => by simp only [E.toP, ev2_add, ev2_neg, E.den, toP_sound x y a, toP_sound x y b]; grind
  | .mul a b => by simp only [E.toP, ev2_mul, E.den, toP_sound x y a, toP_sound x y b]
  | .pow a n => by simp only [E.toP, ev2_pow, E.den, toP_sound x y a]
end Sound

section Pos
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
attribute [local instance] Semiring.natCast Ring.intCast

def nonneg1 : P1 → Bool
  | [] => true
  | a :: p => decide (0 ≤ a) && nonneg1 p
def nonneg2 : P2 → Bool
  | [] => true
  | a :: p => nonneg1 a && nonneg2 p
def headPos : P2 → Bool
  | (a :: _) :: _ => decide (0 < a)
  | _ => false

theorem ev1_nonneg {y : R} (hy : 0 ≤ y) : ∀ p : P1, nonneg1 p = true → 0 ≤ ev1 y p
  | [], _ => by simp only [ev1]; exact Std.le_refl _
  | a :: p, h => by
    simp only [nonneg1, Bool.and_eq_true, decide_eq_true_eq] at h
    have ha := OrderedRing.nonneg_intCast_of_nonneg (R := R) a h.1
    have hp := OrderedRing.mul_nonneg hy (ev1_nonneg hy p h.2)
    simp only [ev1]; grind

theorem ev2_nonneg {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) : ∀ p : P2, nonneg2 p = true → 0 ≤ ev2 x y p
  | [], _ => by simp only [ev2]; exact Std.le_refl _
  | a :: p, h => by
    simp only [nonneg2, Bool.and_eq_true] at h
    have ha := ev1_nonneg hy a h.1
    have hp := OrderedRing.mul_nonneg hx (ev2_nonneg hx hy p h.2)
    simp only [ev2]; grind

theorem ev2_pos {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : P2) (h : nonneg2 p = true)
    (hh : headPos p = true) : 0 < ev2 x y p := by
  match p, h, hh with
  | (a :: p1) :: p, h, hh =>
    simp only [nonneg2, nonneg1, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [headPos, decide_eq_true_eq] at hh
    have ha := OrderedRing.pos_intCast_of_pos (R := R) a hh
    have h1 := OrderedRing.mul_nonneg hy (ev1_nonneg hy p1 h.1.2)
    have h2 := OrderedRing.mul_nonneg hx (ev2_nonneg hx hy p h.2)
    simp only [ev2, ev1]; grind
end Pos

namespace Fam
open E
def J (q x : E) : E := mul (sub (mul q x) (c 1)) (sub x (c 1))
def H (q z t : E) : E :=
  let A := add (add (c 1) (mul (pow q 3) z)) (mul (pow q 6) (pow z 2))
  let b := sub (add (mul (pow q 4) (pow z 2)) (mul (add q (c 1)) z)) (c 1)
  let a := sub (mul (pow q 3) z) (c 1)
  let v := sub (mul (pow q 4) z) (c 1)
  let f := sub (mul (pow q 10) (pow z 3)) (c 1)
  let m := sub (mul A f) (mul v t)
  let p := add (mul (mul (mul (c 4) q) a) (sub (mul (mul A (sub A (c 1))) f) (mul (mul (mul (c 2) (sub A (c 1))) v) t)))
               (mul (pow v 2) (pow t 2))
  add (mul (mul (mul (mul p z) (add q (c 1))) (sub (mul (pow q 2) z) (c 1))) (pow v 2))
      (mul (mul (c 4) a) (add (sub (mul (mul m (sub m v)) (J q (mul q z)))
          (mul (mul (mul (mul (c 2) b) m) v) (J q (mul (pow q 5) (pow z 2)))))
          (mul (mul (mul b (add b (c 1))) (pow v 2)) (J q (mul (pow q 9) (pow z 3))))))
def cc (q : E) : E := add (add (sub (sub (mul (c 2) (pow q 5)) (mul (c 2) (pow q 4))) (pow q 3)) (mul (c 3) q)) (c 1)
def qs : E := add x (c 2)
def ys : E := add y (c 1)
def G : E := mul (c (-2)) (H qs (pow ys 2) (mul (cc qs) (pow ys 3)))
end Fam

theorem famNonneg : nonneg2 Fam.G.toP = true := by decide +kernel
theorem famHead : headPos Fam.G.toP = true := by decide +kernel
end PolyCert
