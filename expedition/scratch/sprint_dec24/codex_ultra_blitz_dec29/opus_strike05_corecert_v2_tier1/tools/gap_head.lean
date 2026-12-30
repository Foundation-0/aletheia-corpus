import Init
set_option autoImplicit false
open Std Lean.Grind

/-!
# K-11a · Exact gap-row verifier (META-01 subspace family, inequality (4))

Bivariate integer polynomials are lists of rows (`P2 = List (List Int)`, outer index = power
of `x`, inner index = power of `y`). The META-01 family polynomial
`G(q, y) = -2 H(q, y², c(q) y³)` is recomputed by a 110-step straight-line program whose every
step `norm2 (op Lᵢ Lⱼ) = Lₖ` is re-executed by the Lean kernel (`decide +kernel`) on literal
data. Soundness of each primitive (`ev2_add/sub/mul/norm/spread/shiftx/shifty`) is proved once
for every commutative ring, so the chain yields `G(q, y) = Σ gap[i][j] (q-2)^i (y-1)^j` with
the 532 META-01 gap coefficients, all strictly positive, hence `G > 0` on `q ≥ 2, y ≥ 1` in
every ordered commutative ring.
-/
namespace CoreCertV2.GapRows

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
def sub2 (p q : P2) : P2 := add2 p (neg2 q)

/-- Drop trailing zero coefficients / empty rows. -/
def cons1 (a : Int) : P1 → P1
  | [] => if a = 0 then [] else [a]
  | b :: r => a :: b :: r
def norm1 : P1 → P1
  | [] => []
  | a :: p => cons1 a (norm1 p)
def cons2 : P1 → P2 → P2
  | [], [] => []
  | b :: s, [] => [b :: s]
  | r, t :: p => r :: t :: p
def norm2 : P2 → P2
  | [] => []
  | r :: p => cons2 (norm1 r) (norm2 p)

/-- `z ↦ y²` on the inner variable, then multiply by `y^e`. -/
def spread1 : P1 → P1
  | [] => []
  | a :: p => a :: 0 :: spread1 p
def spread2 (e : Nat) : P2 → P2
  | [] => []
  | r :: p => (List.replicate e 0 ++ spread1 r) :: spread2 e p
/-- Taylor shifts `x ↦ x + a` and `y ↦ y + a` (Horner). -/
def shiftx (a : Int) : P2 → P2
  | [] => []
  | r :: p => add2 [r] (mul2 [[a], [1]] (shiftx a p))
def shift1 (a : Int) : P1 → P1
  | [] => []
  | c :: p => add1 [c] (mul1 [a, 1] (shift1 a p))
def shifty (a : Int) : P2 → P2
  | [] => []
  | r :: p => shift1 a r :: shifty a p

def nonneg1 : P1 → Bool
  | [] => true
  | a :: p => decide (0 ≤ a) && nonneg1 p
def nonneg2 : P2 → Bool
  | [] => true
  | a :: p => nonneg1 a && nonneg2 p
def allPos1 : P1 → Bool
  | [] => true
  | a :: p => decide (0 < a) && allPos1 p
def allPos2 : P2 → Bool
  | [] => true
  | a :: p => allPos1 a && allPos2 p
def headPos : P2 → Bool
  | (a :: _) :: _ => decide (0 < a)
  | _ => false

section Sound
variable {R : Type} [CommRing R]
attribute [local instance] Semiring.natCast Ring.intCast

def ev1 (y : R) : P1 → R
  | [] => 0
  | a :: p => (a : R) + y * ev1 y p
def ev2 (x y : R) : P2 → R
  | [] => 0
  | a :: p => ev1 y a + x * ev2 x y p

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

theorem ev2_sub (x y : R) (p q : P2) : ev2 x y (sub2 p q) = ev2 x y p - ev2 x y q := by
  simp only [sub2, ev2_add, ev2_neg]; grind

theorem ev1_cons1 (y : R) (a : Int) : ∀ r : P1, ev1 y (cons1 a r) = ev1 y (a :: r)
  | [] => by
    by_cases h : a = 0
    · have e : cons1 a [] = [] := by simp [cons1, h]
      rw [e, h]; simp only [ev1, Ring.intCast_zero]; grind
    · have e : cons1 a [] = [a] := by simp [cons1, h]
      rw [e]
  | _ :: _ => rfl

theorem ev1_norm (y : R) : ∀ p : P1, ev1 y (norm1 p) = ev1 y p
  | [] => rfl
  | a :: p => by simp only [norm1, ev1_cons1, ev1, ev1_norm y p]

theorem ev2_cons2 (x y : R) : ∀ (r : P1) (p : P2), ev2 x y (cons2 r p) = ev2 x y (r :: p)
  | [], [] => by simp only [cons2, ev2, ev1]; grind
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | _ :: _, _ :: _ => rfl

theorem ev2_norm (x y : R) : ∀ p : P2, ev2 x y (norm2 p) = ev2 x y p
  | [] => rfl
  | r :: p => by simp only [norm2, ev2_cons2, ev2, ev1_norm, ev2_norm x y p]

theorem ev1_spread (y : R) : ∀ p : P1, ev1 y (spread1 p) = ev1 (y ^ 2) p
  | [] => rfl
  | a :: p => by simp only [spread1, ev1, ev1_spread y p, Ring.intCast_zero]; grind

theorem ev1_pad (y : R) (p : P1) : ∀ e : Nat, ev1 y (List.replicate e 0 ++ p) = y ^ e * ev1 y p
  | 0 => by simp only [List.replicate, List.nil_append, Semiring.pow_zero]; grind
  | e + 1 => by
    simp only [List.replicate, List.cons_append, ev1, ev1_pad y p e, Ring.intCast_zero,
      Semiring.pow_succ]; grind

theorem ev2_spread (x y : R) (e : Nat) : ∀ p : P2, ev2 x y (spread2 e p) = y ^ e * ev2 x (y ^ 2) p
  | [] => by simp only [spread2, ev2]; grind
  | r :: p => by simp only [spread2, ev2, ev1_pad, ev1_spread, ev2_spread x y e p]; grind

theorem ev2_shiftx (x y : R) (a : Int) : ∀ p : P2, ev2 x y (shiftx a p) = ev2 (x + (a : R)) y p
  | [] => rfl
  | r :: p => by
    simp only [shiftx, ev2_add, ev2_mul, ev2, ev1, ev2_shiftx x y a p, Ring.intCast_one]; grind

theorem ev1_shift (y : R) (a : Int) : ∀ p : P1, ev1 y (shift1 a p) = ev1 (y + (a : R)) p
  | [] => rfl
  | c :: p => by simp only [shift1, ev1_add, ev1_mul, ev1, ev1_shift y a p, Ring.intCast_one]; grind

theorem ev2_shifty (x y : R) (a : Int) : ∀ p : P2, ev2 x y (shifty a p) = ev2 x (y + (a : R)) p
  | [] => rfl
  | r :: p => by simp only [shifty, ev2, ev1_shift, ev2_shifty x y a p]

/-! The named META-01 polynomials (`q`, `z = y²`, `t = A N / V - M`). -/
def famA (q z : R) : R := 1 + q ^ 3 * z + q ^ 6 * z ^ 2
def famb (q z : R) : R := q ^ 4 * z ^ 2 + (q + 1) * z - 1
def fama (q z : R) : R := q ^ 3 * z - 1
def famv (q z : R) : R := q ^ 4 * z - 1
def famf (q z : R) : R := q ^ 10 * z ^ 3 - 1
def famJ (q u : R) : R := (q * u - 1) * (u - 1)
def famW (q z : R) : R := z * (q + 1) * (q ^ 2 * z - 1) * famv q z ^ 2
def famc (q : R) : R := 2 * q ^ 5 - 2 * q ^ 4 - q ^ 3 + 3 * q + 1
/-- META-01 `H(t)` with `m = A f - v t`, `p = 4 q a (A (A-1) f - 2 (A-1) v t) + v² t²`. -/
def famH (q z t : R) : R :=
  4 * q * fama q z * (famA q z * (famA q z - 1) * famf q z - 2 * (famA q z - 1) * famv q z * t)
      * famW q z + famv q z ^ 2 * t ^ 2 * famW q z
    + 4 * fama q z *
      ((famA q z * famf q z - famv q z * t) * (famA q z * famf q z - famv q z * t - famv q z)
          * famJ q (q * z)
        - 2 * famb q z * (famA q z * famf q z - famv q z * t) * famv q z * famJ q (q ^ 5 * z ^ 2)
        + famb q z * (famb q z + 1) * famv q z ^ 2 * famJ q (q ^ 9 * z ^ 3))
/-- The family gap polynomial `G(q, y) = -2 H(q, y², c(q) y³)`. -/
def famG (q y : R) : R := -2 * famH q (y ^ 2) (famc q * y ^ 3)
end Sound

