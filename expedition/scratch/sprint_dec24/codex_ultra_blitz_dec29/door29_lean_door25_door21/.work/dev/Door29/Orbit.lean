import Door29.Arithmetic

/-!
## Alternating coefficients for the three E discriminants

With axes in reverse order, a row of decreasing powers a₁,…,a_d
contributes c · det(Xᵢ ^ aⱼ), times X₀ ^ z for a separate leading
axis (E₆). Reversing both permuted variables and powers preserves sign.
The stored integers are coefficients of D, before squaring or polarization.
-/
namespace Door21.Orbit

inductive Table where
  | nil
  | node (key : Nat) (c : Int) (left right : Table)

def get (k : Nat) : Table → Int
  | .nil => 0
  | .node j c l r =>
    if k < j then get k l else if j < k then get k r else c

def total (f : Nat → Int → Int) : Table → Int
  | .nil => 0
  | .node k c l r => total f l + f k c + total f r

def count : Table → Nat
  | .nil => 0
  | .node _ _ l r => count l + 1 + count r

def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, k => (k % 128) :: unpack n (k / 128)

def pack : List Nat → Nat
  | [] => 0
  | a :: t => a + 128 * pack t

def decreasing : List Nat → Bool
  | [] | [_] => true
  | a :: b :: t => decide (b < a) && decreasing (b :: t)

/-- Check key order, total degree, nonzero values and alternating blocks. -/
def valid (n N cap : Nat) (separate : Bool) : Table → Nat → Nat → Bool
  | .nil, _, _ => true
  | .node k c l r, lo, hi =>
    let xs := unpack n k
    decide (lo ≤ k) && decide (k < hi) && c != 0 &&
    (xs.sum == N) && (xs.headD 0 ≤ cap) && decreasing (if separate then xs.tail else xs) &&
    valid n N cap separate l lo k && valid n N cap separate r (k+1) hi

/-- Insert an exponent, changing the determinant sign per transposition
and annihilating a repeated exponent. -/
def insertSigned (a : Nat) : List Nat → Int × List Nat
  | [] => (1,[a])
  | b :: bs =>
    if b < a then (1,a :: b :: bs)
    else if a = b then (0,[])
    else
      let z := insertSigned a bs
      (-z.1,b :: z.2)

/-- Each Laplace branch gives a sign, a chosen power and the remainder. -/
def select : List Nat → List (Int × Nat × List Nat)
  | [] => []
  | a :: t => (1,a,t) :: (select t).map (fun (s,b,u) => (-s,b,a :: u))

/-- If all remaining target powers equal h, each ordering of the first
determinant gives the same signed product. The second row is forced
in reverse order. -/
def pair (fetch : List Nat → Int) : List Nat → List Nat → Int
  | [], _ => fetch []
  | h :: t, a =>
    if t.all (· == h) then
      if h < a.headD 0 then 0 else
      let b := a.reverse.map (fun i => h-i)
      let d := a.length
      let mult := (fac d : Int) * (-1)^(d*(d-1)/2)
      mult * fetch b
    else
      ((select a).map fun (s,i,u) =>
        if h < i then 0 else
        s * pair (fun b =>
          let y := insertSigned (h-i) b
          y.1 * fetch y.2) t u).sum

/-- Coefficient of the square in the given alternating basis. In E₆
the last power is an ordinary monomial exponent on both factors.
The largest possible power on the last axis is cap. Before branching
on its exponent, discard rows that cannot reach h even with the maximum
on the other factor. Check bounds before encoding complementary keys. -/
def square (n cap : Nat) (separate : Bool) (A : Table) (t : List Nat) : Int :=
  let h := t.getLast?.getD 0
  let ts := t.reverse
  total (fun k c =>
    let a := unpack n k
    if a.headD 0 + cap < h then 0 else
    if separate then
      if h < a.headD 0 then 0 else
      c * pair (fun b => get (pack ((h - a.headD 0) :: b)) A) ts.tail a.tail
    else
      c * pair (fun b => if cap < b.headD 0 then 0 else get (pack b) A) ts a) A

end Door21.Orbit
