import OrderLatticeCombinatorics.Sperner

/-!
# The certificate checker

A certificate is a kind and a list of lists of natural numbers. `check` accepts it or names one
fault. `Soundness.lean` proves what an accepted certificate means. The Python program
`src/verify.py` implements the same rules a second time.
-/

namespace OrderLatticeCombinatorics

/-- A raw certificate. -/
structure CertPkg where
  /-- The kind, from 1 to 12. -/
  kind : Nat
  /-- The data. -/
  fields : List (List Nat)

/-- The reasons for refusing a certificate. -/
inductive FaultCode where
  | unknownKind | badArity | badShape | outOfRange | duplicateEntry
  | notReflexive | notAntisymmetric | notTransitive
  | adjunctionFails | closureMismatch
  | notLeast | notMonotone | notFixedPoint | iterationMismatch | stepsNotLeast | notGreatest
  | pairNotOrdered | pairMonotone | hasFixedPoint
  | joinMismatch | meetMismatch | notDistributive | irreducibleMismatch
  | notDiamond | notPentagon
  | notChain | primalSizeMismatch | classNotAntichain | notAntichain | classNotChain
  | notSpernerFamily | lymSumMismatch
  | notAnEdge | matchingClash | uncoveredEdge | coverSizeMismatch
  | neighbourMissing | notViolation
  | notOddCycle
  | notPermutation | factorSumMismatch
  deriving DecidableEq

/-- The numeric codes shared with the Python program. -/
def FaultCode.code : FaultCode → Nat
  | unknownKind => 1 | badArity => 2 | badShape => 3 | outOfRange => 4 | duplicateEntry => 5
  | notReflexive => 10 | notAntisymmetric => 11 | notTransitive => 12
  | adjunctionFails => 20 | closureMismatch => 21
  | notLeast => 30 | notMonotone => 31 | notFixedPoint => 32 | iterationMismatch => 33
  | stepsNotLeast => 34 | notGreatest => 35
  | pairNotOrdered => 40 | pairMonotone => 41 | hasFixedPoint => 42
  | joinMismatch => 50 | meetMismatch => 51 | notDistributive => 52 | irreducibleMismatch => 53
  | notDiamond => 60 | notPentagon => 61
  | notChain => 70 | primalSizeMismatch => 71 | classNotAntichain => 72 | notAntichain => 73
  | classNotChain => 74
  | notSpernerFamily => 80 | lymSumMismatch => 81
  | notAnEdge => 90 | matchingClash => 91 | uncoveredEdge => 92 | coverSizeMismatch => 93
  | neighbourMissing => 100 | notViolation => 101
  | notOddCycle => 110
  | notPermutation => 120 | factorSumMismatch => 121

/-- The verdict of the checker. -/
inductive CheckResult where
  | ok
  | fault (c : FaultCode)
  deriving DecidableEq

/-- The verdict as a number; zero means accepted. -/
def CheckResult.code : CheckResult → Nat
  | .ok => 0
  | .fault c => c.code

/-- Continue when the test succeeds, stop with the given fault otherwise. -/
def ensure (b : Bool) (c : FaultCode) (k : CheckResult) : CheckResult :=
  match b with
  | true => k
  | false => .fault c

/-! ## Tests on numbers and lists -/

/-- The test holds for all numbers below `n`. -/
def allB (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p

/-- Implication of truth values. -/
def imp (a b : Bool) : Bool := !a || b

/-- How many numbers below `n` pass the test. -/
def countB (n : Nat) (p : Nat → Bool) : Nat := ((List.range n).filter p).length

/-- Entry `(i, j)` of a table with rows of length `w`, stored as one list. -/
def entry (w : Nat) (t : List Nat) (i j : Nat) : Nat := t.getD (i * w + j) 0

/-- The entry is `1`. -/
def rel (w : Nat) (t : List Nat) (i j : Nat) : Bool := entry w t i j == 1

/-- All members are below the bound. -/
def allLt (b : Nat) (l : List Nat) : Bool := l.all fun x => decide (x < b)

/-- No member occurs twice. -/
def nodupB : List Nat → Bool
  | [] => true
  | a :: l => !l.contains a && nodupB l

/-- The largest size accepted for any of the structures. -/
def maxSize : Nat := 32

/-! ## One checker for each kind -/

/-- The order table is reflexive, antisymmetric and transitive. -/
def withPoset (n : Nat) (t : List Nat) (k : CheckResult) : CheckResult :=
  ensure (allB n fun i => rel n t i i) .notReflexive <|
  ensure (allB n fun i => allB n fun j => imp (rel n t i j && rel n t j i) (i == j))
    .notAntisymmetric <|
  ensure (allB n fun i => allB n fun j => imp (rel n t i j)
    (allB n fun l => imp (rel n t j l) (rel n t i l))) .notTransitive k

/-- Kind 1: two orders, an adjoint pair, and the closure operator. -/
def checkGalois (n m : Nat) (p q f g c : List Nat) : CheckResult :=
  ensure (p.length == n * n && q.length == m * m && f.length == n && g.length == m && c.length == n)
    .badShape <|
  ensure (allLt 2 p && allLt 2 q && allLt m f && allLt n g && allLt n c) .outOfRange <|
  withPoset n p <| withPoset m q <|
  ensure (allB n fun a => allB m fun b => rel m q (f.getD a 0) b == rel n p a (g.getD b 0))
    .adjunctionFails <|
  ensure (allB n fun a => g.getD (f.getD a 0) 0 == c.getD a 0) .closureMismatch .ok

/-- Iteration of a map that is stored as a list. -/
def iterL (f : List Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => f.getD (iterL f k x) 0

/-- The map preserves the order of the table. -/
def monotoneB (n : Nat) (p f : List Nat) : Bool :=
  allB n fun a => allB n fun b => imp (rel n p a b) (rel n p (f.getD a 0) (f.getD b 0))

/-- Kind 2: a monotone map, its least fixed point `x`, and the exact number `k` of steps. -/
def checkKleene (n bot k x : Nat) (p f : List Nat) : CheckResult :=
  ensure (p.length == n * n && f.length == n) .badShape <|
  ensure (allLt n [bot, x] && allLt 2 p && allLt n f) .outOfRange <|
  withPoset n p <|
  ensure (allB n fun a => rel n p bot a) .notLeast <|
  ensure (monotoneB n p f) .notMonotone <|
  ensure (iterL f k bot == x) .iterationMismatch <|
  ensure (f.getD x 0 == x) .notFixedPoint <|
  ensure (allB k fun j => iterL f j bot != x) .stepsNotLeast .ok

/-- Kind 3: a map without a fixed point, and a pair that shows it is not monotone. -/
def checkNoFixedPoint (n x y : Nat) (p f : List Nat) : CheckResult :=
  ensure (p.length == n * n && f.length == n) .badShape <|
  ensure (allLt n [x, y] && allLt 2 p && allLt n f) .outOfRange <|
  withPoset n p <|
  ensure (rel n p x y) .pairNotOrdered <|
  ensure (!rel n p (f.getD x 0) (f.getD y 0)) .pairMonotone <|
  ensure (allB n fun a => f.getD a 0 != a) .hasFixedPoint .ok

/-- The two tables are the join and the meet of the order. -/
def withLattice (n : Nat) (p s m : List Nat) (k : CheckResult) : CheckResult :=
  withPoset n p <|
  ensure (allB n fun a => allB n fun b => rel n p a (entry n s a b) && rel n p b (entry n s a b) &&
    allB n fun c => imp (rel n p a c && rel n p b c) (rel n p (entry n s a b) c)) .joinMismatch <|
  ensure (allB n fun a => allB n fun b => rel n p (entry n m a b) a && rel n p (entry n m a b) b &&
    allB n fun c => imp (rel n p c a && rel n p c b) (rel n p c (entry n m a b))) .meetMismatch k

/-- `j` is join-irreducible for the join table and the least element. -/
def irreducibleB (n bot : Nat) (s : List Nat) (j : Nat) : Bool :=
  j != bot && allB n fun a => allB n fun b => imp (entry n s a b == j) (a == j || b == j)

/-- Kind 4: a finite distributive lattice and its join-irreducible elements. -/
def checkBirkhoff (n bot top : Nat) (p s m js : List Nat) : CheckResult :=
  ensure (p.length == n * n && s.length == n * n && m.length == n * n) .badShape <|
  ensure (allLt n [bot, top] && allLt 2 p && allLt n s && allLt n m && allLt n js) .outOfRange <|
  withLattice n p s m <|
  ensure (allB n fun a => rel n p bot a) .notLeast <|
  ensure (allB n fun a => rel n p a top) .notGreatest <|
  ensure (allB n fun a => allB n fun b => allB n fun c =>
    entry n m a (entry n s b c) == entry n s (entry n m a b) (entry n m a c)) .notDistributive <|
  ensure (allB n fun j => irreducibleB n bot s j == js.contains j) .irreducibleMismatch .ok

/-- Kind 5: a lattice with a diamond (`shape = 0`) or a pentagon (`shape = 1`) inside. -/
def checkObstruction (n shape : Nat) (p s m : List Nat) (o a b c i : Nat) : CheckResult :=
  ensure (p.length == n * n && s.length == n * n && m.length == n * n) .badShape <|
  ensure (allLt 2 [shape] && allLt n [o, a, b, c, i] && allLt 2 p && allLt n s && allLt n m)
    .outOfRange <|
  withLattice n p s m <|
  if shape == 0 then
    ensure (o != i && entry n m a b == o && entry n m b c == o && entry n m a c == o &&
      entry n s a b == i && entry n s b c == i && entry n s a c == i) .notDiamond .ok
  else
    ensure (a != b && rel n p a b && entry n m a c == o && entry n m b c == o &&
      entry n s a c == i && entry n s b c == i) .notPentagon .ok

/-- Kind 6: a chain with `k` elements and a cover by `k` antichains. -/
def checkMirsky (n k : Nat) (p c f : List Nat) : CheckResult :=
  ensure (p.length == n * n && f.length == n) .badShape <|
  ensure (allLt 2 p && allLt n c && allLt k f) .outOfRange <|
  withPoset n p <|
  ensure (nodupB c) .duplicateEntry <|
  ensure (c.all fun x => c.all fun y => rel n p x y || rel n p y x) .notChain <|
  ensure (c.length == k) .primalSizeMismatch <|
  ensure (allB n fun x => allB n fun y =>
    imp (f.getD x 0 == f.getD y 0 && rel n p x y) (x == y)) .classNotAntichain .ok

/-- Kind 7: an antichain with `k` elements and a cover by `k` chains. -/
def checkDilworth (n k : Nat) (p c f : List Nat) : CheckResult :=
  ensure (p.length == n * n && f.length == n) .badShape <|
  ensure (allLt 2 p && allLt n c && allLt k f) .outOfRange <|
  withPoset n p <|
  ensure (nodupB c) .duplicateEntry <|
  ensure (c.all fun x => c.all fun y => imp (rel n p x y) (x == y)) .notAntichain <|
  ensure (c.length == k) .primalSizeMismatch <|
  ensure (allB n fun x => allB n fun y =>
    imp (f.getD x 0 == f.getD y 0) (rel n p x y || rel n p y x)) .classNotChain .ok

/-- Inclusion of the sets given by two bit masks. -/
def subsetB (n a b : Nat) : Bool := allB n fun i => imp (a.testBit i) (b.testBit i)

/-- The LYM weight `|A|! * (n - |A|)!` of a bit mask. -/
def weight (n a : Nat) : Nat :=
  factorial (countB n a.testBit) * factorial (n - countB n a.testBit)

/-- Kind 8: an antichain of subsets, as bit masks, and its LYM sum. -/
def checkSperner (n s : Nat) (l : List Nat) : CheckResult :=
  ensure (allLt (2 ^ n) l) .outOfRange <|
  ensure (nodupB l) .duplicateEntry <|
  ensure (l.all fun a => l.all fun b => imp (subsetB n a b) (a == b)) .notSpernerFamily <|
  ensure ((l.map (weight n)).sum == s) .lymSumMismatch .ok

/-- Kind 9: a bipartite graph, a matching and a cover, both of size `k`. -/
def checkKonig (l r k : Nat) (e xs ys cl cr : List Nat) : CheckResult :=
  ensure (e.length == l * r && xs.length == ys.length) .badShape <|
  ensure (allLt 2 e && allLt l xs && allLt r ys && allLt l cl && allLt r cr) .outOfRange <|
  ensure (allB xs.length fun i => rel r e (xs.getD i 0) (ys.getD i 0)) .notAnEdge <|
  ensure (nodupB xs && nodupB ys) .matchingClash <|
  ensure (xs.length == k) .primalSizeMismatch <|
  ensure (allB l fun x => allB r fun y => imp (rel r e x y) (cl.contains x || cr.contains y))
    .uncoveredEdge <|
  ensure (cl.length + cr.length == k) .coverSizeMismatch .ok

/-- Kind 10: a set `S` of left vertices with fewer neighbours than members. -/
def checkHall (l r : Nat) (e s t : List Nat) : CheckResult :=
  ensure (e.length == l * r) .badShape <|
  ensure (allLt 2 e && allLt l s && allLt r t) .outOfRange <|
  ensure (nodupB s) .duplicateEntry <|
  ensure (s.all fun x => allB r fun y => imp (rel r e x y) (t.contains y)) .neighbourMissing <|
  ensure (decide (t.length < s.length)) .notViolation .ok

/-- The cyclic successor. -/
def nextN (n i : Nat) : Nat := if i + 1 = n then 0 else i + 1

/-- Kind 11: an odd cycle with a matching of size `k` and a cover of size `k + 1`. -/
def checkOddCycle (n k : Nat) (xs ys c : List Nat) : CheckResult :=
  ensure (xs.length == ys.length) .badShape <|
  ensure (allLt n xs && allLt n ys && allLt n c) .outOfRange <|
  ensure (k != 0 && n == 2 * k + 1) .notOddCycle <|
  ensure (allB xs.length fun i => ys.getD i 0 == nextN n (xs.getD i 0) ||
    xs.getD i 0 == nextN n (ys.getD i 0)) .notAnEdge <|
  ensure (nodupB (xs ++ ys)) .matchingClash <|
  ensure (xs.length == k) .primalSizeMismatch <|
  ensure (allB n fun i => c.contains i || c.contains (nextN n i)) .uncoveredEdge <|
  ensure (c.length == k + 1) .coverSizeMismatch .ok

/-- Kind 12: a matrix of natural numbers and `k` permutations that add up to it. -/
def checkFactor (n k : Nat) (a f : List Nat) : CheckResult :=
  ensure (a.length == n * n && f.length == k * n) .badShape <|
  ensure (allLt n f) .outOfRange <|
  ensure (allB k fun i => allB n fun x => allB n fun y => imp (entry n f i x == entry n f i y) (x == y))
    .notPermutation <|
  ensure (allB n fun x => allB n fun y => entry n a x y == countB k fun i => entry n f i x == y)
    .factorSumMismatch .ok

/-- The header entries are within `maxSize`. -/
def sizes (l : List Nat) (k : CheckResult) : CheckResult := ensure (allLt (maxSize + 1) l) .outOfRange k

/-- The checker. It looks at the kind, then at the number of fields, then at their contents. -/
def check (pkg : CertPkg) : CheckResult :=
  match pkg.kind with
  | 1 => match pkg.fields with
    | [h, p, q, f, g, c] => match h with
      | [n, m] => sizes [n, m] (checkGalois n m p q f g c)
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 2 => match pkg.fields with
    | [h, p, f] => match h with
      | [n, bot, k, x] => sizes [n, k] (checkKleene n bot k x p f)
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 3 => match pkg.fields with
    | [h, p, f] => match h with
      | [n, x, y] => sizes [n] (checkNoFixedPoint n x y p f)
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 4 => match pkg.fields with
    | [h, p, s, m, js] => match h with
      | [n, bot, top] => sizes [n] (checkBirkhoff n bot top p s m js)
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 5 => match pkg.fields with
    | [h, p, s, m, w] => match h, w with
      | [n, shape], [o, a, b, c, i] => sizes [n] (checkObstruction n shape p s m o a b c i)
      | _, _ => .fault .badShape
    | _ => .fault .badArity
  | 6 => match pkg.fields with
    | [h, p, c, f] => match h with
      | [n, k] => sizes [n, k] (checkMirsky n k p c f)
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 7 => match pkg.fields with
    | [h, p, c, f] => match h with
      | [n, k] => sizes [n, k] (checkDilworth n k p c f)
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 8 => match pkg.fields with
    | [h, l] => match h with
      | [n, s] => sizes [n] (checkSperner n s l)
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 9 => match pkg.fields with
    | [h, e, xs, ys, cl, cr] => match h with
      | [l, r, k] => sizes [l, r, k] (checkKonig l r k e xs ys cl cr)
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 10 => match pkg.fields with
    | [h, e, s, t] => match h with
      | [l, r] => sizes [l, r] (checkHall l r e s t)
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 11 => match pkg.fields with
    | [h, xs, ys, c] => match h with
      | [n, k] => sizes [n, k] (checkOddCycle n k xs ys c)
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 12 => match pkg.fields with
    | [h, a, f] => match h with
      | [n, k] => sizes [n, k] (checkFactor n k a f)
      | _ => .fault .badShape
    | _ => .fault .badArity
  | _ => .fault .unknownKind

end OrderLatticeCombinatorics
