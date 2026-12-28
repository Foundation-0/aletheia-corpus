import ExtremalRamsey.FourCycle
import ExtremalRamsey.Schur

/-!
# The certificate checker

A certificate is a kind and a list of lists of natural numbers. `check` accepts it or names one
fault. `Soundness.lean` proves what an accepted certificate means. The Python program
`src/verify.py` implements the same rules a second time.

A graph on `n` vertices is stored as `n` bit masks: bit `j` of mask `i` is set when `i` and `j` are
adjacent. A subset is stored as one bit mask.
-/

namespace ExtremalRamsey

/-- A raw certificate. -/
structure CertPkg where
  /-- The kind, from 1 to 12. -/
  kind : Nat
  /-- The data. -/
  fields : List (List Nat)

/-- The reasons for refusing a certificate. -/
inductive FaultCode where
  | unknownKind | badArity | badShape | outOfRange | duplicateEntry | tooLarge | badParameter
  | hasLoop | notSymmetric | edgeCountMismatch
  | cliqueFound | turanGapMismatch | notNonEdge | cliqueSizeMismatch | notClique
  | fourCycleFound | rectangleFound | cherryGapMismatch | notFourCycle
  | independentFound | notIndependent | notForced
  | monochromaticSum | notASum | notMonochromatic
  | wrongSetSize | disjointPair | outsideRange | missesCentre | familySizeMismatch
  deriving DecidableEq

/-- The numeric codes shared with the Python program. -/
def FaultCode.code : FaultCode → Nat
  | unknownKind => 1 | badArity => 2 | badShape => 3 | outOfRange => 4 | duplicateEntry => 5
  | tooLarge => 6 | badParameter => 7
  | hasLoop => 10 | notSymmetric => 11 | edgeCountMismatch => 12
  | cliqueFound => 20 | turanGapMismatch => 21 | notNonEdge => 22 | cliqueSizeMismatch => 23
  | notClique => 24
  | fourCycleFound => 30 | rectangleFound => 31 | cherryGapMismatch => 32 | notFourCycle => 33
  | independentFound => 40 | notIndependent => 41 | notForced => 42
  | monochromaticSum => 50 | notASum => 51 | notMonochromatic => 52
  | wrongSetSize => 60 | disjointPair => 61 | outsideRange => 62 | missesCentre => 63
  | familySizeMismatch => 64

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

/-- All members are below the bound. -/
def allLt (b : Nat) (l : List Nat) : Bool := l.all fun x => decide (x < b)

/-- No member occurs twice. -/
def nodupB : List Nat → Bool
  | [] => true
  | a :: l => !l.contains a && nodupB l

/-- The test holds for every member and every later member. -/
def pairB (p : Nat → Nat → Bool) : List Nat → Bool
  | [] => true
  | a :: l => l.all (p a) && pairB p l

/-- The binomial coefficient by the product formula, which takes `k` steps. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => (n + 1) * binom n k / (k + 1)

/-- The number of members of the subset of `{0, …, n-1}` stored in a mask. -/
def pop (n m : Nat) : Nat := countB n (bit m)

/-- The largest size accepted for a graph or a ground set. -/
def maxSize : Nat := 20

/-- Adjacency read from the rows. -/
def rowAdj (rows : List Nat) (i j : Nat) : Bool := bit (rows.getD i 0) j

/-! ## One checker for each kind -/

/-- The rows describe a graph on `n` vertices. -/
def withGraph (n : Nat) (rows : List Nat) (k : CheckResult) : CheckResult :=
  ensure (rows.length == n) .badShape <|
  ensure (allLt (2 ^ n) rows) .outOfRange <|
  ensure (allB n fun i => !rowAdj rows i i) .hasLoop <|
  ensure (allB n fun i => allB i fun j => rowAdj rows i j == rowAdj rows j i) .notSymmetric k

/-- Kind 1: a graph with `e` edges and no `K_{r+1}`, exactly `d` edges below the Turán number. -/
def checkTuran (n r e d : Nat) (rows : List Nat) : CheckResult :=
  ensure (allLt (maxSize + 1) [n, r]) .tooLarge <|
  ensure (decide (1 ≤ r)) .badParameter <|
  withGraph n rows <|
  ensure (degSum n (rowAdj rows) == 2 * e) .edgeCountMismatch <|
  ensure (noClique (rowAdj rows) (List.range n) [] (r + 1)) .cliqueFound <|
  ensure (degSum n (fun i j => i % r != j % r) == 2 * (e + d)) .turanGapMismatch .ok

/-- Kind 2: a `K_{r+1}` in the Turán graph with the extra edge `u v`. -/
def checkSaturated (n r u v : Nat) (l : List Nat) : CheckResult :=
  ensure (allLt (maxSize + 1) [n, r]) .tooLarge <|
  ensure (decide (1 ≤ r)) .badParameter <|
  ensure (allLt n (u :: v :: l)) .outOfRange <|
  ensure (u != v && u % r == v % r) .notNonEdge <|
  ensure (l.length == r + 1) .cliqueSizeMismatch <|
  ensure (pairB (fun x y => (x % r != y % r) || (x == u && y == v) || (x == v && y == u)) l) .notClique .ok

/-- Kind 3: a graph with `e` edges and no four-cycle. -/
def checkC4Free (n e : Nat) (rows : List Nat) : CheckResult :=
  ensure (allLt (maxSize + 1) [n]) .tooLarge <|
  withGraph n rows <|
  ensure (degSum n (rowAdj rows) == 2 * e) .edgeCountMismatch <|
  ensure (Graph.c4Free n (rowAdj rows)) .fourCycleFound .ok

/-- Kind 4: an incidence table of `m` lines and `n` points in which two lines share at most one point.
Exactly `d` pairs of points lie on no line. -/
def checkIncidence (m n d : Nat) (rows : List Nat) : CheckResult :=
  ensure (allLt (maxSize + 1) [m, n]) .tooLarge <|
  ensure (rows.length == m) .badShape <|
  ensure (allLt (2 ^ n) rows) .outOfRange <|
  ensure (pairB (fun x y => decide (countB n (fun i => bit x i && bit y i) ≤ 1)) rows) .rectangleFound <|
  ensure ((rows.map fun x => binom (pop n x) 2).sum + d == binom n 2) .cherryGapMismatch .ok

/-- Kind 5: a four-cycle `a b c d` in a graph. -/
def checkFourCycle (n a b c d : Nat) (rows : List Nat) : CheckResult :=
  ensure (allLt (maxSize + 1) [n]) .tooLarge <|
  withGraph n rows <|
  ensure (allLt n [a, b, c, d]) .outOfRange <|
  ensure (a != c && b != d && rowAdj rows a b && rowAdj rows b c && rowAdj rows c d && rowAdj rows d a)
    .notFourCycle .ok

/-- Kind 6: a graph without `K_s` and without `t` independent vertices. -/
def checkAvoid (n s t : Nat) (rows : List Nat) : CheckResult :=
  ensure (allLt (maxSize + 1) [n, s, t]) .tooLarge <|
  withGraph n rows <|
  ensure (noClique (rowAdj rows) (List.range n) [] s) .cliqueFound <|
  ensure (noClique (coAdj (rowAdj rows)) (List.range n) [] t) .independentFound .ok

/-- Kind 7: a clique with `s` vertices (`side = 0`) or an independent set with `t` vertices
(`side = 1`) in a graph that is large enough to force one of them. -/
def checkForced (n s t side : Nat) (rows l : List Nat) : CheckResult :=
  ensure (allLt (maxSize + 1) [n, s, t]) .tooLarge <|
  ensure (decide (1 ≤ s) && decide (1 ≤ t) && decide (side ≤ 1)) .badParameter <|
  withGraph n rows <|
  ensure (decide (binom (s + t - 2) (s - 1) ≤ n)) .notForced <|
  ensure (allLt n l) .outOfRange <|
  match side with
  | 0 => ensure (l.length == s) .cliqueSizeMismatch <| ensure (pairB (rowAdj rows) l) .notClique .ok
  | _ + 1 => ensure (l.length == t) .cliqueSizeMismatch <|
      ensure (pairB (coAdj (rowAdj rows)) l) .notIndependent .ok

/-- Kind 8: a sum-free colouring of `1, …, n` with `k` colours. -/
def checkSchur (n k : Nat) (c : List Nat) : CheckResult :=
  ensure (allLt (maxSize + 1) [n, k]) .tooLarge <|
  ensure (c.length == n) .badShape <|
  ensure (allLt k c) .outOfRange <|
  ensure (sumFreeB n k (colourOf c)) .monochromaticSum .ok

/-- Kind 9: numbers `x + y = z` of one colour. -/
def checkMonoSum (n k x y z : Nat) (c : List Nat) : CheckResult :=
  ensure (allLt (maxSize + 1) [n, k]) .tooLarge <|
  ensure (c.length == n) .badShape <|
  ensure (allLt k c) .outOfRange <|
  ensure (decide (1 ≤ x) && decide (1 ≤ y) && x + y == z && decide (z ≤ n)) .notASum <|
  ensure (colourOf c x == colourOf c y && colourOf c y == colourOf c z) .notMonochromatic .ok

/-- The masks are different `k`-element subsets of an `n`-element set. -/
def withFamily (n k : Nat) (ms : List Nat) (r : CheckResult) : CheckResult :=
  ensure (allLt (2 ^ n) ms) .outOfRange <|
  ensure (nodupB ms) .duplicateEntry <|
  ensure (ms.all fun m => pop n m == k) .wrongSetSize r

/-- Kind 10: an intersecting family of `k`-element subsets with `n ≥ 2 k`. -/
def checkIntersecting (n k : Nat) (ms : List Nat) : CheckResult :=
  ensure (allLt (maxSize + 1) [n, k]) .tooLarge <|
  ensure (decide (1 ≤ k)) .badParameter <|
  ensure (decide (2 * k ≤ n)) .outsideRange <|
  withFamily n k ms <|
  ensure (pairB (fun a b => decide (1 ≤ countB n fun i => bit a i && bit b i)) ms) .disjointPair .ok

/-- Kind 11: the complete star of the `k`-element subsets that contain `x`. -/
def checkStar (n k x : Nat) (ms : List Nat) : CheckResult :=
  ensure (allLt (maxSize + 1) [n, k]) .tooLarge <|
  ensure (decide (1 ≤ k)) .badParameter <|
  ensure (allLt n [x]) .outOfRange <|
  withFamily n k ms <|
  ensure (ms.all fun m => bit m x) .missesCentre <|
  ensure (ms.length == binom (n - 1) (k - 1)) .familySizeMismatch .ok

/-- Kind 12: the family of all `k`-element subsets for `k < n < 2 k`. -/
def checkFull (n k : Nat) (ms : List Nat) : CheckResult :=
  ensure (allLt (maxSize + 1) [n, k]) .tooLarge <|
  ensure (decide (k < n) && decide (n < 2 * k)) .outsideRange <|
  withFamily n k ms <|
  ensure (ms.length == binom n k) .familySizeMismatch .ok

/-- **The checker.** -/
def check (p : CertPkg) : CheckResult :=
  match p.kind with
  | 1 => match p.fields with
    | [[n, r, e, d], rows] => checkTuran n r e d rows
    | _ => .fault .badArity
  | 2 => match p.fields with
    | [[n, r, u, v], l] => checkSaturated n r u v l
    | _ => .fault .badArity
  | 3 => match p.fields with
    | [[n, e], rows] => checkC4Free n e rows
    | _ => .fault .badArity
  | 4 => match p.fields with
    | [[m, n, d], rows] => checkIncidence m n d rows
    | _ => .fault .badArity
  | 5 => match p.fields with
    | [[n, a, b, c, d], rows] => checkFourCycle n a b c d rows
    | _ => .fault .badArity
  | 6 => match p.fields with
    | [[n, s, t], rows] => checkAvoid n s t rows
    | _ => .fault .badArity
  | 7 => match p.fields with
    | [[n, s, t, side], rows, l] => checkForced n s t side rows l
    | _ => .fault .badArity
  | 8 => match p.fields with
    | [[n, k], c] => checkSchur n k c
    | _ => .fault .badArity
  | 9 => match p.fields with
    | [[n, k, x, y, z], c] => checkMonoSum n k x y z c
    | _ => .fault .badArity
  | 10 => match p.fields with
    | [[n, k], ms] => checkIntersecting n k ms
    | _ => .fault .badArity
  | 11 => match p.fields with
    | [[n, k, x], ms] => checkStar n k x ms
    | _ => .fault .badArity
  | 12 => match p.fields with
    | [[n, k], ms] => checkFull n k ms
    | _ => .fault .badArity
  | _ => .fault .unknownKind

end ExtremalRamsey
