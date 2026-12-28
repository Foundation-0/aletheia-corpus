import DiscreteGeometryConvexity.Pick

/-!
# The certificate checker

A certificate is a kind and a list of lists of integers. `check` accepts it or names one fault.
`Soundness.lean` proves what an accepted certificate means. The Python program
`src/verify_package.py` implements the same rules a second time.

Rational weights and points are stored as integers with a common positive denominator.
-/

namespace DiscreteGeometryConvexity

/-- A raw certificate. -/
structure CertPkg where
  /-- The kind, from 1 to 14. -/
  kind : Nat
  /-- The data. -/
  fields : List (List Int)

/-- The reasons for refusing a certificate. -/
inductive FaultCode where
  | unknownKind | badArity | badShape | badSize | badDenominator | negativeWeight | indexRange | duplicateIndex
  | weightSum | partsOverlap | pointMismatch | affineMismatch | supportTooLarge
  | tooFewSets | witnessFails | multiplierFails
  | systemMismatch | dualNegative | dualNotSeparating | pointBeyondPlane | queryNotSeparated
  | primalInfeasible | dualInfeasible | valueGap
  | degenerate | notElementary | pointOutside | pointIsCorner
  | notUnitTriangle | vertexRepeated | trianglesOverlap | badStep | boundaryMismatch | areaMismatch
  | interiorMismatch
  | badParameter | volumeMismatch | countMismatch
  | notLeftTurn | pointOutsideHull
  deriving DecidableEq

/-- The numeric codes shared with the Python program. -/
def FaultCode.code : FaultCode → Nat
  | unknownKind => 1 | badArity => 2 | badShape => 3 | badSize => 4 | badDenominator => 5
  | negativeWeight => 6 | indexRange => 7 | duplicateIndex => 8
  | weightSum => 10 | partsOverlap => 11 | pointMismatch => 12 | affineMismatch => 13 | supportTooLarge => 14
  | tooFewSets => 20 | witnessFails => 21 | multiplierFails => 22
  | systemMismatch => 30 | dualNegative => 31 | dualNotSeparating => 32 | pointBeyondPlane => 33
  | queryNotSeparated => 34
  | primalInfeasible => 40 | dualInfeasible => 41 | valueGap => 42
  | degenerate => 50 | notElementary => 51 | pointOutside => 52 | pointIsCorner => 53
  | notUnitTriangle => 60 | vertexRepeated => 61 | trianglesOverlap => 62 | badStep => 63
  | boundaryMismatch => 64 | areaMismatch => 65 | interiorMismatch => 66
  | badParameter => 70 | volumeMismatch => 71 | countMismatch => 72
  | notLeftTurn => 80 | pointOutsideHull => 81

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

/-! ## Reading vectors and matrices -/

/-- The sum of the values of an integer function. -/
def isum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + isum n (fun i => f i.succ)

/-- The entry of a list, zero beyond its end. -/
def ent {n : Nat} (l : List Int) (i : Fin n) : Int := l.getD i.1 0

/-- The entry of a matrix stored by rows. -/
def mat {m n : Nat} (rows : List (List Int)) (i : Fin m) (j : Fin n) : Int := (rows.getD i.1 []).getD j.1 0

/-- The rows have the stated shape. -/
def shape (rows : List (List Int)) (m n : Nat) : Bool := rows.length == m && rows.all fun r => r.length == n

/-- The largest dimension and the largest number of points or rows. -/
def maxSize : Int := 12

/-- All members are sizes from `0` to `maxSize`. -/
def sizes (l : List Int) : Bool := l.all fun x => decide (0 ≤ x) && decide (x ≤ maxSize)

/-- Row `i` times column vector `x`. -/
def rowDot {m n : Nat} (A : Fin m → Fin n → Int) (x : Fin n → Int) (i : Fin m) : Int := isum n fun j => A i j * x j

/-- Row vector `y` times column `j`. -/
def colSum {m n : Nat} (A : Fin m → Fin n → Int) (y : Fin m → Int) (j : Fin n) : Int := isum m fun i => y i * A i j

/-! ## One checker for each kind -/

/-- Kind 1: weights `l` and `r` with disjoint supports give the same point. -/
def checkRadon (d m : Nat) (l r : List Int) (P : List (List Int)) : CheckResult :=
  ensure (l.length == m && r.length == m && shape P m d) .badShape <|
  ensure (decide (∀ j : Fin m, 0 ≤ ent l j ∧ 0 ≤ ent r j)) .negativeWeight <|
  ensure (decide (0 < isum m (ent l) ∧ isum m (ent l) = isum m (ent r))) .weightSum <|
  ensure (decide (∀ j : Fin m, ent l j = 0 ∨ ent r j = 0)) .partsOverlap <|
  ensure (decide (∀ k : Fin d, colSum (mat P) (ent (n := m) l) k = colSum (mat P) (ent (n := m) r) k)) .pointMismatch .ok

/-- Kind 2: affine functions with rows `W` and constants `α` that are positive at one point each and zero at
the others. -/
def checkNoRadon (d m : Nat) (s α : List Int) (W P : List (List Int)) : CheckResult :=
  ensure (s.length == m && α.length == m && shape W m d && shape P m d) .badShape <|
  ensure (decide (∀ i : Fin m, 0 < ent s i)) .badDenominator <|
  ensure (decide (∀ i j : Fin m, rowDot (mat W) (fun k : Fin d => mat P j k) i + ent α i = if i = j then ent s i else 0))
    .affineMismatch .ok

/-- Kind 3: the point `x / q` as a convex combination of `k ≤ d + 1` of the points. -/
def checkCaratheodory (d m k : Nat) (q : Int) (x idx l : List Int) (P : List (List Int)) : CheckResult :=
  ensure (x.length == d && idx.length == k && l.length == k && shape P m d) .badShape <|
  ensure (decide (k ≤ d + 1)) .supportTooLarge <|
  ensure (decide (0 < q)) .badDenominator <|
  ensure (decide (∀ i : Fin k, 0 ≤ ent idx i ∧ ent idx i < m)) .indexRange <|
  ensure (decide (∀ i j : Fin k, ent idx i = ent idx j → i = j)) .duplicateIndex <|
  ensure (decide (∀ i : Fin k, 0 ≤ ent l i)) .negativeWeight <|
  ensure (decide (isum k (ent l) = q)) .weightSum <|
  ensure (decide (∀ c : Fin d, isum k (fun i => ent l i * (P.getD (ent idx i).toNat []).getD c.1 0) = ent x c))
    .pointMismatch .ok

/-- The points `X j / q j` satisfy all inequalities `A i · x ≤ b i` with `i ≠ j`. -/
def witnesses (d n : Nat) (b q : List Int) (A X : List (List Int)) : Bool :=
  decide (∀ j i : Fin n, i ≠ j → rowDot (mat A) (fun k : Fin d => mat X j k) i ≤ ent b i * ent q j)

/-- Kind 4: `n ≥ d + 2` half spaces, and for each of them a common point of the others. -/
def checkHelly (d n : Nat) (b q : List Int) (A X : List (List Int)) : CheckResult :=
  ensure (b.length == n && q.length == n && shape A n d && shape X n d) .badShape <|
  ensure (decide (d + 2 ≤ n)) .tooFewSets <|
  ensure (decide (∀ j : Fin n, 0 < ent q j)) .badDenominator <|
  ensure (witnesses d n b q A X) .witnessFails .ok

/-- Kind 5: half spaces without a common point, and for each of them a common point of the others. -/
def checkHellySharp (d n : Nat) (b q y : List Int) (A X : List (List Int)) : CheckResult :=
  ensure (b.length == n && q.length == n && y.length == n && shape A n d && shape X n d) .badShape <|
  ensure (decide (∀ j : Fin n, 0 < ent q j)) .badDenominator <|
  ensure (witnesses d n b q A X) .witnessFails <|
  ensure (decide (∀ i : Fin n, 0 ≤ ent y i)) .negativeWeight <|
  ensure (decide ((∀ k : Fin d, colSum (mat A) (ent (n := n) y) k = 0) ∧ isum n (fun i => ent b i * ent y i) < 0))
    .multiplierFails .ok

/-- Kind 6: a solution `x / q ≥ 0` of `A x = b`. -/
def checkFarkasPrimal (m n : Nat) (q : Int) (b x : List Int) (A : List (List Int)) : CheckResult :=
  ensure (b.length == m && x.length == n && shape A m n) .badShape <|
  ensure (decide (0 < q)) .badDenominator <|
  ensure (decide (∀ j : Fin n, 0 ≤ ent x j)) .negativeWeight <|
  ensure (decide (∀ i : Fin m, rowDot (mat A) (ent (n := n) x) i = ent b i * q)) .systemMismatch .ok

/-- Kind 7: a vector `y` with `Aᵀ y ≥ 0` and `b · y < 0`. -/
def checkFarkasDual (m n : Nat) (b y : List Int) (A : List (List Int)) : CheckResult :=
  ensure (b.length == m && y.length == m && shape A m n) .badShape <|
  ensure (decide (∀ j : Fin n, 0 ≤ colSum (mat A) (ent (n := m) y) j)) .dualNegative <|
  ensure (decide (isum m (fun i => ent y i * ent b i) < 0)) .dualNotSeparating .ok

/-- Kind 8: a hyperplane between the points and `x / q`. -/
def checkSeparation (d m : Nat) (q α : Int) (a x : List Int) (P : List (List Int)) : CheckResult :=
  ensure (a.length == d && x.length == d && shape P m d) .badShape <|
  ensure (decide (0 < q)) .badDenominator <|
  ensure (decide (∀ j : Fin m, isum d (fun k => ent a k * mat P j k) ≤ α)) .pointBeyondPlane <|
  ensure (decide (α * q < isum d (fun k => ent a k * ent x k))) .queryNotSeparated .ok

/-- Kind 9: feasible solutions `x / qx` and `y / qy` of a linear program and its dual with equal values. -/
def checkLP (m n : Nat) (qx qy : Int) (b c x y : List Int) (A : List (List Int)) : CheckResult :=
  ensure (b.length == m && c.length == n && x.length == n && y.length == m && shape A m n) .badShape <|
  ensure (decide (0 < qx ∧ 0 < qy)) .badDenominator <|
  ensure (decide ((∀ j : Fin n, 0 ≤ ent x j) ∧ ∀ i : Fin m, 0 ≤ ent y i)) .negativeWeight <|
  ensure (decide (∀ i : Fin m, rowDot (mat A) (ent (n := n) x) i ≤ ent b i * qx)) .primalInfeasible <|
  ensure (decide (∀ j : Fin n, ent c j * qy ≤ colSum (mat A) (ent (n := m) y) j)) .dualInfeasible <|
  ensure (decide (isum n (fun j => ent c j * ent x j) * qy = isum m (fun i => ent b i * ent y i) * qx)) .valueGap .ok

/-- Kind 10: a triangle of double area one. -/
def checkElementary (a b c : Pt) : CheckResult :=
  ensure (decide (orient a b c ≠ 0)) .degenerate <|
  ensure (decide ((orient a b c).natAbs = 1)) .notElementary .ok

/-- The sign conditions of `inTriangle_iff`, for either orientation. -/
def inTri (a b c p : Pt) : Bool :=
  let s : Int := if 0 < orient a b c then 1 else -1
  decide (0 ≤ s * orient a b p) && decide (0 ≤ s * orient b c p) && decide (0 ≤ s * orient c a p)

/-- Kind 11: a lattice point of a triangle that is not a corner. -/
def checkExtraPoint (a b c p : Pt) : CheckResult :=
  ensure (decide (orient a b c ≠ 0)) .degenerate <|
  ensure (inTri a b c p) .pointOutside <|
  ensure (p != a && p != b && p != c) .pointIsCorner .ok

/-- A partly built polygon. -/
structure State where
  /-- boundary cycle -/
  bd : List Pt
  /-- interior vertices -/
  int : List Pt
  /-- triangles -/
  ts : List Tri

/-- A verdict with a value. -/
inductive Outcome where
  | good (s : State)
  | bad (c : FaultCode)

/-- Continue when the test succeeds. -/
def Outcome.need (b : Bool) (c : FaultCode) (k : Outcome) : Outcome :=
  match b with
  | true => k
  | false => .bad c

/-- One gluing step: turn the boundary cycle by `r`, then glue a triangle to one edge (`[r, 0, x, y]` with the
new corner `(x, y)`) or to two edges (`[r, 1]`). -/
def step (s : State) : List Int → Outcome
  | [r, 0, x, y] =>
    match s.bd.drop (r.toNat % (s.bd.length + 1)) ++ s.bd.take (r.toNat % (s.bd.length + 1)) with
    | a :: b :: L =>
      .need (decide (orient b a ⟨x, y⟩ = 1)) .notUnitTriangle <|
      .need (decide (⟨x, y⟩ ∉ L ++ s.int)) .vertexRepeated <|
      .need (s.ts.all fun t => beyond t (b, a, ⟨x, y⟩) || beyond (b, a, ⟨x, y⟩) t) .trianglesOverlap <|
      .good ⟨b :: L ++ [a, ⟨x, y⟩], s.int, s.ts ++ [(b, a, ⟨x, y⟩)]⟩
    | _ => .bad .badStep
  | [r, 1] =>
    match s.bd.drop (r.toNat % (s.bd.length + 1)) ++ s.bd.take (r.toNat % (s.bd.length + 1)) with
    | a :: b :: c :: L =>
      .need (decide (orient c b a = 1)) .notUnitTriangle <|
      .need (s.ts.all fun t => beyond t (c, b, a) || beyond (c, b, a) t) .trianglesOverlap <|
      .good ⟨c :: L ++ [a], b :: s.int, s.ts ++ [(c, b, a)]⟩
    | _ => .bad .badStep
  | _ => .bad .badStep

/-- All gluing steps. -/
def run : State → List (List Int) → Outcome
  | s, [] => .good s
  | s, l :: ls => match step s l with
    | .good s' => run s' ls
    | .bad c => .bad c

/-- Kind 12: a triangulated polygon with the boundary cycle `(xs, ys)`, double area `a2` and `i` interior
lattice points. -/
def checkPick (a2 i : Int) (xs ys : List Int) (a b c : Pt) (steps : List (List Int)) : CheckResult :=
  ensure (xs.length == ys.length) .badShape <|
  ensure (decide (steps.length ≤ 40)) .badSize <|
  ensure (decide (orient a b c = 1)) .notUnitTriangle <|
  match run ⟨[a, b, c], [], [(a, b, c)]⟩ steps with
  | .bad f => .fault f
  | .good s =>
    ensure (s.bd == List.zipWith Pt.mk xs ys) .boundaryMismatch <|
    ensure (decide (shoelace s.bd = a2)) .areaMismatch <|
    ensure (decide ((s.int.length : Int) = i)) .interiorMismatch .ok

/-- Kind 13: Reeve's tetrahedron with parameter `r`, its lattice point counts and its six-fold volume. -/
def checkReeve (r i b v : Int) : CheckResult :=
  ensure (decide (1 ≤ r)) .badParameter <|
  ensure (decide (vol6 (reeve r) = v)) .volumeMismatch <|
  ensure (decide (i = 0 ∧ b = 4)) .countMismatch .ok

/-- The point in row `i`. -/
def ptAt (P : List (List Int)) (i : Nat) : Pt := ⟨(P.getD i []).getD 0 0, (P.getD i []).getD 1 0⟩

/-- Kind 14: the convex hull of `m` points of the plane as a cycle of `k` of them, with its double area. -/
def checkHull (m k : Nat) (a2 : Int) (idx : List Int) (P : List (List Int)) : CheckResult :=
  ensure (idx.length == k && shape P m 2) .badShape <|
  ensure (decide (3 ≤ k)) .tooFewSets <|
  ensure (decide (∀ i : Fin k, 0 ≤ ent idx i ∧ ent idx i < m)) .indexRange <|
  ensure (decide (∀ i : Fin k, 0 < orient (ptAt P (ent idx i).toNat) (ptAt P (ent idx (nxt i)).toNat)
    (ptAt P (ent idx (nxt (nxt i))).toNat))) .notLeftTurn <|
  ensure (decide (∀ (i : Fin k) (j : Fin m), 0 ≤ orient (ptAt P (ent idx i).toNat) (ptAt P (ent idx (nxt i)).toNat)
    (ptAt P j.1))) .pointOutsideHull <|
  ensure (decide (shoelace (idx.map fun i => ptAt P i.toNat) = a2)) .areaMismatch .ok


/-- **The checker.** -/
def check (p : CertPkg) : CheckResult :=
  match p.kind with
  | 1 => match p.fields with
    | [d, m] :: l :: r :: P => ensure (sizes [d, m]) .badSize <| checkRadon d.toNat m.toNat l r P
    | _ => .fault .badArity
  | 2 => match p.fields with
    | [d, m] :: s :: α :: M => ensure (sizes [d, m]) .badSize <|
        checkNoRadon d.toNat m.toNat s α (M.take m.toNat) (M.drop m.toNat)
    | _ => .fault .badArity
  | 3 => match p.fields with
    | [d, m, k, q] :: x :: idx :: l :: P => ensure (sizes [d, m, k]) .badSize <|
        checkCaratheodory d.toNat m.toNat k.toNat q x idx l P
    | _ => .fault .badArity
  | 4 => match p.fields with
    | [d, n] :: b :: q :: M => ensure (sizes [d, n]) .badSize <|
        checkHelly d.toNat n.toNat b q (M.take n.toNat) (M.drop n.toNat)
    | _ => .fault .badArity
  | 5 => match p.fields with
    | [d, n] :: b :: q :: y :: M => ensure (sizes [d, n]) .badSize <|
        checkHellySharp d.toNat n.toNat b q y (M.take n.toNat) (M.drop n.toNat)
    | _ => .fault .badArity
  | 6 => match p.fields with
    | [m, n, q] :: b :: x :: A => ensure (sizes [m, n]) .badSize <| checkFarkasPrimal m.toNat n.toNat q b x A
    | _ => .fault .badArity
  | 7 => match p.fields with
    | [m, n] :: b :: y :: A => ensure (sizes [m, n]) .badSize <| checkFarkasDual m.toNat n.toNat b y A
    | _ => .fault .badArity
  | 8 => match p.fields with
    | [d, m, q, α] :: a :: x :: P => ensure (sizes [d, m]) .badSize <| checkSeparation d.toNat m.toNat q α a x P
    | _ => .fault .badArity
  | 9 => match p.fields with
    | [m, n, qx, qy] :: b :: c :: x :: y :: A => ensure (sizes [m, n]) .badSize <|
        checkLP m.toNat n.toNat qx qy b c x y A
    | _ => .fault .badArity
  | 10 => match p.fields with
    | [[ax, ay, bx, by', cx, cy]] => checkElementary ⟨ax, ay⟩ ⟨bx, by'⟩ ⟨cx, cy⟩
    | _ => .fault .badArity
  | 11 => match p.fields with
    | [[ax, ay, bx, by', cx, cy], [px, py]] => checkExtraPoint ⟨ax, ay⟩ ⟨bx, by'⟩ ⟨cx, cy⟩ ⟨px, py⟩
    | _ => .fault .badArity
  | 12 => match p.fields with
    | [a2, i] :: xs :: ys :: [ax, ay, bx, by', cx, cy] :: steps =>
        checkPick a2 i xs ys ⟨ax, ay⟩ ⟨bx, by'⟩ ⟨cx, cy⟩ steps
    | _ => .fault .badArity
  | 13 => match p.fields with
    | [[r, i, b, v]] => checkReeve r i b v
    | _ => .fault .badArity
  | 14 => match p.fields with
    | [m, k, a2] :: idx :: P => ensure (sizes [m, k]) .badSize <| checkHull m.toNat k.toNat a2 idx P
    | _ => .fault .badArity
  | _ => .fault .unknownKind

end DiscreteGeometryConvexity
