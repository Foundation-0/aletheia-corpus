import FiniteFieldsCyclotomy.Lists

/-!
# The certificate checker

A certificate is a kind, a list of natural numbers, and a list of integer lists. `check` accepts it
or names one fault. `Soundness.lean` proves what an accepted certificate means. The Python program
`src/verify.py` implements the same rules a second time.

A polynomial is stored as its coefficients with the constant term first. An element of
`F_p[x] / (P)` is stored as a polynomial with fewer coefficients than `P`.
-/

namespace FiniteFieldsCyclotomy

/-- A raw certificate. -/
structure CertPkg where
  /-- The kind, from 1 to 15. -/
  kind : Nat
  /-- The numbers. -/
  nums : List Nat
  /-- The lists. -/
  data : List (List Int)

/-- The reasons for refusing a certificate. -/
inductive FaultCode where
  | unknownKind | badArity | badShape | outOfRange | tooLarge | notPrime | badParameter
  | notMonic | reducible | productMismatch | reducibleFactor | degreeMismatch
  | zeroElement | powerNotOne | orderTooSmall | badPrimeList
  | notARoot | orbitTooShort | notFixed
  | cyclotomicMismatch | coefficientMismatch | smallCoefficient | valueMismatch | notADivisor | dividesIndex
  | countMismatch
  | commutes | productNotZero | zeroFactor | normMismatch
  | bezoutMismatch | squareMismatch | constantFactor | splittingMismatch
  deriving DecidableEq

/-- The numeric codes shared with the Python program. -/
def FaultCode.code : FaultCode → Nat
  | unknownKind => 1 | badArity => 2 | badShape => 3 | outOfRange => 4 | tooLarge => 5 | notPrime => 6
  | badParameter => 7
  | notMonic => 10 | reducible => 11 | productMismatch => 12 | reducibleFactor => 13 | degreeMismatch => 14
  | zeroElement => 20 | powerNotOne => 21 | orderTooSmall => 22 | badPrimeList => 23
  | notARoot => 30 | orbitTooShort => 31 | notFixed => 32
  | cyclotomicMismatch => 40 | coefficientMismatch => 41 | smallCoefficient => 42 | valueMismatch => 43
  | notADivisor => 44 | dividesIndex => 45
  | countMismatch => 50
  | commutes => 60 | productNotZero => 61 | zeroFactor => 62 | normMismatch => 63
  | bezoutMismatch => 70 | squareMismatch => 71 | constantFactor => 72 | splittingMismatch => 73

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

/-! ## Common tests -/

/-- All coefficients lie in `0, …, p - 1`. -/
def inRange (p : Nat) (l : List Int) : Bool := l.all fun c => decide (0 ≤ c) && decide (c < p)

/-- `p` is a prime number up to 31. -/
def withPrime (p : Nat) (k : CheckResult) : CheckResult :=
  ensure (decide (p ≤ 31)) .tooLarge <|
  ensure (primeB p) .notPrime k

/-- The degree is at least 1 and small enough for trial division. -/
def withDegree (p n : Nat) (k : CheckResult) : CheckResult :=
  ensure (decide (1 ≤ n)) .badParameter <|
  ensure (decide (n ≤ 10) && decide (p ^ (n / 2) ≤ 128)) .tooLarge k

/-- `P` is a monic polynomial of degree `n`. -/
def withMonic (p n : Nat) (P : List Int) (k : CheckResult) : CheckResult :=
  ensure (P.length == n + 1) .badShape <|
  ensure (inRange p P) .outOfRange <|
  ensure (P.getD n 0 == 1) .notMonic k

/-- `P` is a monic irreducible polynomial of degree `n` over the field with `p` elements. -/
def withField (p n : Nat) (P : List Int) (k : CheckResult) : CheckResult :=
  withPrime p <|
  withDegree p n <|
  withMonic p n P <|
  ensure (irredB p n P) .reducible k

/-- `g` stands for an element of `F_p[x] / (P)` with `deg P = n`. -/
def withElement (p n : Nat) (g : List Int) (k : CheckResult) : CheckResult :=
  ensure (decide (g.length ≤ n)) .badShape <|
  ensure (inRange p g) .outOfRange k

/-- All entries are monic irreducible polynomials of degree at least 1. -/
def withFactors (p : Nat) : List (List Int) → CheckResult → CheckResult
  | [], k => k
  | P :: l, k =>
    ensure (decide (2 ≤ P.length)) .badShape <|
    withDegree p (P.length - 1) <|
    withMonic p (P.length - 1) P <|
    ensure (irredB p (P.length - 1) P) .reducibleFactor <|
    withFactors p l k

/-- The entry of the table for the divisor `d` of `n`. -/
def entry (n : Nat) (table : List (List Int)) (d : Nat) : List Int :=
  (((divisors n).zip table).lookup d).getD []

/-- The table lists the cyclotomic polynomials of the divisors of `n` in increasing order. -/
def withCyclotomic (n : Nat) (table : List (List Int)) (k : CheckResult) : CheckResult :=
  ensure (decide (1 ≤ n)) .badParameter <|
  ensure (decide (n ≤ 105)) .tooLarge <|
  ensure (table.length == (divisors n).length &&
    (divisors n).all fun d => (entry n table d).length == totient d + 1) .badShape <|
  ensure (table.all fun l => l.all fun c => decide (c.natAbs ≤ 1000)) .outOfRange <|
  ensure ((divisors n).all fun d => leq 0 (lprodL 0 ((divisors d).map (entry n table))) (xPowSubOne d))
    .cyclotomicMismatch k

/-! ## One checker for each kind -/

/-- Kind 1: `P` is irreducible of degree `n`, so `F_p[x] / (P)` is a field with `p^n` elements. -/
def checkIrreducible (p n : Nat) (P : List Int) : CheckResult := withField p n P .ok

/-- Kind 2: the factorisation of a monic polynomial `f`. -/
def checkFactorisation (p : Nat) (f : List Int) (l : List (List Int)) : CheckResult :=
  withPrime p <|
  ensure (decide (2 ≤ f.length)) .badShape <|
  ensure (decide (f.length ≤ 40)) .tooLarge <|
  withMonic p (f.length - 1) f <|
  withFactors p l <|
  ensure (leq p (lprodL p l) f) .productMismatch .ok

/-- Kind 3: the element `g` of `F_p[x] / (P)` has order `m`; `rs` lists the prime divisors of `m`. -/
def checkOrder (p n m : Nat) (P g rs : List Int) : CheckResult :=
  withField p n P <|
  withElement p n g <|
  ensure (!lzero p g) .zeroElement <|
  ensure (decide (1 ≤ m)) .badParameter <|
  ensure (decide (m ≤ 1023)) .tooLarge <|
  ensure (rs == (primeDivs m).map fun r : Nat => (r : Int)) .badPrimeList <|
  ensure (leq p (powmod p P n g 10 m) [1]) .powerNotOne <|
  ensure ((primeDivs m).all fun r => !leq p (powmod p P n g 10 (m / r)) [1]) .orderTooSmall .ok

/-- Kind 4: `M` is the minimal polynomial of `a`, and its degree `d` is the length of the orbit of `a`
under the Frobenius map. -/
def checkMinimal (p n d : Nat) (P a M : List Int) : CheckResult :=
  withField p n P <|
  withElement p n a <|
  ensure (decide (1 ≤ d)) .badParameter <|
  ensure (decide (d ≤ 10) && decide (p ^ d ≤ 1023)) .tooLarge <|
  withMonic p d M <|
  ensure (lzero p (evalmod p P n a M)) .notARoot <|
  ensure (leq p (powmod p P n a 10 (p ^ d)) a) .notFixed <|
  ensure ((List.range' 1 (d - 1)).all fun j => !leq p (powmod p P n a 10 (p ^ j)) a) .orbitTooShort .ok

/-- Kind 5: the cyclotomic polynomials of all divisors of `n`. -/
def checkCyclotomic (n : Nat) (table : List (List Int)) : CheckResult := withCyclotomic n table .ok

/-- Kind 6: a coefficient of `Φ_n` that is not `-1`, `0` or `1`. -/
def checkCoefficient (n k : Nat) (c : Int) (table : List (List Int)) : CheckResult :=
  withCyclotomic n table <|
  ensure ((entry n table n).getD k 0 == c) .coefficientMismatch <|
  ensure (decide (2 ≤ c.natAbs)) .smallCoefficient .ok

/-- Kind 7: there are `m` monic irreducible polynomials of degree `n` over the field with `p` elements. -/
def checkCount (p n m : Nat) : CheckResult :=
  withPrime p <|
  ensure (decide (1 ≤ n)) .badParameter <|
  ensure (decide (n ≤ 64)) .tooLarge <|
  ensure ((n : Int) * m == lsum (divisors n) fun d => mobiusB 7 (n / d) * ((p ^ d : Nat) : Int)) .countMismatch .ok

/-- Kind 8: the element `r` of `F_p[x] / (Q)` is a root of `P`, which gives an isomorphism from
`F_p[x] / (P)` to `F_p[x] / (Q)`. -/
def checkIsomorphism (p n : Nat) (P Q r : List Int) : CheckResult :=
  withField p n P <|
  withField p n Q <|
  withElement p n r <|
  ensure (lzero p (evalmod p Q n r P)) .notARoot .ok

/-- Kind 9: two `2 × 2` matrices over the field with `p` elements that do not commute, and two nonzero
matrices with product zero. -/
def checkMatrices (p : Nat) (A B C D : List Int) : CheckResult :=
  withPrime p <|
  ensure ([A, B, C, D].all fun l => l.length == 4) .badShape <|
  ensure ([A, B, C, D].all (inRange p)) .outOfRange <|
  ensure (!leq p (matMul p A B) (matMul p B A)) .commutes <|
  ensure (!lzero p C && !lzero p D) .zeroFactor <|
  ensure (lzero p (matMul p C D)) .productNotZero .ok
where
  /-- The entries of a product of two matrices. -/
  matMul (p : Nat) : List Int → List Int → List Int
    | [a, b, c, d], [a', b', c', d'] =>
      [(a * a' + b * c') % p, (a * b' + b * d') % p, (c * a' + d * c') % p, (c * b' + d * d') % p]
    | _, _ => []

/-- Kind 10: two quaternions with integer coordinates that do not commute; the first has norm `N`. -/
def checkQuaternions (N : Nat) (x y : List Int) : CheckResult :=
  ensure (x.length == 4 && y.length == 4) .badShape <|
  ensure ((x ++ y).all fun c => decide (c.natAbs ≤ 1000)) .outOfRange <|
  ensure (!cross x y) .commutes <|
  ensure (sumSq x == (N : Int)) .normMismatch .ok
where
  /-- Do the vector parts have cross product zero? -/
  cross : List Int → List Int → Bool
    | [_, b, c, d], [_, b', c', d'] => c * d' == d * c' && d * b' == b * d' && b * c' == c * b'
    | _, _ => true
  /-- The sum of the squares. -/
  sumSq : List Int → Int
    | [] => 0
    | a :: l => a * a + sumSq l

/-- Kind 11: `u f + v f' = 1`, so `f` has no repeated root in any extension. -/
def checkSeparable (p : Nat) (f u v : List Int) : CheckResult :=
  withPrime p <|
  ensure (decide (f.length ≤ 40) && decide (u.length ≤ 40) && decide (v.length ≤ 40)) .tooLarge <|
  ensure ([f, u, v].all (inRange p)) .outOfRange <|
  ensure (leq p (ladd p (lmul p u f) (lmul p v (lderiv p f))) [1]) .bezoutMismatch .ok

/-- Kind 12: `f = q² c` with a monic `q` that is not constant, so `gcd(f, f') ≠ 1`. -/
def checkInseparable (p : Nat) (f q c : List Int) : CheckResult :=
  withPrime p <|
  ensure (decide (f.length ≤ 40) && decide (q.length ≤ 40) && decide (c.length ≤ 40)) .tooLarge <|
  ensure ([f, q, c].all (inRange p)) .outOfRange <|
  ensure (decide (2 ≤ q.length)) .constantFactor <|
  ensure (q.getD (q.length - 1) 0 == 1) .notMonic <|
  ensure (leq p (lmul p (lmul p q q) c) f) .squareMismatch .ok

/-- Kind 13: the prime `r` divides `Φ_n(a)` and not `n`, so `r ≡ 1 (mod n)`. -/
def checkPrimeDivisor (n a r : Nat) (table : List (List Int)) : CheckResult :=
  withCyclotomic n table <|
  ensure (decide (a ≤ 1000) && decide (r ≤ 2000)) .tooLarge <|
  ensure (primeB r) .notPrime <|
  ensure (evalInt a (entry n table n) % r == 0) .notADivisor <|
  ensure (n % r != 0) .dividesIndex .ok

/-- Kind 14: `Φ_n(q) = v` for `n ≥ 2` and `q ≥ 2`, and then `v ≥ q + 1`. -/
def checkValue (n q v : Nat) (table : List (List Int)) : CheckResult :=
  ensure (decide (2 ≤ n) && decide (2 ≤ q)) .badParameter <|
  ensure (decide (q ≤ 1000)) .tooLarge <|
  withCyclotomic n table <|
  ensure (evalInt q (entry n table n) == (v : Int)) .valueMismatch .ok

/-- Kind 15: the complete list of the monic irreducible polynomials whose degree divides `n`. -/
def checkSplitting (p n : Nat) (l : List (List Int)) : CheckResult :=
  withPrime p <|
  ensure (decide (1 ≤ n)) .badParameter <|
  ensure (decide (n ≤ 10) && decide (p ^ n ≤ 128)) .tooLarge <|
  withFactors p l <|
  ensure (l.all fun P => n % (P.length - 1) == 0) .degreeMismatch <|
  ensure (leq p (lprodL p l) (xPowSubX (p ^ n))) .splittingMismatch .ok

/-- **The checker.** -/
def check (c : CertPkg) : CheckResult :=
  match c.kind with
  | 1 => match c.nums, c.data with
    | [p, n], [P] => checkIrreducible p n P
    | _, _ => .fault .badArity
  | 2 => match c.nums, c.data with
    | [p], f :: l => checkFactorisation p f l
    | _, _ => .fault .badArity
  | 3 => match c.nums, c.data with
    | [p, n, m], [P, g, rs] => checkOrder p n m P g rs
    | _, _ => .fault .badArity
  | 4 => match c.nums, c.data with
    | [p, n, d], [P, a, M] => checkMinimal p n d P a M
    | _, _ => .fault .badArity
  | 5 => match c.nums, c.data with
    | [n], table => checkCyclotomic n table
    | _, _ => .fault .badArity
  | 6 => match c.nums, c.data with
    | [n, k], [v] :: table => checkCoefficient n k v table
    | _, _ => .fault .badArity
  | 7 => match c.nums, c.data with
    | [p, n, m], [] => checkCount p n m
    | _, _ => .fault .badArity
  | 8 => match c.nums, c.data with
    | [p, n], [P, Q, r] => checkIsomorphism p n P Q r
    | _, _ => .fault .badArity
  | 9 => match c.nums, c.data with
    | [p], [A, B, C, D] => checkMatrices p A B C D
    | _, _ => .fault .badArity
  | 10 => match c.nums, c.data with
    | [N], [x, y] => checkQuaternions N x y
    | _, _ => .fault .badArity
  | 11 => match c.nums, c.data with
    | [p], [f, u, v] => checkSeparable p f u v
    | _, _ => .fault .badArity
  | 12 => match c.nums, c.data with
    | [p], [f, q, d] => checkInseparable p f q d
    | _, _ => .fault .badArity
  | 13 => match c.nums, c.data with
    | [n, a, r], table => checkPrimeDivisor n a r table
    | _, _ => .fault .badArity
  | 14 => match c.nums, c.data with
    | [n, q, v], table => checkValue n q v table
    | _, _ => .fault .badArity
  | 15 => match c.nums, c.data with
    | [p, n], l => checkSplitting p n l
    | _, _ => .fault .badArity
  | _ => .fault .unknownKind

end FiniteFieldsCyclotomy
