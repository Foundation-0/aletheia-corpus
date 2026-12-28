import CombinatorialGames.NimberField
import CombinatorialGames.WythoffBeatty

/-!
# The certificate checker

A certificate is a tag and a list of integer lists. `check` returns `none` when it accepts and a
named fault otherwise. The meaning of an accepted certificate is proved in `Certificates.lean`.
-/

namespace CombinatorialGames

/-- A raw certificate, before any validation. -/
structure Cert where
  /-- The kind, as a number from 1 to 8. -/
  tag : Nat
  /-- The integer payload. -/
  fields : List (List Int)

/-- Why a certificate is refused. -/
inductive Fault where
  | unknownKind | badArity | badShape | outOfRange
  | xorMismatch | moveMissing | moveForbidden | moveIllegal | moveNotWinning
  | sumMismatch | productMismatch | inverseMismatch
  | factorOutsideBlock | noEscape
  | valueMismatch | periodNotLeast | preperiodNotLeast
  | beattyMismatch | partnerMismatch | notCold | targetNotCold
  | orderMismatch | dyadicSumMismatch | gapMismatch
  | switchNotPositive | switchMismatch
  deriving DecidableEq

/-- The numeric code shared with the Python verifier. -/
def Fault.code : Fault → Nat
  | unknownKind => 1 | badArity => 2 | badShape => 3 | outOfRange => 4
  | xorMismatch => 10 | moveMissing => 11 | moveForbidden => 12 | moveIllegal => 13
  | moveNotWinning => 14
  | sumMismatch => 20 | productMismatch => 21 | inverseMismatch => 22
  | factorOutsideBlock => 30 | noEscape => 31
  | valueMismatch => 40 | periodNotLeast => 41 | preperiodNotLeast => 42
  | beattyMismatch => 50 | partnerMismatch => 51 | notCold => 52 | targetNotCold => 53
  | orderMismatch => 60 | dyadicSumMismatch => 61 | gapMismatch => 70
  | switchNotPositive => 80 | switchMismatch => 81

/-- The code of a verdict; zero means accepted. -/
def verdictCode : Option Fault → Nat
  | none => 0
  | some f => f.code

theorem verdictCode_eq_zero {v : Option Fault} : verdictCode v = 0 ↔ v = none := by
  cases v with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some f => exact ⟨fun h => (by cases f <;> cases h), fun h => (by cases h)⟩

/-- All entries lie between zero and the bound. -/
def inRange (bound : Nat) (l : List Int) : Bool :=
  l.all fun z => decide (0 ≤ z) && decide (z < (bound : Int))

/-- The natural numbers behind a list that passed `inRange`. -/
def nats (l : List Int) : List Nat := l.map Int.toNat

/-! ## One checker per kind -/

/-- Heaps, claimed XOR, and a winning move or nothing. -/
def checkNim (heaps : List Nat) (s : Nat) : List Nat → Option Fault
  | [] => if IGame.xorSum heaps ≠ s then some .xorMismatch
      else if s ≠ 0 then some .moveMissing else none
  | [i, m] => if IGame.xorSum heaps ≠ s then some .xorMismatch
      else if s = 0 then some .moveForbidden
      else if ¬ m < heaps.getD i 0 then some .moveIllegal
      else if IGame.xorSum (heaps.set i m) ≠ 0 then some .moveNotWinning else none
  | _ => some .badShape

/-- Two elements of the block of level `k`, their sum, their product, the inverse of the first. -/
def checkField (k a b s p i : Nat) : Option Fault :=
  if ¬ (a < 2 ^ 2 ^ k ∧ b < 2 ^ 2 ^ k) then some .outOfRange
  else if a ^^^ b ≠ s then some .sumMismatch
  else if mulF k a b ≠ p then some .productMismatch
  else if ¬ ((a = 0 ∧ i = 0) ∨ (a ≠ 0 ∧ i < 2 ^ 2 ^ k ∧ mulF k a i = 1)) then
    some .inverseMismatch
  else none

/-- Two numbers below `2 ^ m` whose product is not below `2 ^ m`. -/
def checkEscape (m x y p : Nat) : Option Fault :=
  if ¬ (x < 2 ^ m ∧ y < 2 ^ m) then some .factorOutsideBlock
  else if mulF 5 x y ≠ p then some .productMismatch
  else if p < 2 ^ m then some .noEscape
  else none

/-- The recursion for one position of a periodic table. -/
def recursionOk (S : List Nat) (pre p : Nat) (vals : List Nat) (n : Nat) : Bool :=
  periodicSeq pre p vals n == mex ((legal S n).map fun s => periodicSeq pre p vals (n - s))

/-- No shorter period fits the table. -/
def leastOk (pre p : Nat) (vals : List Nat) : Bool :=
  (List.range p).all fun q => q == 0 ||
    (List.range p).any fun i =>
      periodicSeq pre p vals (pre + i + q) != periodicSeq pre p vals (pre + i)

/-- Subtraction set, preperiod, period, and the table of the first `pre + p` values. -/
def checkPeriod (S : List Nat) (pre p : Nat) (vals : List Nat) : Option Fault :=
  if p = 0 ∨ vals.length ≠ pre + p then some .badShape
  else if ¬ (List.range (pre + listMax S + p)).all (recursionOk S pre p vals) then
    some .valueMismatch
  else if ¬ leastOk pre p vals then some .periodNotLeast
  else if pre ≠ 0 ∧ periodicSeq pre p vals (pre - 1 + p) = periodicSeq pre p vals (pre - 1) then
    some .preperiodNotLeast
  else none

/-- The integer test for `a = beattyPhi n`. -/
def phiOk (n a : Nat) : Bool :=
  decide (a * a ≤ a * n + n * n) && decide ((a + 1) * n + n * n < (a + 1) * (a + 1))

/-- The golden-ratio test for a cold pair. -/
def coldOk (x y : Nat) : Bool := if x ≤ y then phiOk (y - x) x else phiOk (x - y) y

/-- The test for a legal Wythoff move. -/
def wythoffMoveOk (x y x' y' : Nat) : Bool :=
  (decide (x' < x) && decide (y' = y)) || (decide (x' = x) && decide (y' < y)) ||
    (decide (x' < x) && decide (x - x' = y - y') && decide (y' < y))

/-- One term of the Wythoff sequences, and a position with its status. -/
def checkWythoff (n a b x y : Nat) : List Nat → Option Fault
  | [] => if ¬ phiOk n a then some .beattyMismatch else if b ≠ a + n then some .partnerMismatch
      else if ¬ coldOk x y then some .notCold else none
  | [x', y'] => if ¬ phiOk n a then some .beattyMismatch
      else if b ≠ a + n then some .partnerMismatch
      else if ¬ wythoffMoveOk x y x' y' then some .moveIllegal
      else if ¬ coldOk x' y' then some .targetNotCold else none
  | _ => some .badShape

/-- `k * 2 ^ n`, with the power computed on natural numbers. -/
def scale (k : Int) (n : Nat) : Int := k * ((2 ^ n : Nat) : Int)

/-- The sign of a comparison: `-1`, `0` or `1`. -/
def sign (a b : Int) : Int := if a < b then -1 else if b < a then 1 else 0

/-- Two dyadics, their order, and their sum. -/
def checkDyadic (k1 : Int) (n1 : Nat) (k2 : Int) (n2 : Nat) (c ks : Int) (ns : Nat) :
    Option Fault :=
  if sign (scale k1 n2) (scale k2 n1) ≠ c then some .orderMismatch
  else if scale (scale k1 n2 + scale k2 n1) ns ≠ scale ks (n1 + n2) then some .dyadicSumMismatch
  else none

/-- The order between `m` copies of up and a dyadic with numerator `k`. -/
def gapSign (m : Nat) (k : Int) : Int :=
  if 0 < k then -1 else if k < 0 then 1 else if m = 0 then 0 else 1

/-- A finite multiple of up against a dyadic. -/
def checkGap (m : Nat) (k c : Int) : Option Fault :=
  if gapSign m k ≠ c then some .gapMismatch else none

/-- The relation between `±x` and `y`; zero means fuzzy. -/
def switchSign (x y : Int) : Int := if x < y then -1 else if y < -x then 1 else 0

/-- A switch against a dyadic. -/
def checkSwitch (k : Int) (n : Nat) (l : Int) (e : Nat) (c : Int) : Option Fault :=
  if ¬ 0 < k then some .switchNotPositive
  else if switchSign (scale k e) (scale l n) ≠ c then some .switchMismatch
  else none

/-- Nim positions. Checks the shape and the ranges first. -/
def runNim : List (List Int) → Option Fault
  | [h, [s], mv] =>
    if inRange (2 ^ 64) (s :: h ++ mv) && decide (h.length ≤ 64)
    then checkNim (nats h) s.toNat (nats mv) else some .outOfRange
  | [_, _, _] => some .badShape
  | _ => some .badArity

/-- Operations in a nimber field. Checks the shape and the ranges first. -/
def runField : List (List Int) → Option Fault
  | [[k], [a, b], [s, p, i]] =>
    if inRange 5 [k] && inRange (2 ^ 64) [a, b, s, p, i]
    then checkField k.toNat a.toNat b.toNat s.toNat p.toNat i.toNat else some .outOfRange
  | [_, _, _] => some .badShape
  | _ => some .badArity

/-- Products that leave a block. Checks the shape and the ranges first. -/
def runEscape : List (List Int) → Option Fault
  | [[m], [x, y, p]] =>
    if inRange 33 [m] && inRange (2 ^ 64) [x, y, p]
    then checkEscape m.toNat x.toNat y.toNat p.toNat else some .outOfRange
  | [_, _] => some .badShape
  | _ => some .badArity

/-- Periods of subtraction games. Checks the shape and the ranges first. -/
def runPeriod : List (List Int) → Option Fault
  | [S, [pre, p], vals] =>
    if inRange 25 S && inRange 65 [pre, p] && inRange 65 vals
    then checkPeriod (nats S) pre.toNat p.toNat (nats vals) else some .outOfRange
  | [_, _, _] => some .badShape
  | _ => some .badArity

/-- Wythoff terms and positions. Checks the shape and the ranges first. -/
def runWythoff : List (List Int) → Option Fault
  | [[n, a, b], [x, y], mv] =>
    if inRange (2 ^ 256) ([n, a, b, x, y] ++ mv)
    then checkWythoff n.toNat a.toNat b.toNat x.toNat y.toNat (nats mv) else some .outOfRange
  | [_, _, _] => some .badShape
  | _ => some .badArity

/-- Order and sum of dyadic games. Checks the shape and the ranges first. -/
def runDyadic : List (List Int) → Option Fault
  | [[k1, n1], [k2, n2], [s], [ks, ns]] =>
    if inRange 129 [n1, n2, ns]
    then checkDyadic k1 n1.toNat k2 n2.toNat s ks ns.toNat else some .outOfRange
  | [_, _, _, _] => some .badShape
  | _ => some .badArity

/-- Multiples of up against dyadics. Checks the shape and the ranges first. -/
def runGap : List (List Int) → Option Fault
  | [[m], [k, n], [s]] =>
    if inRange (2 ^ 64) [m] && inRange 129 [n] then checkGap m.toNat k s else some .outOfRange
  | [_, _, _] => some .badShape
  | _ => some .badArity

/-- Switches against dyadics. Checks the shape and the ranges first. -/
def runSwitch : List (List Int) → Option Fault
  | [[k, n], [l, e], [s]] =>
    if inRange 129 [n, e] then checkSwitch k n.toNat l e.toNat s else some .outOfRange
  | [_, _, _] => some .badShape
  | _ => some .badArity

/-- **The verifier.** -/
def check (c : Cert) : Option Fault :=
  match c.tag with
  | 1 => runNim c.fields
  | 2 => runField c.fields
  | 3 => runEscape c.fields
  | 4 => runPeriod c.fields
  | 5 => runWythoff c.fields
  | 6 => runDyadic c.fields
  | 7 => runGap c.fields
  | 8 => runSwitch c.fields
  | _ => some .unknownKind

end CombinatorialGames
