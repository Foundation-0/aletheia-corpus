import CodingHomology.Checker
/-
Certificates as untyped data with the content of a JSON text. `Raw.verdict` answers accepted, rejected or refused, with
the same reasons in the same order as the Python checker. An accepted input proves its claim.
-/
namespace CodingHomology

/-- The content of a JSON value. `decimal` stands for any number that is not written as an integer. -/
inductive Raw where
  | null
  | bool (b : Bool)
  | int (z : Int)
  | text (s : String)
  | decimal
  | list (l : List Raw)
  | obj (l : List (String × Raw))

/-- A list of integers. -/
def Raw.cells (l : List Int) : Raw := .list (l.map .int)

/-- Why an input is refused. -/
inductive Reason where
  | floatNumber | duplicateKey | notObject | unknownKind | missingField | unknownField
  | badShape | badNatural | badInteger | badDigit | badBoolean | unknownWord | tooLarge
  deriving DecidableEq, Repr

inductive Verdict where
  | accepted
  | rejected (tags : List Tag)
  | refused (why : Reason)
  deriving DecidableEq, Repr

abbrev Read := Except Reason

/-- The number with the given binary digits, the lowest first. -/
def number : List Nat → Nat
  | [] => 0
  | a :: l => a % 2 + 2 * number l

/-- Reading and writing agree: bit `i` of the number is digit `i` of the list. -/
theorem number_testBit (l : List Nat) (i : Nat) : (number l).testBit i = decide (l.getD i 0 % 2 = 1) := by
  induction l generalizing i with
  | nil => exact Nat.zero_testBit i
  | cons a l ih =>
    unfold number
    cases i with
    | zero => rw [Nat.testBit_zero, show (a % 2 + 2 * number l) % 2 = a % 2 by omega]; rfl
    | succ i => rw [Nat.testBit_succ, show (a % 2 + 2 * number l) / 2 = number l by omega, ih]; rfl

namespace Raw

mutual
/-- The first number that is not an integer, or the first object with a repeated key. -/
def problem : Raw → Option Reason
  | .decimal => some .floatNumber
  | .list l => problems l
  | .obj l => (fieldProblems l).or (if (l.map Prod.fst).Nodup then none else some .duplicateKey)
  | _ => none
def problems : List Raw → Option Reason
  | [] => none
  | x :: l => x.problem.or (problems l)
def fieldProblems : List (String × Raw) → Option Reason
  | [] => none
  | (_, x) :: l => x.problem.or (fieldProblems l)
end

/-! ### Values -/

/-- A natural number up to 64. -/
def natural : Raw → Read Nat
  | .int z => if z < 0 then .error .badNatural else if 64 < z then .error .tooLarge else .ok z.toNat
  | _ => .error .badNatural

/-- A natural number up to `10 ^ 9`, for counts. -/
def quantity : Raw → Read Nat
  | .int z => if z < 0 then .error .badNatural else if 10 ^ 9 < z then .error .tooLarge else .ok z.toNat
  | _ => .error .badNatural

/-- An integer between -64 and 64. -/
def integer : Raw → Read Int
  | .int z => if 64 < z.natAbs then .error .tooLarge else .ok z
  | _ => .error .badInteger

/-- A digit below `b`. -/
def digit (b : Nat) : Raw → Read Nat
  | .int z => if 0 ≤ z ∧ z < b then .ok z.toNat else .error .badDigit
  | _ => .error .badDigit

def boolean : Raw → Read Bool
  | .bool b => .ok b
  | _ => .error .badBoolean

def ceiling : Raw → Read Ceiling
  | .text "singleton" => .ok .singleton
  | .text "hamming" => .ok .hamming
  | .text "plotkin" => .ok .plotkin
  | _ => .error .unknownWord

def base : Raw → Read Base
  | .int 2 => .ok .two
  | .int 3 => .ok .three
  | _ => .error .unknownWord

/-- The number of digits for a field. -/
def digits : Base → Nat
  | .two => 2
  | .three => 3

/-- Read all items, from the first to the last. -/
def each {α : Type} (item : Raw → Read α) : List Raw → Read (List α)
  | [] => .ok []
  | x :: l => do
    let a ← item x
    let r ← each item l
    return a :: r

/-- A list with at most 32 items. -/
def listing {α : Type} (item : Raw → Read α) : Raw → Read (List α)
  | .list l => if 32 < l.length then .error .tooLarge else each item l
  | _ => .error .badShape

/-- Go on only if `b` holds. -/
def shape (b : Bool) : Read Unit := if b then .ok () else .error .badShape

/-- Go on only if the work stays small. -/
def limit (b : Bool) : Read Unit := if b then .ok () else .error .tooLarge

/-- At least one row and one column, and rows of equal length. The answer is that length. -/
def width {α : Type} (t : List (List α)) : Read Nat := do
  let n := (t.headD []).length
  shape (0 < n && t.all fun r => r.length == n)
  return n

/-- A matrix of zeros and ones: the number of columns, and the rows as numbers. -/
def wide (x : Raw) : Read (Nat × List Nat) := do
  let t ← x.listing (listing (digit 2))
  let n ← width t
  return (n, t.map number)

/-- A matrix of zeros and ones with `n` columns and at least one row. -/
def fit (n : Nat) (x : Raw) : Read (List Nat) := do
  let t ← x.listing (listing (digit 2))
  shape (0 < t.length && t.all fun r => r.length == n)
  return t.map number

/-- A vector of zeros and ones of length `n`. -/
def vector (n : Nat) (x : Raw) : Read Nat := do
  let l ← x.listing (digit 2)
  shape (l.length == n)
  return number l

/-- A small matrix over a field with 2 or 3 elements. -/
def small (b : Base) (x : Raw) : Read (Nat × List (List Nat)) := do
  let t ← x.listing (listing (digit (digits b)))
  let n ← width t
  limit (n ≤ 7 && t.length ≤ 4)
  return (n, t)

/-! ### Certificates -/

/-- The fields of a certificate. -/
abbrev Fields := List (String × Raw)

def field (c : Fields) (name : String) : Raw := (c.lookup name).getD .null

/-- A distance for which all lighter vectors can be visited. -/
def reach (n : Nat) (x : Raw) : Read Nat := do
  let d ← x.natural
  limit (ballOf n (d - 1) ≤ 4096)
  return d

def readCode (c : Fields) : Read Certificate := do
  let (n, checks) ← (field c "checks").wide
  let dimension ← (field c "dimension").natural
  let distance ← (field c "distance").reach n
  let word ← (field c "word").vector n
  return .code ⟨n, checks, dimension, distance, word⟩

def readDual (c : Fields) : Read Certificate := do
  let (n, generators) ← (field c "generators").wide
  let checks ← (field c "checks").fit n
  return .dual ⟨n, generators, checks⟩

def readSelfDual (c : Fields) : Read Certificate := do
  let (n, generators) ← (field c "generators").wide
  return .selfDual ⟨n, generators⟩

def readWeights (c : Fields) : Read Certificate := do
  let (n, generators) ← (field c "generators").wide
  limit (n ≤ 16 && generators.length ≤ 6)
  let weights ← (field c "weights").listing quantity
  shape (weights.length == n + 1)
  let dualWeights ← (field c "dualWeights").listing quantity
  shape (dualWeights.length == n + 1)
  return .weights ⟨n, generators, weights, dualWeights⟩

def readDecode (c : Fields) : Read Certificate := do
  let (n, checks) ← (field c "checks").wide
  let received ← (field c "received").vector n
  let error ← (field c "error").vector n
  limit (ballOf n (pop n error - 1) ≤ 4096)
  return .decode ⟨n, checks, received, error⟩

def readPerfect (c : Fields) : Read Certificate := do
  let (n, checks) ← (field c "checks").wide
  let radius ← (field c "radius").natural
  limit (checks.length ≤ 12 && ballOf n radius ≤ 4096)
  return .perfect ⟨n, checks, radius⟩

def readOptimal (c : Fields) : Read Certificate := do
  let length ← (field c "length").natural
  let distance ← (field c "distance").natural
  let words ← (field c "words").fit length
  let bound ← (field c "bound").ceiling
  return .optimal ⟨length, distance, words, bound⟩

def readExcluded (c : Fields) : Read Certificate := do
  let length ← (field c "length").natural
  let dimension ← (field c "dimension").natural
  let distance ← (field c "distance").natural
  let bound ← (field c "bound").ceiling
  return .excluded ⟨length, dimension, distance, bound⟩

def readMaximal (c : Fields) : Read Certificate := do
  let length ← (field c "length").natural
  limit (length ≤ 8)
  let distance ← (field c "distance").natural
  let words ← (field c "words").fit length
  return .maximal ⟨length, distance, words⟩

def readComplex (c : Fields) : Read Certificate := do
  let (n, X) ← (field c "X").wide
  let Z ← (field c "Z").fit n
  let dimension ← (field c "dimension").natural
  return .complex ⟨n, X, Z, dimension⟩

def readDistance (c : Fields) : Read Certificate := do
  let (n, X) ← (field c "X").wide
  let Z ← (field c "Z").fit n
  let dimension ← (field c "dimension").natural
  let cycleDistance ← (field c "cycleDistance").reach n
  let cocycleDistance ← (field c "cocycleDistance").reach n
  let cycle ← (field c "cycle").vector n
  let cocycle ← (field c "cocycle").vector n
  return .distance ⟨n, X, Z, dimension, cycleDistance, cocycleDistance, cycle, cocycle⟩

def readNontrivial (c : Fields) : Read Certificate := do
  let (n, X) ← (field c "X").wide
  let Z ← (field c "Z").fit n
  let cycle ← (field c "cycle").vector n
  return .nontrivial ⟨n, X, Z, cycle⟩

def readFilling (c : Fields) : Read Certificate := do
  let (n, Z) ← (field c "Z").wide
  let vector ← (field c "vector").vector n
  let filling ← (field c "filling").vector Z.length
  return .filling ⟨n, Z, vector, filling⟩

def readBasis (c : Fields) : Read Certificate := do
  let (n, X) ← (field c "X").wide
  let Z ← (field c "Z").fit n
  let cycles ← (field c "cycles").fit n
  return .basis ⟨n, X, Z, cycles⟩

def readClash (c : Fields) : Read Certificate := do
  let (n, X) ← (field c "X").wide
  let Z ← (field c "Z").fit n
  let row ← (field c "row").natural
  let other ← (field c "other").natural
  return .clash ⟨n, X, Z, row, other⟩

def readProduct (c : Fields) : Read Certificate := do
  let (width, first) ← (field c "first").wide
  let (otherWidth, second) ← (field c "second").wide
  let n := width * otherWidth + first.length * second.length
  limit (n ≤ 32)
  let X ← (field c "X").fit n
  let Z ← (field c "Z").fit n
  let dimension ← (field c "dimension").natural
  return .product ⟨width, first, otherWidth, second, X, Z, dimension⟩

def readFourCycle (c : Fields) : Read Certificate := do
  let (n, checks) ← (field c "checks").wide
  let row ← (field c "row").natural
  let other ← (field c "other").natural
  let place ← (field c "place").natural
  let otherPlace ← (field c "otherPlace").natural
  return .fourCycle ⟨n, checks, row, other, place, otherPlace⟩

def readOneRound (c : Fields) : Read Certificate := do
  let (n, checks) ← (field c "checks").wide
  let errors ← (field c "errors").natural
  return .oneRound ⟨n, checks, errors⟩

def readStall (c : Fields) : Read Certificate := do
  let (n, checks) ← (field c "checks").wide
  let distance ← (field c "distance").reach n
  let error ← (field c "error").vector n
  return .stall ⟨n, checks, distance, error⟩

def readUniform (c : Fields) : Read Certificate := do
  let field' ← (field c "field").base
  let (n, matrix) ← (field c "matrix").small field'
  let rank ← (field c "rank").natural
  return .uniform ⟨field', n, matrix, rank⟩

def readPlane (c : Fields) : Read Certificate := do
  let field' ← (field c "field").base
  let (n, matrix) ← (field c "matrix").small field'
  shape (n == 7)
  let allLines ← (field c "allLines").boolean
  return .plane ⟨field', matrix, allLines⟩

def readRegular (c : Fields) : Read Certificate := do
  let (n, binary) ← (field c "binary").small .two
  let (n', ternary) ← (field c "ternary").small .three
  shape (n' == n)
  return .regular ⟨n, binary, ternary⟩

def readMinor (c : Fields) : Read Certificate := do
  let matrix ← (field c "matrix").listing (listing integer)
  let n ← width matrix
  let rows ← (field c "rows").listing natural
  let columns ← (field c "columns").listing natural
  limit (rows.length ≤ 5)
  let determinant ← (field c "determinant").integer
  return .minor ⟨n, matrix, rows, columns, determinant⟩

/-- The kinds, with their fields and readers. -/
def kinds : List (String × List String × (Fields → Read Certificate)) := [
  ("code", ["checks", "dimension", "distance", "word"], readCode),
  ("dual", ["generators", "checks"], readDual),
  ("selfDual", ["generators"], readSelfDual),
  ("weights", ["generators", "weights", "dualWeights"], readWeights),
  ("decode", ["checks", "received", "error"], readDecode),
  ("perfect", ["checks", "radius"], readPerfect),
  ("optimal", ["length", "distance", "words", "bound"], readOptimal),
  ("excluded", ["length", "dimension", "distance", "bound"], readExcluded),
  ("maximal", ["length", "distance", "words"], readMaximal),
  ("complex", ["X", "Z", "dimension"], readComplex),
  ("distance", ["X", "Z", "dimension", "cycleDistance", "cocycleDistance", "cycle", "cocycle"], readDistance),
  ("nontrivial", ["X", "Z", "cycle"], readNontrivial),
  ("filling", ["Z", "vector", "filling"], readFilling),
  ("basis", ["X", "Z", "cycles"], readBasis),
  ("clash", ["X", "Z", "row", "other"], readClash),
  ("product", ["first", "second", "X", "Z", "dimension"], readProduct),
  ("fourCycle", ["checks", "row", "other", "place", "otherPlace"], readFourCycle),
  ("oneRound", ["checks", "errors"], readOneRound),
  ("stall", ["checks", "distance", "error"], readStall),
  ("uniform", ["field", "matrix", "rank"], readUniform),
  ("plane", ["field", "matrix", "allLines"], readPlane),
  ("regular", ["binary", "ternary"], readRegular),
  ("minor", ["matrix", "rows", "columns", "determinant"], readMinor)]

/-- Turn raw data into a certificate, or say why not. -/
def certificate : Raw → Read Certificate
  | .obj c =>
    match c.lookup "kind" with
    | some (.text kind) => match kinds.lookup kind with
      | some (fields, read) =>
        if !fields.all fun f => (c.lookup f).isSome then .error .missingField
        else if !c.all fun f => f.1 == "kind" || fields.contains f.1 then .error .unknownField
        else read c
      | none => .error .unknownKind
    | _ => .error .unknownKind
  | _ => .error .notObject

/-- The answer of the checker. -/
def verdict (x : Raw) : Verdict :=
  match x.problem with
  | some why => .refused why
  | none => match x.certificate with
    | .error why => .refused why
    | .ok c => match c.faults with
      | [] => .accepted
      | tags => .rejected tags

/-- **From raw input to claim.** Whatever is accepted is a certificate whose claim holds. -/
theorem accepted_claim {x : Raw} (h : x.verdict = .accepted) : ∃ c, x.certificate = .ok c ∧ c.Claim := by
  unfold verdict at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i c hc
      split at h
      · rename_i hf; exact ⟨c, hc, Certificate.sound hf⟩
      · cases h

/-- A rejected input could be read, and the answer is its list of faults, which is not empty. -/
theorem rejected_faults {x : Raw} {tags : List Tag} (h : x.verdict = .rejected tags) :
    tags ≠ [] ∧ ∃ c, x.certificate = .ok c ∧ c.faults = tags := by
  unfold verdict at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i c hc
      split at h
      · cases h
      · rename_i hne
        cases h
        exact ⟨fun e => hne e, c, hc, rfl⟩

end Raw

end CodingHomology
