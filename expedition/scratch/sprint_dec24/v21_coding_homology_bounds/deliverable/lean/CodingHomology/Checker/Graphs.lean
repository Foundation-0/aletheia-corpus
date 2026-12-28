import CodingHomology.Checker.Complexes
/-
Certificates about Tanner graphs, bit flipping and matroids.
-/
namespace CodingHomology

/-- Two checks with two common places. -/
structure FourCycleCert where
  length : Nat
  checks : List Nat
  row : Nat
  other : Nat
  place : Nat
  otherPlace : Nat

namespace FourCycleCert
variable (c : FourCycleCert)

def faults : List Tag :=
  need (decide (c.row < c.checks.length ∧ c.other < c.checks.length ∧ c.place < c.length ∧ c.otherPlace < c.length)) .indexRange ++
  need (decide (c.row ≠ c.other ∧ c.place ≠ c.otherPlace) && ((c.checks.getD c.row 0 &&& c.checks.getD c.other 0).testBit c.place &&
    (c.checks.getD c.row 0 &&& c.checks.getD c.other 0).testBit c.otherPlace)) .notFourCycle

/-- The four entries form a cycle of length 4, so the girth is not 6 and the two checks have at least 2 common places. -/
def Claim : Prop :=
  ¬ GirthGe (grid c.length c.checks) 6 ∧ ∃ i j a b, FourCycle (grid c.length c.checks) i j a b ∧ i.val = c.row ∧ j.val = c.other ∧
    a.val = c.place ∧ b.val = c.otherPlace ∧ 2 ≤ overlap (grid c.length c.checks i) (grid c.length c.checks j)

theorem sound (h : c.faults = []) : c.Claim := by
  unfold faults at h
  rw [need_cons, need_nil, decide_eq_true_eq, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩ := h
  rw [getD_lt _ h1, getD_lt _ h2, Nat.testBit_and, Bool.and_eq_true] at h7 h8
  have e : ∀ {x j : Nat}, x.testBit j = true → (if x.testBit j then (1 : F2) else 0) ≠ 0 := fun h => by rw [ite_eq_left h]; decide
  have hij : (⟨c.row, h1⟩ : Fin c.checks.length) ≠ ⟨c.other, h2⟩ := fun e => h5 (congrArg Fin.val e)
  have h9 : FourCycle (grid c.length c.checks) ⟨c.row, h1⟩ ⟨c.other, h2⟩ ⟨c.place, h3⟩ ⟨c.otherPlace, h4⟩ :=
    ⟨hij, fun e => h6 (congrArg Fin.val e), e h7.1, e h8.1, e h7.2, e h8.2⟩
  have h10 := (fourCycle_iff _ hij).1 ⟨_, _, h9⟩
  refine ⟨fun hg => ?_, _, _, _, _, h9, rfl, rfl, rfl, rfl, h10⟩
  have := (girth_six_iff _).1 hg _ _ hij
  omega
end FourCycleCert

/-- No cycles of length 4, and every place in at least `2 errors` checks. -/
structure OneRoundCert where
  length : Nat
  checks : List Nat
  errors : Nat

namespace OneRoundCert
variable (c : OneRoundCert)

def faults : List Tag :=
  need (linearRows c.length c.checks) .sharedPlaces ++
  need (decide (∀ j : Fin c.length, 2 * c.errors ≤ degree (grid c.length c.checks) j)) .degreeTooSmall

/-- The girth is at least 6, and one round of bit flipping corrects every pattern of at most `errors` errors. -/
def Claim : Prop :=
  GirthGe (grid c.length c.checks) 6 ∧ ∀ w e, Ker (grid c.length c.checks) w → wt e ≤ c.errors →
    flip (grid c.length c.checks) (w + e) = w

theorem sound (h : c.faults = []) : c.Claim := by
  unfold faults at h
  rw [need_cons, need_nil, decide_eq_true_eq, linearRows_iff] at h
  exact ⟨h.1, fun w e hw he => one_round_word h.1 h.2 hw he⟩
end OneRoundCert

/-- An error that the code can correct and bit flipping cannot. -/
structure StallCert where
  length : Nat
  checks : List Nat
  distance : Nat
  error : Nat

namespace StallCert
variable (c : StallCert)

def faults : List Tag :=
  need (heavyWords c.length c.checks c.distance) .lighterWord ++
  (need (decide (2 * pop c.length c.error < c.distance)) .tooManyErrors ++
  need (decide (Stalled (grid c.length c.checks) (bits c.length c.error))) .notStalled)

/-- Flipping stops at the error with checks still failing, while the syndrome determines the error among all vectors of
at most the same weight. -/
def Claim : Prop :=
  let H := grid c.length c.checks
  let e := bits c.length c.error
  DistGe (Ker H) c.distance ∧ Stalled H e ∧ ∀ x, mv H x = mv H e → wt x ≤ wt e → x = e

theorem sound (h : c.faults = []) : c.Claim := by
  unfold faults at h
  rw [need_cons, need_cons, need_nil, decide_eq_true_eq, decide_eq_true_eq, pop_eq_wt] at h
  have h1 := heavyWords_sound h.1
  exact ⟨h1, h.2.2, fun x hx hw => syndrome_determines_error h1 (by omega) h.2.1 hx⟩
end StallCert

/-! ### Matroids -/

/-- A matrix over the field with 3 elements, or with 2, given by its entries. -/
def entries (K : Type) [Field K] (n : Nat) (rows : List (List Nat)) : Mat K rows.length n := fun i j =>
  if rows[i].getD j.val 0 = 0 then 0 else if rows[i].getD j.val 0 = 1 then 1 else -1

/-- The two fields of the certificates. -/
inductive Base where
  | two | three
  deriving DecidableEq, Repr

/-- The columns represent the uniform matroid of rank `rank`. -/
structure UniformCert where
  base : Base
  length : Nat
  matrix : List (List Nat)
  rank : Nat

namespace UniformCert
variable (c : UniformCert)

def holds (K : Type) [Field K] [DecidableEq K] : Bool :=
  decide (∀ s : Places c.length, (uniform c.rank c.length).Indep s ↔ IndepCols (entries K c.length c.matrix) s)

def faults : List Tag := need (match c.base with | .two => c.holds F2 | .three => c.holds F3) .notUniform

def Claim : Prop := match c.base with
  | .two => Represents (entries F2 c.length c.matrix) (uniform c.rank c.length)
  | .three => Represents (entries F3 c.length c.matrix) (uniform c.rank c.length)

theorem sound (h : c.faults = []) : c.Claim := by
  unfold faults at h
  unfold Claim
  rw [need_nil] at h
  split at h
  · exact (decide_eq_true_iff (p := ∀ s, (uniform c.rank c.length).Indep s ↔ IndepCols (entries F2 c.length c.matrix) s)).1 h
  · exact (decide_eq_true_iff (p := ∀ s, (uniform c.rank c.length).Indep s ↔ IndepCols (entries F3 c.length c.matrix) s)).1 h
end UniformCert

/-- The columns represent the Fano matroid, or the one without the last line. -/
structure PlaneCert where
  base : Base
  matrix : List (List Nat)
  allLines : Bool

namespace PlaneCert
variable (c : PlaneCert)

def holds (K : Type) [Field K] [DecidableEq K] : Bool :=
  if c.allLines then decide (∀ s, FanoIndep s ↔ IndepCols (entries K 7 c.matrix) s)
  else decide (∀ s, NonFanoIndep s ↔ IndepCols (entries K 7 c.matrix) s)

def faults : List Tag := need (match c.base with | .two => c.holds F2 | .three => c.holds F3) .notPlane

def plane : Matroid 7 := if c.allLines then fano else nonFano

def Claim : Prop := match c.base with
  | .two => Represents (entries F2 7 c.matrix) c.plane
  | .three => Represents (entries F3 7 c.matrix) c.plane

theorem holds_iff (K : Type) [Field K] [DecidableEq K] : c.holds K = true ↔ Represents (entries K 7 c.matrix) c.plane := by
  unfold holds plane
  split <;> exact decide_eq_true_iff

theorem sound (h : c.faults = []) : c.Claim := by
  unfold faults at h
  unfold Claim
  rw [need_nil] at h
  split at h <;> exact (c.holds_iff _).1 h

/-- An accepted certificate has all seven lines exactly over the field with two elements. -/
theorem field_decides (h : c.faults = []) : c.allLines = true ↔ c.base = .two := by
  have h1 := c.sound h
  unfold Claim plane at h1
  cases hb : c.base <;> cases hl : c.allLines <;> rw [hb, hl] at h1
  · exact absurd ⟨_, _, h1⟩ nonFano_not_binary
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  · exact absurd ⟨_, _, h1⟩ fano_not_ternary
end PlaneCert

/-- A binary and a ternary matrix with the same independent sets of columns. -/
structure RegularCert where
  length : Nat
  binary : List (List Nat)
  ternary : List (List Nat)

namespace RegularCert
variable (c : RegularCert)

def faults : List Tag :=
  need (decide (∀ s, IndepCols (entries F2 c.length c.binary) s ↔ IndepCols (entries F3 c.length c.ternary) s)) .matroidsDiffer

/-- The matroid of the columns is representable over every field. -/
def Claim : Prop := Regular (columnMatroid (entries F2 c.length c.binary))

theorem sound (h : c.faults = []) : c.Claim := by
  unfold faults at h
  rw [need_nil, decide_eq_true_eq] at h
  exact regular_iff.2 ⟨⟨_, _, fun _ => Iff.rfl⟩, ⟨_, _, h⟩⟩
end RegularCert

/-- A square submatrix of an integer matrix with a determinant other than 0, 1 and -1. -/
structure MinorCert where
  length : Nat
  matrix : List (List Int)
  rows : List Nat
  columns : List Nat
  determinant : Int

/-- The numbers increase and stay below `n`. -/
def rising (n : Nat) (l : List Nat) : Bool := decide (∀ i : Fin l.length, l[i] < n ∧ ∀ j : Fin l.length, i.val < j.val → l[i] < l[j])

namespace MinorCert
variable (c : MinorCert)

def table : Mat Int c.matrix.length c.length := fun i j => c.matrix[i].getD j.val 0

def faults : List Tag :=
  need (decide (c.rows.length = c.columns.length) && (rising c.matrix.length c.rows && rising c.length c.columns)) .notIncreasing ++
  (need (det (fun i j : Fin c.rows.length => (c.matrix.getD (c.rows.getD i.val 0) []).getD (c.columns.getD j.val 0) 0) == c.determinant)
    .determinantMismatch ++
  need (decide (2 ≤ c.determinant.natAbs)) .smallDeterminant)

/-- The matrix is not totally unimodular. -/
def Claim : Prop :=
  ¬ Unimodular c.table ∧ ∃ (k : Nat) (r : Fin k → Fin c.matrix.length) (s : Fin k → Fin c.length), Increasing r ∧ Increasing s ∧
    det (fun i j => c.table (r i) (s j)) = c.determinant

theorem sound (h : c.faults = []) : c.Claim := by
  unfold faults at h
  rw [need_cons, need_cons, need_nil, decide_eq_true_eq, beq_iff_eq, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h
  have h2 := of_decide_eq_true h2
  have h3 := of_decide_eq_true h3
  let r : Fin c.rows.length → Fin c.matrix.length := fun i => ⟨c.rows[i], (h2 i).1⟩
  let s : Fin c.rows.length → Fin c.length := fun j => ⟨c.columns[j.val]'(h1 ▸ j.isLt), (h3 ⟨j.val, h1 ▸ j.isLt⟩).1⟩
  have hr : Increasing r := fun i j hij => (h2 i).2 j hij
  have hs : Increasing s := fun i j hij => (h3 ⟨i.val, h1 ▸ i.isLt⟩).2 ⟨j.val, h1 ▸ j.isLt⟩ hij
  have h6 : det (fun i j => c.table (r i) (s j)) = c.determinant := by
    rw [← h4]
    refine congrArg det (funext fun i => funext fun j => ?_)
    show (c.matrix[(r i).val]).getD (s j).val 0 = _
    rw [getD_lt _ i.isLt, getD_lt _ (h1 ▸ j.isLt : j.val < c.columns.length), getD_lt _ (show c.rows[i.val] < c.matrix.length from (h2 i).1)]
    rfl
  refine ⟨fun hU => ?_, _, r, s, hr, hs, h6⟩
  have := hU _ r s hr hs
  rw [h6] at this; omega
end MinorCert

end CodingHomology
