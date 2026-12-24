import Init

/-!
# Three lamps

An abstract semantics for the lamp argument. `Valid F` reads as "Y proves F"
when the worlds are the complete theories extending Y. `From P F` then reads
as provability in Y with the extra premise P. `box` models the *internal*
provability predicate. The external proof search ranges over ordinary natural
numbers, whereas a world may have nonstandard search positions.

The arithmetic work needed to instantiate this semantics is explicit in
`Search`, `Calculus` and `Realization`. In particular the diagonal construction,
arithmetization of proofs, and completeness theorem are not formalized here.
-/

namespace Formality.Lamps

/-- The three lamp labels, without any distinguished pair. -/
inductive Lamp where
  | one | two | three
  deriving DecidableEq

/-- A hit at a position with nothing earlier. -/
def First {I : Type} (lt : I → I → Prop) (check : I → Option Lamp) (i : Lamp) : Prop :=
  ∃ p, check p = some i ∧ ∀ q, lt q p → check q = none

/-- First matches are unique whenever two positions can be compared. -/
theorem firstUnique {I : Type} {lt : I → I → Prop} {check : I → Option Lamp}
    (cmp : ∀ p q, lt p q ∨ p = q ∨ lt q p)
    {i j : Lamp} (hi : First lt check i) (hj : First lt check j) : i = j := by
  obtain ⟨p, hp, ep⟩ := hi
  obtain ⟨q, hq, eq⟩ := hj
  rcases cmp p q with h | h | h
  · exact False.elim (Option.noConfusion (hp.symm.trans (eq p h)))
  · subst q
    exact Option.some.inj (hp.symm.trans hq)
  · exact False.elim (Option.noConfusion (hq.symm.trans (ep q h)))

/-- A finite initial scan yields negative evidence or a first match. -/
theorem prefixScan (check : Nat → Option Lamp) (n : Nat) :
    (∀ k, k < n → check k = none) ∨ ∃ i, First Nat.lt check i := by
  induction n with
  | zero => exact Or.inl (fun k hk => False.elim (Nat.not_lt_zero k hk))
  | succ n ih =>
    rcases ih with empty | found
    · cases h : check n with
      | some i => exact Or.inr ⟨i, n, h, empty⟩
      | none =>
        left
        intro k hk
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt | e
        · exact empty k lt
        · exact e.symm ▸ h
    · exact Or.inr found

theorem firstOfHit {check : Nat → Option Lamp} {n : Nat} {i : Lamp}
    (hit : check n = some i) : ∃ j, First Nat.lt check j := by
  rcases prefixScan check (n+1) with empty | found
  · exact False.elim (Option.noConfusion (hit.symm.trans (empty n (Nat.lt_succ_self n))))
  · exact found

/-- A search inside one world. Only this particular definable search needs
least witnesses. Its entire order need not be externally well-founded. -/
structure Search where
  Index : Type
  lt : Index → Index → Prop
  cmp : ∀ p q, lt p q ∨ p = q ∨ lt q p
  check : Index → Option Lamp
  least : ∀ p i, check p = some i → ∃ j, First lt check j

abbrev Sentence (W : Type) := W → Prop

variable {W : Type}

def Valid (A : Sentence W) : Prop := ∀ w, A w

def From (P A : Sentence W) : Prop := ∀ w, P w → A w

def Neg (A : Sentence W) : Sentence W := fun w => ¬ A w

def Bottom (W : Type) : Sentence W := fun _ => False

def Consistent (W : Type) : Prop := ¬ Valid (Bottom W)

/-- A world records the lamp selected by its first match. -/
def event (scan : W → Search) (i : Lamp) : Sentence W :=
  fun w => First (scan w).lt (scan w).check i

/-- Interface to the underlying arithmetic.
* Provability respects provable implication and combines opposite proofs.
* A hit for i is a proof of the negation of the first-match event Eᵢ.
* The finite record for Eᵢ suffices to prove Eᵢ (the needed Σ₁ instance).
-/
structure Calculus (W : Type) where
  box : Sentence W → Sentence W
  mono : ∀ {A B}, From A B → From (box A) (box B)
  clash : ∀ A w, box A w → box (Neg A) w → box (Bottom W) w
  scan : W → Search
  fixedPoint : ∀ i w, box (Neg (event scan i)) w ↔ ∃ p, (scan w).check p = some i
  record : ∀ i w, event scan i w → box (event scan i) w

variable (D : Calculus W)

/-- Eᵢ, Hᵢ, and the local reflection axiom ρᵢ. -/
def Red (i : Lamp) := event D.scan i
def Green (i : Lamp) := Neg (Red D i)
def Rho (i : Lamp) : Sentence W := fun w => D.box (Green D i) w → Green D i w
def Con : Sentence W := Neg (D.box (Bottom W))
def Pair (i : Lamp) : Sentence W := fun w => ∀ j, j ≠ i → Rho D j w
def Joint : Sentence W := fun w => ∀ i, Rho D i w

/-- Internal consistency of a pair via the deduction-theorem encoding
of its contradiction proofs as base proofs of the negated premises. -/
def PairCon (i : Lamp) : Sentence W := Neg (D.box (Neg (Pair D i)))

theorem redUnique {i j : Lamp} {w : W} (hi : Red D i w) (hj : Red D j w) : i = j :=
  firstUnique (D.scan w).cmp hi hj

theorem redGivesBox (i : Lamp) : From (Red D i) (D.box (Green D i)) := by
  intro w red
  obtain ⟨p, hit, _⟩ := red
  exact (D.fixedPoint i w).mpr ⟨p, hit⟩

theorem redGivesClash (i : Lamp) : From (Red D i) (D.box (Bottom W)) := by
  intro w red
  exact D.clash (Red D i) w (D.record i w red) (redGivesBox D i w red)

theorem boxGreenGivesClash (i : Lamp) : From (D.box (Green D i)) (D.box (Bottom W)) := by
  intro w h
  obtain ⟨p, hit⟩ := (D.fixedPoint i w).mp h
  obtain ⟨j, red⟩ := (D.scan w).least p i hit
  exact redGivesClash D j w red

theorem rhoIffGreen (i : Lamp) (w : W) : Rho D i w ↔ Green D i w :=
  ⟨fun r e => r (redGivesBox D i w e) e, fun h _ => h⟩

/-- Internal equivalence in Theorem 1. -/
theorem allGreenIffCon (w : W) : (∀ i, Green D i w) ↔ Con D w := by
  constructor
  · intro green contra
    have h := D.mono (A := Bottom W) (B := Green D .one)
      (fun _ absurd => False.elim absurd) w contra
    obtain ⟨p, hit⟩ := (D.fixedPoint .one w).mp h
    obtain ⟨j, red⟩ := (D.scan w).least p .one hit
    exact green j red
  · exact fun con i red => con (redGivesClash D i w red)

theorem jointIffCon (w : W) : Joint D w ↔ Con D w :=
  ⟨fun h => (allGreenIffCon D w).mp (fun i => (rhoIffGreen D i w).mp (h i)),
   fun h i => (rhoIffGreen D i w).mpr ((allGreenIffCon D w).mpr h i)⟩

theorem jointProvesCon : From (Joint D) (Con D) := fun w => (jointIffCon D w).mp

theorem redGivesPair (i : Lamp) : From (Red D i) (Pair D i) := by
  intro w red j ne
  exact (rhoIffGreen D j w).mpr (fun red' => ne (redUnique D red' red))

/-- Corollary 1, first identity (deductive equivalence). -/
theorem jointConsequences (F : Sentence W) : From (Joint D) F ↔ From (Con D) F :=
  ⟨fun h w c => h w ((jointIffCon D w).mpr c), fun h w j => h w (jointProvesCon D w j)⟩

/-- Corollary 1, second identity (intersection of the pairs). -/
theorem pairIntersection (F : Sentence W) : Valid F ↔ ∀ i, From (Pair D i) F := by
  constructor
  · exact fun h _ w _ => h w
  · intro h w
    rcases Classical.em (∃ i, Red D i w) with found | empty
    · obtain ⟨i, red⟩ := found
      exact h i w (redGivesPair D i w red)
    · exact h .one w (fun j _ _ red => empty ⟨j, red⟩)

/-- Corollary 2, with pair consistency expressed by deduction. -/
theorem pairConIffCon (i : Lamp) (w : W) : PairCon D i w ↔ Con D w := by
  constructor
  · intro pairCon contra
    exact pairCon (D.mono (A := Bottom W) (B := Neg (Pair D i))
      (fun _ absurd => False.elim absurd) w contra)
  · intro con contra
    have step : From (Neg (Pair D i)) (Green D i) :=
      fun u noPair red => noPair (redGivesPair D i u red)
    exact con (boxGreenGivesClash D i w (D.mono step w contra))

/-- External interface. The ordinary scan enumerates the proofs of Hᵢ.
Every actual first hit gives a base proof of the corresponding Eᵢ.
No soundness of the base theory is assumed. -/
structure Realization where
  check : Nat → Option Lamp
  enumerates : ∀ i, Valid (Green D i) ↔ ∃ n, check n = some i
  witnesses : ∀ i, First Nat.lt check i → Valid (Red D i)

variable (M : Realization D)

include M in
theorem noBaseGreen (consistent : Consistent W) (i : Lamp) : ¬ Valid (Green D i) := by
  intro green
  obtain ⟨_, hit⟩ := (M.enumerates i).mp green
  obtain ⟨j, first⟩ := firstOfHit hit
  have actualRed := M.witnesses j first
  obtain ⟨p, h, _⟩ := first
  have actualGreen := (M.enumerates j).mpr ⟨p, h⟩
  exact consistent (fun w => actualGreen w (actualRed w))

include M in
theorem noPairProvesCon (consistent : Consistent W) (i : Lamp) :
    ¬ From (Pair D i) (Con D) := by
  intro h
  apply noBaseGreen D M consistent i
  exact fun w red => h w (redGivesPair D i w red) (redGivesClash D i w red)

/-- Soundness is only needed for the opposite direction. A world whose
red events all have actual witnesses suffices. -/
def StandardEvents : Prop :=
  ∃ w : W, ∀ i, Red D i w → ∃ n, M.check n = some i

theorem noPairRefutesCon (standard : StandardEvents D M) (i : Lamp) :
    ¬ From (Pair D i) (Neg (Con D)) := by
  obtain ⟨w, real⟩ := standard
  have green : ∀ j, Green D j w := by
    intro j red
    have h := (M.enumerates j).mpr (real j red)
    exact h w red
  have con := (allGreenIffCon D w).mp green
  have pair : Pair D i w := fun j _ => (jointIffCon D w).mpr con j
  exact fun refute => refute w pair con

/-!
## A four-world model of the interface

This tests that the assumptions can hold together. One world has no hits.
Each of the other three sees all three proof codes but chooses a different
first lamp. A world seeing a proof of contradiction considers every formula
provable. These worlds are abstract valuations, not arithmetic structures.
-/
namespace Example

abbrev World := Option Lamp

def code : World → Nat → Option Lamp
  | none, _ => none
  | some i, n => some (match n with
    | 0 => i
    | 1 => .one
    | 2 => .two
    | _ => .three)

def scan (w : World) : Search where
  Index := Nat
  lt := Nat.lt
  cmp := Nat.lt_trichotomy
  check := code w
  least := fun _ _ h => firstOfHit h

theorem hasHit (i : Lamp) (w : World) :
    (∃ p, (scan w).check p = some i) ↔ w ≠ none := by
  cases w with
  | none =>
    constructor
    · rintro ⟨_, h⟩
      exact False.elim (Option.noConfusion h)
    · exact fun h => False.elim (h rfl)
  | some j =>
    constructor
    · exact fun _ => Option.noConfusion
    · intro _
      cases i with
      | one => exact ⟨(1 : Nat), rfl⟩
      | two => exact ⟨(2 : Nat), rfl⟩
      | three => exact ⟨(3 : Nat), rfl⟩

theorem redHere (i : Lamp) : event scan i (some i) :=
  ⟨(0 : Nat), rfl, fun q lt => False.elim (Nat.not_lt_zero q lt)⟩

def calculus : Calculus World where
  box := fun A w => w ≠ none ∨ Valid A
  mono := by
    intro A B h w hw
    exact hw.elim Or.inl (fun all => Or.inr (fun u => h u (all u)))
  clash := by
    intro A w h n
    rcases h with e | ha
    · exact Or.inl e
    · exact n.elim Or.inl (fun hn => Or.inr (fun u => hn u (ha u)))
  scan := scan
  fixedPoint := by
    intro i w
    exact ⟨fun b => (hasHit i w).mpr (b.elim id
      (fun all => False.elim (all (some i) (redHere i)))),
      fun hit => Or.inl ((hasHit i w).mp hit)⟩
  record := by
    intro i w hw
    obtain ⟨p, hit, _⟩ := hw
    exact Or.inl ((hasHit i w).mp ⟨p, hit⟩)

def realization : Realization calculus where
  check := fun _ => none
  enumerates := by
    intro i
    constructor
    · intro all
      exact False.elim (all (some i) (redHere i))
    · rintro ⟨_, h⟩
      exact False.elim (Option.noConfusion h)
  witnesses := by
    rintro _ ⟨_, h, _⟩
    exact False.elim (Option.noConfusion h)

theorem consistent : Consistent World := fun all => all none

theorem standard : StandardEvents calculus realization := by
  refine ⟨none, ?_⟩
  rintro i ⟨_, h, _⟩
  exact False.elim (Option.noConfusion h)

theorem separation : From (Joint calculus) (Con calculus) ∧
    ∀ i, ¬ From (Pair calculus i) (Con calculus) ∧
      ¬ From (Pair calculus i) (Neg (Con calculus)) :=
  ⟨jointProvesCon calculus, fun i =>
    ⟨noPairProvesCon calculus realization consistent i,
     noPairRefutesCon calculus realization standard i⟩⟩

end Example

end Formality.Lamps
