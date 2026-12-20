import Formality.Gap

/-!
# Object syntax for the lower-bound sentence

A small many-sorted first-order fragment. There is one variable of each
required sort (two for strings). Each quantifier overwrites just its own
slot. The global symbols referring to machines have numerical subscripts.
The AST is the input to the joint proof checker. Translation further into
a foundational calculus such as ZFC is a separate obligation.
-/
namespace Formality.Length

inductive Sentence where
  | positive                         -- k > 0
  | taut                             -- Taut(A)
  | certified (q : Nat)               -- J_q(A,w)
  | pairProof (q : Nat)               -- V_{q,i}(A,p)
  | tooLong                          -- (|A,w|+2)^k < |A,p|
  | both (left right : Sentence)
  | implies (left right : Sentence)
  | allK (body : Sentence)
  | someA (body : Sentence)
  | someW (body : Sentence)
  | allI (body : Sentence)
  | allP (body : Sentence)
  deriving Repr, DecidableEq

structure Assignment where
  k : Nat
  a : Formula
  w : Bits
  i : Pair
  p : Bits

def Sentence.holds (M : Nat → Instance) (v : Assignment) : Sentence → Prop
  | .positive => 0 < v.k
  | .taut => Taut v.a
  | .certified q => (M q).joint v.a v.w = true
  | .pairProof q => (M q).pair v.i v.a v.p = true
  | .tooLong => (size v.a v.w + 2)^v.k < size v.a v.p
  | .both l r => l.holds M v ∧ r.holds M v
  | .implies l r => l.holds M v → r.holds M v
  | .allK b => ∀ n, b.holds M {v with k := n}
  | .someA b => ∃ a, b.holds M {v with a := a}
  | .someW b => ∃ w, b.holds M {v with w := w}
  | .allI b => ∀ i, b.holds M {v with i := i}
  | .allP b => ∀ p, b.holds M {v with p := p}

open Sentence in
def gapCode (q : Nat) : Sentence :=
  allK (implies positive
    (someA (someW (both taut (both (certified q)
      (allI (allP (implies (pairProof q) tooLong))))))))

/-- Every initial assignment gives the same meaning. In particular, one
    and the same A and w must work for every choice of the omitted site. -/
theorem gap_exact (M : Nat → Instance) (v : Assignment) (q : Nat) :
    (gapCode q).holds M v ↔ Gap (M q) := by
  simp only [gapCode, Sentence.holds, Gap]

theorem gap_closed (M : Nat → Instance) (q : Nat) (v v' : Assignment) :
    (gapCode q).holds M v ↔ (gapCode q).holds M v' :=
  (gap_exact M v q).trans (gap_exact M v' q).symm

end Formality.Length
