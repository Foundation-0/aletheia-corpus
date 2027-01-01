module

@[expose] public section
/-! Palomar Challenge for the folded-seam discrete integer endpoint (v1.1.1).
Self-contained: it imports nothing, so its import closure is Lean core only.
The definitions below are copied from the project sources, and the three
theorems restate `familyJ`, `everyLength` and `eventual` of
`lean/FamilyJ.lean` exactly, with `sorry` in place of the proofs.
The proofs are in `lean/FamilyJ.lean` (the Solution module `FamilyJ`). -/
/-! Copied definitions. Each one is copied verbatim from the project source
named in its comment, inside the same namespace, so that it has the same name
and the same body as the project's definition. Nothing here is proved. -/

namespace IntervalCut

/-- Copied from `lean/Cut.lean`: `total f n` is `f 0 + ... + f (n-1)`. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

/-- Copied from `lean/Cut.lean`: `f` takes only the values 0 and 1. -/
def IsIndicator (f : Nat → Nat) : Prop := ∀ i, f i ≤ 1
/-- Copied from `lean/Cut.lean`: `f` vanishes from `P` on. -/
def Supported (P : Nat) (f : Nat → Nat) : Prop := ∀ i, P ≤ i → f i = 0
/-- Copied from `lean/Cut.lean`: the positions where `f` is 1 contain no
three-term arithmetic progression with distinct terms. -/
def APFree (f : Nat → Nat) : Prop :=
  ∀ a b c : Nat, a<c → a+c=2*b →
    f a=1 → f b=1 → f c=1 → False

end IntervalCut

namespace C4cHeight

/-- Copied from `lean/HeightBins.lean`: the signed second difference of the
heights has absolute value at least twice the width `w`. -/
def largeDefect (w x y z : Int) : Prop :=
  2 * w ≤ x + z - 2 * y ∨ x + z - 2 * y ≤ -(2 * w)

end C4cHeight

namespace FoldAll
open C4cHeight (largeDefect)

/-- Copied from `lean/FoldAll.lean`: every three-term arithmetic progression
below `N` on which `f` is 1 has a large height defect. -/
def Pays (N : Nat) (f : Nat → Nat) (H : Nat → Int) (w : Int) : Prop :=
  ∀ a b c : Nat, a<c → a+c=2*b → c<N →
    f a=1 → f b=1 → f c=1 → largeDefect w (H a) (H b) (H c)

end FoldAll

namespace FoldScale
/-- Copied from `lean/FoldScale.lean`. -/
def s : Nat := 1000000
/-- Copied from `lean/FoldScale.lean`. -/
def Q (t : Nat) : Nat := 2^(20*s*t)+1

end FoldScale

namespace FoldEnvelope
open IntervalCut
open FoldScale (s Q)

/-- Copied from `lean/Envelope.lean`. -/
def cap (t : Nat) : Nat := 2^(1020*s^2*t^2)

/-- Copied from `lean/Envelope.lean`: the family hypothesis. For every scale
`t > 0` and every length `N` with `0 < N ≤ Q t ^ (s * 51 * t)` there are `S`
shifts, indicators `F j` supported on `[0, N)` that pay their progressions with
heights `H j` and width `w > 0`, such that each position `i < N` is hit at the
rate `(3629^s / (5000 * 6250^s)) ^ (51 * t)`, and every height at a hit lies in
`[0, J * (51 * t) * Q t ^ 2 * w)`. -/
def Family (J : Nat) : Prop :=
  ∀ t N : Nat, 0<t → 0<N → N≤Q t^(s*51*t) →
  ∃ (S : Nat) (F : Nat → Nat → Nat) (H : Nat → Nat → Int) (w : Int),
    0<S ∧ 0<w ∧
    (∀ i<N, S*(3629^s)^(51*t) ≤
       total (fun j => F j i) S * (5000*6250^s)^(51*t)) ∧
    (∀ j<S, IsIndicator (F j)) ∧ (∀ j<S, Supported N (F j)) ∧
    (∀ j<S, FoldAll.Pays N (F j) (H j) w) ∧
    (∀ j<S, ∀ i<N, F j i=1 →
      0≤H j i ∧ H j i<((J*(51*t)*Q t^2:Nat):Int)*w)

end FoldEnvelope

namespace FoldBinary
open FoldScale (s)

/-- Copied from `lean/BinaryBound.lean`. -/
def cutoff (J : Nat) := 204*J+(80*s+3)

end FoldBinary

namespace FoldChart
open FoldScale (s)

/-- Copied from `lean/FoldChart.lean`. -/
def J0 : Nat := 10000000000000
/-- Copied from `lean/FoldChart.lean`. -/
def A_star : Nat := 4 * J0 ^ 2 + 1
/-- Copied from `lean/FoldChart.lean`: the chart budget `4 * (4 * J0 ^ 2 + 1) ^ s`. -/
def J_budget : Nat := 4 * A_star ^ s

end FoldChart

open FoldChart FoldScale IntervalCut

/-- The family hypothesis holds at the chart budget. -/
theorem familyJ : FoldEnvelope.Family FoldChart.J_budget := sorry

/-- Every length `N > 0`: some scale `t` is the least with `N ≤ cap t`, and some
0/1 indicator `G` with no nonconstant three-term arithmetic progression,
supported on `[0, N)`, satisfies `N ≤ 204 * J_budget * t * 2 ^ (80 * s * t) * total G N`. -/
theorem everyLength (N : Nat) (hn : 0<N) :
    ∃ (t : Nat) (G : Nat → Nat), 0<t ∧ N≤FoldEnvelope.cap t ∧
      (t=1 ∨ FoldEnvelope.cap (t-1)<N) ∧ IsIndicator G ∧ Supported N G ∧ APFree G ∧
      N ≤ 204*J_budget*t*2^(80*s*t)*total G N := sorry

/-- Every `N` above `cap (cutoff J_budget)`: there are `E`, `U` and a 0/1 indicator
`G` with no nonconstant three-term arithmetic progression, supported on
`[0, N)`, such that `2 ^ E < N`, `10000 ^ 2 * U ^ 2 < 25049 ^ 2 * E` and
`N ≤ 2 ^ U * total G N`. -/
theorem eventual (N : Nat) (large : FoldEnvelope.cap (FoldBinary.cutoff J_budget)<N) :
    ∃ (E U : Nat) (G : Nat → Nat), 2^E<N ∧ 10000^2*U^2 < 25049^2*E ∧
      IsIndicator G ∧ Supported N G ∧ APFree G ∧ N ≤ 2^U * total G N := sorry
