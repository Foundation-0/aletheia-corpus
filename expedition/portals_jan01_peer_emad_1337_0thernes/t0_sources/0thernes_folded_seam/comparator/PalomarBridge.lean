module
public import FamilyJ

@[expose] public section
/-! Definitional bridge between the self-contained Palomar Challenge
(`comparator/Challenge.lean`) and the project.

The Challenge copies the definitions used by the three statements into the same
namespaces as the project, so the Challenge and the project cannot be imported
into one environment. The block `namespace PalomarCopy` below is the definition
part of `comparator/Challenge.lean`, copied verbatim and placed under
`PalomarCopy`. Each `example ... := rfl` asks the kernel to check that a copied
definition is definitionally equal to the project definition of the same name,
or that a copied theorem statement is definitionally equal to the type of the
proved theorem. `replay-palomar-challenge.sh` also checks mechanically that the
`PalomarCopy` block is identical to the definition part of the Challenge. -/

namespace PalomarCopy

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

end PalomarCopy

/-! Copied definitions against the project definitions.

`rfl` alone is not usable here for two reasons. The compiled body of the
recursive `total` mentions its own matcher constants (`total.match_1`,
`total._f`), whose names differ under `PalomarCopy`. And unfolding
`J_budget = 4 * A_star ^ s` with `s = 1000000` makes the kernel evaluate a
power with exponent one million. Each proof below therefore unfolds, with
`delta`, only the named copied and project constants, matcher auxiliaries
included, and closes with `rfl`. `delta` replaces a constant by its definition,
which is a definitional step, so each theorem shows that the two sides are
definitionally equal. Each proof depends on no axioms. -/
theorem bridge_total : @PalomarCopy.IntervalCut.total = @IntervalCut.total := by
  delta PalomarCopy.IntervalCut.total IntervalCut.total
  delta PalomarCopy.IntervalCut.total._f IntervalCut.total._f
  delta PalomarCopy.IntervalCut.total.match_1 IntervalCut.total.match_1
  rfl
theorem bridge_IsIndicator : @PalomarCopy.IntervalCut.IsIndicator = @IntervalCut.IsIndicator := rfl
theorem bridge_Supported : @PalomarCopy.IntervalCut.Supported = @IntervalCut.Supported := rfl
theorem bridge_APFree : @PalomarCopy.IntervalCut.APFree = @IntervalCut.APFree := rfl
theorem bridge_largeDefect : @PalomarCopy.C4cHeight.largeDefect = @C4cHeight.largeDefect := rfl
theorem bridge_Pays : @PalomarCopy.FoldAll.Pays = @FoldAll.Pays := by
  delta PalomarCopy.FoldAll.Pays FoldAll.Pays
  delta PalomarCopy.C4cHeight.largeDefect C4cHeight.largeDefect
  rfl
theorem bridge_s : @PalomarCopy.FoldScale.s = @FoldScale.s := rfl
theorem bridge_Q : @PalomarCopy.FoldScale.Q = @FoldScale.Q := by
  delta PalomarCopy.FoldScale.Q FoldScale.Q PalomarCopy.FoldScale.s FoldScale.s
  rfl
theorem bridge_cap : @PalomarCopy.FoldEnvelope.cap = @FoldEnvelope.cap := by
  delta PalomarCopy.FoldEnvelope.cap FoldEnvelope.cap PalomarCopy.FoldScale.s FoldScale.s
  rfl
theorem bridge_Family : @PalomarCopy.FoldEnvelope.Family = @FoldEnvelope.Family := by
  delta PalomarCopy.FoldEnvelope.Family FoldEnvelope.Family
  delta PalomarCopy.FoldScale.Q FoldScale.Q PalomarCopy.FoldScale.s FoldScale.s
  delta PalomarCopy.IntervalCut.total IntervalCut.total
  delta PalomarCopy.IntervalCut.total._f IntervalCut.total._f
  delta PalomarCopy.IntervalCut.total.match_1 IntervalCut.total.match_1
  delta PalomarCopy.IntervalCut.IsIndicator IntervalCut.IsIndicator
  delta PalomarCopy.IntervalCut.Supported IntervalCut.Supported
  delta PalomarCopy.FoldAll.Pays FoldAll.Pays
  delta PalomarCopy.C4cHeight.largeDefect C4cHeight.largeDefect
  rfl
theorem bridge_cutoff : @PalomarCopy.FoldBinary.cutoff = @FoldBinary.cutoff := by
  delta PalomarCopy.FoldBinary.cutoff FoldBinary.cutoff PalomarCopy.FoldScale.s FoldScale.s
  rfl
theorem bridge_J0 : @PalomarCopy.FoldChart.J0 = @FoldChart.J0 := rfl
theorem bridge_A_star : @PalomarCopy.FoldChart.A_star = @FoldChart.A_star := by
  delta PalomarCopy.FoldChart.A_star FoldChart.A_star PalomarCopy.FoldChart.J0 FoldChart.J0
  rfl
theorem bridge_J_budget : @PalomarCopy.FoldChart.J_budget = @FoldChart.J_budget := by
  delta PalomarCopy.FoldChart.J_budget FoldChart.J_budget
  delta PalomarCopy.FoldChart.A_star FoldChart.A_star
  delta PalomarCopy.FoldChart.J0 FoldChart.J0
  delta PalomarCopy.FoldScale.s FoldScale.s
  rfl

/-! The three Challenge statements, written with the copied definitions, proved by
the theorems of `lean/FamilyJ.lean`. After unfolding the copied and project
definitions with `delta`, the proof term is accepted only if the copied
statement is definitionally equal to the type of the proved theorem. Each proof
transports the proved theorem along the definition equalities above with
▸ (\`Eq.ndrec\`). Transport is needed only because the kernel's direct
comparison unfolds \`J_budget\` and tries to evaluate a power with exponent one
million; the transported proof uses no axiom beyond those of the proved
theorem. -/
open PalomarCopy.FoldChart PalomarCopy.FoldScale PalomarCopy.IntervalCut

theorem bridge_familyJ : PalomarCopy.FoldEnvelope.Family PalomarCopy.FoldChart.J_budget :=
  bridge_Family ▸ bridge_J_budget ▸ familyJ

theorem bridge_everyLength (N : Nat) (hn : 0<N) :
    ∃ (t : Nat) (G : Nat → Nat), 0<t ∧ N≤PalomarCopy.FoldEnvelope.cap t ∧
      (t=1 ∨ PalomarCopy.FoldEnvelope.cap (t-1)<N) ∧ IsIndicator G ∧ Supported N G ∧ APFree G ∧
      N ≤ 204*J_budget*t*2^(80*s*t)*total G N :=
  bridge_cap ▸ bridge_J_budget ▸ bridge_s ▸ bridge_total ▸ bridge_IsIndicator ▸ bridge_Supported ▸
    bridge_APFree ▸ everyLength N hn

theorem bridge_eventual (N : Nat) (large : PalomarCopy.FoldEnvelope.cap (PalomarCopy.FoldBinary.cutoff J_budget)<N) :
    ∃ (E U : Nat) (G : Nat → Nat), 2^E<N ∧ 10000^2*U^2 < 25049^2*E ∧
      IsIndicator G ∧ Supported N G ∧ APFree G ∧ N ≤ 2^U * total G N :=
  bridge_total ▸ bridge_IsIndicator ▸ bridge_Supported ▸ bridge_APFree ▸
    eventual N (bridge_cap ▸ bridge_cutoff ▸ bridge_J_budget ▸ large)


#print axioms bridge_total
#print axioms bridge_Family
#print axioms bridge_J_budget
#print axioms bridge_familyJ
#print axioms bridge_everyLength
#print axioms bridge_eventual
