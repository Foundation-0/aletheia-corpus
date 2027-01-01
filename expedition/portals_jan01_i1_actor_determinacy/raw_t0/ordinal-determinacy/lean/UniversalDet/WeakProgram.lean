import UniversalDet.MatchPlay
import UniversalDet.CofinalCuts
import UniversalDet.IterationDC

/-! A set-coded weak quasistrategy with internal state.

Before one of the player's moves the referee is given a nonempty
subset of states × letters. A response determines the next state
and the letter to be played. On the opponent's moves the state is
unchanged. The referee may make any of the permitted choices. -/
namespace UniversalDet.Weak
noncomputable section
open ZFSet Forcing Search.Code Iteration
variable {D M W X A P R G U B t p q τ H : Z} {b : Seat}

def Outcome (b : Seat) (x A : Z) : Prop := match b with
  | .first => x ∈ A
  | .second => x ∉ A

/-- The request is a set of answers. Two answers giving the same
move can have different effects on later requests. -/
def request (B X H l r : Z) := (prod B X).sep fun y => pair (pair l r) y ∈ H

structure Program (D X : Z) where
  state : Z
  start : Letter state
  rule : Z
  states : state ∈ D
  instructions : rule ∈ D
  total : ∀ (l : List (Letter X)) (r : Letter state), (request state X rule (posZ l) r.val).Nonempty

namespace Program
variable (w : Program D X)

def code : Z := pair w.state (pair w.start.val w.rule)
def ask (l : List (Letter X)) (r : Letter w.state) : Z :=
  request w.state X w.rule (posZ l) r.val

theorem internal (m : ModelsZF D) : w.code ∈ D :=
  m.ordered w.states (m.ordered (m.trans _ w.states w.start.property) w.instructions)

theorem ask_internal (m : ModelsZF D) (hx : X ∈ D)
    (l : List (Letter X)) (r : Letter w.state) : w.ask l r ∈ D := by
  have h : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      pair (v (some 0)) (v none) ∈ v (some 1)) := by firstOrder
  exact h.sep m (m.product w.states hx) ![pair (posZ l) r.val,w.rule]
    (by
      intro i; fin_cases i
      · exact m.ordered (posZ_internal m hx l) (m.trans _ w.states r.property)
      · exact w.instructions)

theorem bounded (m : ModelsZF D) (hx : X ∈ D) :
    ∃ Q ∈ D, ∀ l r, w.ask l r ∈ Q ∧ (w.ask l r).Nonempty := by
  refine ⟨_,m.power _ (m.product w.states hx),?_⟩
  intro l r
  exact ⟨mem_inter.mpr ⟨mem_powerset.mpr (by unfold ask request; exact sep_subset),w.ask_internal m hx l r⟩,w.total l r⟩

theorem decode {l : List (Letter X)} {r : Letter w.state} {y : Z} (h : y ∈ w.ask l r) :
    ∃! z : Letter w.state × Letter X, y = pair z.1.val z.2.val := by
  unfold ask request at h
  obtain ⟨s,hs,x,hx,rfl⟩ := mem_prod.mp (mem_sep.mp h).1
  refine ⟨(⟨s,hs⟩,⟨x,hx⟩),rfl,?_⟩
  rintro ⟨a,b⟩ e
  have k := pair_inj.mp e
  exact Prod.ext (Subtype.ext k.1.symm) (Subtype.ext k.2.symm)

/-- The state sequence and the ordinary play jointly record every
referee answer at the designated turns. -/
def Transcript (b : Seat) (x : Play (Letter X)) (r : Play (Letter w.state)) :=
  r 0 = w.start ∧ ∀ n,
    (turn n = b → pair (r (n+1)).val (x n).val ∈ w.ask (prefixAt x n) (r n)) ∧
    (turn n ≠ b → r (n+1) = r n)

def Wins (b : Seat) (A : Z) :=
  ∀ x : Play (Letter X), playZ x ∈ D → ∀ r : Play (Letter w.state), playZ r ∈ D →
    w.Transcript b x r → Outcome b (playZ x) A

theorem transcript_mem (m : ModelsZF D) {x : Play (Letter X)} {r : Play (Letter w.state)} :
    pair (playZ x) (playZ r) ∈ D ↔ playZ x ∈ D ∧ playZ r ∈ D :=
  ⟨fun h => ⟨fst_in m.trans h,snd_in m.trans h⟩,fun h => m.ordered h.1 h.2⟩

end Program

def Can (D X A : Z) (b : Seat) := ∃ w : Program D X, w.Wins b A
def Determined (D X A : Z) := Can D X A .first ∨ Can D X A .second
def Universal (D : Z) :=
  ∀ X ∈ D, X.Nonempty → ∀ A : Z, IsPayoff D X A → Determined D X A

end
end UniversalDet.Weak
