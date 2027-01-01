import UniversalDet.Pair

/-! Ordinary games, including the different universes in Neeman 6.7 and 6.10. -/
namespace UniversalDet
universe u v w
variable {X : Type u} {Z : Type v} {U : Type w}

abbrev Strategy (X : Type*) := List X → X

inductive Seat where
  | first
  | second
  deriving DecidableEq

def turn (n : ℕ) : Seat := if n % 2 = 0 then .first else .second
def Follows (player : Seat) (s : Strategy X) (x : Play X) :=
  ∀ n, turn n = player → x n = s (prefixAt x n)

def against (s t : Strategy X) (n : ℕ) : X :=
  let pos := List.ofFn (fun i : Fin n => against s t i.val)
  match turn n with
  | .first => s pos
  | .second => t pos
termination_by n
decreasing_by exact i.isLt

theorem against_first (s t : Strategy X) : Follows .first s (against s t) := by
  intro n hn
  rw [against, hn]
  rfl

theorem against_second (s t : Strategy X) : Follows .second t (against s t) := by
  intro n hn
  rw [against, hn]
  rfl

theorem against_unique {s t : Strategy X} {x : Play X}
    (hs : Follows .first s x) (ht : Follows .second t x) : x = against s t := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have e : prefixAt x n = prefixAt (against s t) n :=
      congrArg List.ofFn (funext fun i : Fin n => ih i.val i.isLt)
    cases h : turn n with
    | first => rw [hs n h, against_first s t n h, e]
    | second => rw [ht n h, against_second s t n h, e]

/-- The two domains are explicit. For a set model both are cut out by
membership of the corresponding graph in that model. -/
structure Scope (X : Type u) where
  play : Play X → Prop
  strategy : Strategy X → Prop

namespace Scope
def Can (M : Scope X) (seat : Seat) (B : Play X → Prop) :=
  ∃ s, M.strategy s ∧ ∀ x, M.play x → Follows seat s x → B x

def Determined (M : Scope X) (A : Play X → Prop) :=
  M.Can .first A ∨ M.Can .second (fun x => ¬ A x)

theorem mono {M : Scope X} {i : Seat} {A B : Play X → Prop}
    (ha : M.Can i A) (h : ∀ x, M.play x → A x → B x) : M.Can i B := by
  obtain ⟨s, hs, hw⟩ := ha
  exact ⟨s, hs, fun x hx fx => h x hx (hw x hx fx)⟩

/-- Apply the exact *two disjunctions* after fixing a Woodin above X
and a common generic for its countable collapse. No absoluteness of the
ground payoff at a newly added sequence occurs in this inference. -/
theorem determined_from_collapse
    (W E : Scope X) (t : PairTrees X Z U) (A : Play X → Prop)
    (H H' : Play Z → Prop) (K K' : Play U → Prop)
    (interact : ∀ s, E.strategy s → ∀ r, E.strategy r → E.play (against s r))
    (ground : t.Represents W.play H K A)
    (ext : t.Covers E.play H' K')
    (pos : W.Can .first (Projects t.positive H) ∨
      E.Can .second (fun x => ¬ Projects t.positive H' x))
    (neg : W.Can .second (Projects t.negative K) ∨
      E.Can .first (fun x => ¬ Projects t.negative K' x)) :
    W.Determined A := by
  rcases pos with win | ⟨r, hr, avoidPos⟩
  · exact .inl (mono win fun x hx => (ground x hx).1.mp)
  rcases neg with win | ⟨s, hs, avoidNeg⟩
  · exact .inr (mono win fun x hx => (ground x hx).2.mp)
  have he := interact s hs r hr
  exact (avoidPos _ he (against_second s r)
    ((ext _ he).mpr (avoidNeg _ he (against_first s r)))).elim
end Scope
end UniversalDet
