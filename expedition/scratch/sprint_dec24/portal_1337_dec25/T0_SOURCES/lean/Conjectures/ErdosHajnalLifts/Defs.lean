import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Card

/-!
# Definitions for Erdős–Hajnal lifts

Vertices of the `n`-th level of an iterated lift of a graph on `V0`, lexicographic powers,
and the notions of relaxed lift and ordinary lift.
-/

namespace EHLifts

/-- Vertex type at level `n` of an iterated lift of a graph on `V0`.
A level-`(n+1)` vertex is the apex (`none`) or a child `(x, c)` of a level-`n` vertex `x`,
where `c = true` is the `z` label and `c = false` is the `b` label. -/
abbrev Vt (V0 : Type) : ℕ → Type
  | 0 => V0
  | n + 1 => Option (Vt V0 n × Bool)

instance finiteVt (V0 : Type) [Finite V0] : ∀ n, Finite (Vt V0 n)
  | 0 => ‹Finite V0›
  | n + 1 => by
    have := finiteVt V0 n
    exact inferInstanceAs (Finite (Option (Vt V0 n × Bool)))

/-- `G'` is a *relaxed lift* of `G`: the apex is adjacent exactly to the `z` vertices, and for
distinct `x y`, the pairs `z_x z_y` and `z_x b_y` have exactly the adjacency of `x y`.
Everything on pairs of `b` vertices and on the pairs `z_x b_x` is arbitrary. -/
def IsRelaxedLift {V : Type} (G : SimpleGraph V) (G' : SimpleGraph (Option (V × Bool))) : Prop :=
  (∀ x : V, G'.Adj none (some (x, true))) ∧ (∀ x : V, ¬ G'.Adj none (some (x, false))) ∧
    ∀ x y : V, x ≠ y → ∀ c : Bool, (G'.Adj (some (x, true)) (some (y, c)) ↔ G.Adj x y)

/-- `G'` is an *ordinary lift* of `G` (Huang–Zhou–Zhou, Definition 3.3): a relaxed lift in which
an edge `b_x b_y` is allowed only if `x y` is an edge. -/
def IsLift {V : Type} (G : SimpleGraph V) (G' : SimpleGraph (Option (V × Bool))) : Prop :=
  IsRelaxedLift G G' ∧ ∀ x y : V, G'.Adj (some (x, false)) (some (y, false)) → G.Adj x y

/-- `G` contains an induced copy of `H`. -/
def ContainsInduced {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Nonempty (H ↪g G)

/-- Vertex type of the `m`-fold lexicographic power. -/
abbrev PwV (α : Type) : ℕ → Type
  | 0 => Unit
  | m + 1 => α × PwV α m

/-- The `m`-fold lexicographic power `F^[m]`: `F^[0]` is a single vertex and
`F^[m+1]` is `F` with every vertex replaced by a copy of `F^[m]`. -/
def lexPow {α : Type} (F : SimpleGraph α) : (m : ℕ) → SimpleGraph (PwV α m)
  | 0 => ⊥
  | m + 1 =>
    { Adj := fun p q => F.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ (lexPow F m).Adj p.2 q.2)
      symm := ⟨fun p q h => by
        rcases h with h | ⟨h1, h2⟩
        · exact Or.inl h.symm
        · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun p h => by
        rcases h with h | ⟨_, h2⟩
        · exact F.loopless.irrefl _ h
        · exact (lexPow F m).loopless.irrefl _ h2⟩ }

theorem lexPow_succ_adj {α : Type} (F : SimpleGraph α) (m : ℕ) (p q : PwV α (m + 1)) :
    (lexPow F (m + 1)).Adj p q ↔ F.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ (lexPow F m).Adj p.2 q.2) :=
  Iff.rfl

end EHLifts
