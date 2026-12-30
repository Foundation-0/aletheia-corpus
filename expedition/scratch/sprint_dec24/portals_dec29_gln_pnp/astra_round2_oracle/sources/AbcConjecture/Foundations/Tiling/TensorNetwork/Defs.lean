module

public import AbcConjecture.Foundations.Tiling.Caps

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

structure Tables (D : CapData B) (Z W : Type) : Type 1 where
  Lb : Type
  Dm : Type
  Dc : D.J → Type
  [finLb : Fintype Lb]
  [decLb : DecidableEq Lb]
  [neLb : Nonempty Lb]
  [fintypeDm : Fintype Dm]
  [decidableEqDm : DecidableEq Dm]
  [nonemptyDm : Nonempty Dm]
  [fintypeDc : ∀ j, Fintype (Dc j)]
  [nonemptyDc : ∀ j, Nonempty (Dc j)]
  u : B → Lb → Z → W
  θ : B → Lb → Z → ℚ
  η : ∀ j, Lb → Dc j → Dm → ℚ

attribute [instance] Tables.finLb Tables.decLb Tables.neLb Tables.fintypeDm Tables.decidableEqDm Tables.nonemptyDm Tables.fintypeDc
  Tables.nonemptyDc

namespace Tables
variable {D : CapData B} (t : Tables D Z W)

def idle (b : B) : ℝ := Real.log (Fintype.card t.Lb) * HalfPerimeter (D.vert b) +
  Real.log (Fintype.card t.Dm) * ∑ j with D.pairNode j = b, D.len j

@[reducible] def actLegs : D.A ⊕ D.J ⊕ D.J → Type := legs (fun _ => t.Lb) (legs t.Dc fun _ => t.Dm)

def active (T : Fam B Z W V X) (x : ∀ p, legs X t.actLegs p) : ℚ :=
  ∑ l : B → t.Lb, if ∀ a, D.capOf a = none → x (.inr (.inl a)) = l (D.node a) then
    (∏ j, t.η j (l (D.pairNode j)) (x (.inr (.inr (.inl j)))) (x (.inr (.inr (.inr j))))) *
      T.close (fun b => t.u b (l b)) (fun b => t.θ b (l b)) fun v => x (.inl v) else 0

def slack (i : D.C) : ℝ := Real.log (Fintype.card t.Lb) * D.capγ i +
  ∑ j with D.pairCap j = i, D.len j * (Real.log (Fintype.card t.Dm) - Real.log (Fintype.card (t.Dc j)))

end Tables

def CapData.actPlace (D : CapData B) (y : V → E2) : V ⊕ D.A ⊕ D.J ⊕ D.J → E2 :=
  Sum.elim y (Sum.elim D.pos (Sum.elim (fun j => D.pos (D.kv j)) D.xp))

end AbcFoundations.Tiling
