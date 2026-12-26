import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# The abstract erase-and-add game

Positions are finite sets of natural-number names with symmetric red and blue edge relations and a
vertex coloring.  A move requests a set `S` of vertices, erases all blue edges inside `S`, and adds
a new vertex adjacent exactly to the vertices outside `S`; the adversary chooses the colors (red or
blue) of the new edges and the color of the new vertex.
-/

namespace EHLifts

/-- A position of the abstract game. -/
structure Pos where
  V : Finset ℕ
  red : ℕ → ℕ → Prop
  blue : ℕ → ℕ → Prop
  vc : ℕ → ℕ
  red_symm : ∀ u v, red u v → red v u
  blue_symm : ∀ u v, blue u v → blue v u
  red_V : ∀ u v, red u v → u ∈ V ∧ v ∈ V
  blue_V : ∀ u v, blue u v → u ∈ V ∧ v ∈ V
  vc_out : ∀ u, u ∉ V → vc u = 0

namespace Pos

theorem ext {p q : Pos} (hV : p.V = q.V) (hr : ∀ u v, p.red u v ↔ q.red u v)
    (hb : ∀ u v, p.blue u v ↔ q.blue u v) (hc : ∀ u, p.vc u = q.vc u) : p = q := by
  cases p; cases q
  simp only at hV
  subst hV
  have e1 := funext fun u => funext fun v => propext (hr u v)
  have e2 := funext fun u => funext fun v => propext (hb u v)
  have e3 := funext hc
  simp only at e1 e2 e3
  subst e1 e2 e3
  rfl

/-- The empty position. -/
def empty : Pos where
  V := ∅
  red := fun _ _ => False
  blue := fun _ _ => False
  vc := fun _ => 0
  red_symm := fun _ _ h => h
  blue_symm := fun _ _ h => h
  red_V := fun _ _ h => h.elim
  blue_V := fun _ _ h => h.elim
  vc_out := fun _ _ => rfl

/-- Erase all blue edges inside `S`. -/
def erase (p : Pos) (S : Finset ℕ) : Pos where
  V := p.V
  red := p.red
  blue := fun u v => p.blue u v ∧ ¬ (u ∈ S ∧ v ∈ S)
  vc := p.vc
  red_symm := p.red_symm
  blue_symm := fun u v h => ⟨p.blue_symm u v h.1, fun h' => h.2 ⟨h'.2, h'.1⟩⟩
  red_V := p.red_V
  blue_V := fun u v h => p.blue_V u v h.1
  vc_out := p.vc_out

/-- Add a new vertex `x` of color `c`, adjacent to the vertices outside `S`, the edge to `y`
being red if `a y = true` and blue otherwise. -/
def addv (p : Pos) (S : Finset ℕ) (x : ℕ) (a : ℕ → Bool) (c : ℕ) : Pos where
  V := insert x p.V
  red := fun u v => p.red u v ∨ (u = x ∧ v ∈ p.V ∧ v ∉ S ∧ a v = true) ∨
    (v = x ∧ u ∈ p.V ∧ u ∉ S ∧ a u = true)
  blue := fun u v => p.blue u v ∨ (u = x ∧ v ∈ p.V ∧ v ∉ S ∧ a v = false) ∨
    (v = x ∧ u ∈ p.V ∧ u ∉ S ∧ a u = false)
  vc := fun u => if u = x then c else p.vc u
  red_symm := by
    intro u v h
    rcases h with h | h | h
    · exact Or.inl (p.red_symm u v h)
    · exact Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩)
    · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩)
  blue_symm := by
    intro u v h
    rcases h with h | h | h
    · exact Or.inl (p.blue_symm u v h)
    · exact Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩)
    · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩)
  red_V := by
    intro u v h
    rcases h with h | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact ⟨Finset.mem_insert_of_mem (p.red_V u v h).1, Finset.mem_insert_of_mem (p.red_V u v h).2⟩
    · exact ⟨h1 ▸ Finset.mem_insert_self _ _, Finset.mem_insert_of_mem h2⟩
    · exact ⟨Finset.mem_insert_of_mem h2, h1 ▸ Finset.mem_insert_self _ _⟩
  blue_V := by
    intro u v h
    rcases h with h | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact ⟨Finset.mem_insert_of_mem (p.blue_V u v h).1, Finset.mem_insert_of_mem (p.blue_V u v h).2⟩
    · exact ⟨h1 ▸ Finset.mem_insert_self _ _, Finset.mem_insert_of_mem h2⟩
    · exact ⟨Finset.mem_insert_of_mem h2, h1 ▸ Finset.mem_insert_self _ _⟩
  vc_out := by
    intro u hu
    rw [Finset.mem_insert, not_or] at hu
    simp [hu.1, p.vc_out u hu.2]

/-- A move. -/
def move (p : Pos) (S : Finset ℕ) (x : ℕ) (a : ℕ → Bool) (c : ℕ) : Pos :=
  (p.erase S).addv S x a c

/-- Restriction to a set of vertices. -/
def restrict (p : Pos) (U : Finset ℕ) : Pos where
  V := p.V ∩ U
  red := fun u v => p.red u v ∧ u ∈ U ∧ v ∈ U
  blue := fun u v => p.blue u v ∧ u ∈ U ∧ v ∈ U
  vc := fun u => if u ∈ p.V ∩ U then p.vc u else 0
  red_symm := fun u v h => ⟨p.red_symm u v h.1, h.2.2, h.2.1⟩
  blue_symm := fun u v h => ⟨p.blue_symm u v h.1, h.2.2, h.2.1⟩
  red_V := fun u v h => ⟨Finset.mem_inter.mpr ⟨(p.red_V u v h.1).1, h.2.1⟩,
    Finset.mem_inter.mpr ⟨(p.red_V u v h.1).2, h.2.2⟩⟩
  blue_V := fun u v h => ⟨Finset.mem_inter.mpr ⟨(p.blue_V u v h.1).1, h.2.1⟩,
    Finset.mem_inter.mpr ⟨(p.blue_V u v h.1).2, h.2.2⟩⟩
  vc_out := fun u hu => by simp [hu]

/-- The vertices of color `c`. -/
def colorSet (p : Pos) (c : ℕ) : Finset ℕ := p.V.filter (fun u => p.vc u = c)

/-- Restriction to the vertices of color `c`. -/
def restrictColor (p : Pos) (c : ℕ) : Pos := p.restrict (p.colorSet c)

/-- Recolor the vertices by a function. -/
def recolor (p : Pos) (f : ℕ → ℕ) : Pos where
  V := p.V
  red := p.red
  blue := p.blue
  vc := fun u => if u ∈ p.V then f u else 0
  red_symm := p.red_symm
  blue_symm := p.blue_symm
  red_V := p.red_V
  blue_V := p.blue_V
  vc_out := fun u hu => by simp [hu]

end Pos

end EHLifts
