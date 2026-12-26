import Mathlib.Algebra.BigOperators.Fin
import Conjectures.PlanarPathPairableRoutingCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto


/-!
# Four-vertex routing fact (planar path-pairable degree, Section 3)

Formalizes only the self-contained combinatorial theorem "the four-vertex fact" from
Section 3 of `results/planar-path-pairable-degree/README.md`: for loopless multigraphs
(supply `S`, demand `D`) on four vertices in which every cut has supply at least demand
and every vertex has even combined degree, the demands can be met by edge-disjoint paths
in the supply graph.  Nothing about planarity or path-pairable graphs is formalized.
-/

namespace PlanarPathPairableFourRouting

abbrev V := Fin 4

/-- Weight of the cut `(X, Xᶜ)` of a (symmetric) multiplicity matrix. -/
def cut (M : V → V → ℕ) (X : V → Bool) : ℕ :=
  ∑ u, ∑ v, if X u = true ∧ X v = false then M u v else 0

/-- Number of times the walk `p` uses the undirected edge `{u, v}`. -/
def edgeUse (p : List V) (u v : V) : ℕ :=
  ((p.zip p.tail).filter (fun e => decide (e = (u, v) ∨ e = (v, u)))).length

/-- Whether the path `p` joins `a` and `b` (in either direction). -/
def isPair (p : List V) (a b : V) : Bool :=
  decide ((p.head? = some a ∧ p.getLast? = some b) ∨ (p.head? = some b ∧ p.getLast? = some a))

/-- Number of paths of `P` joining `a` and `b`. -/
def pairCount (P : List (List V)) (a b : V) : ℕ := (P.filter (fun p => isPair p a b)).length

/-- Total number of uses of the edge `{u, v}` by the paths of `P`. -/
def totalUse (P : List (List V)) (u v : V) : ℕ := (P.map (fun p => edgeUse p u v)).sum

theorem edgeUse_symm (p : List V) (u v : V) : edgeUse p u v = edgeUse p v u := by
  unfold edgeUse; congr 2; funext e; simp [or_comm]

structure Inv (S D : V → V → ℕ) : Prop where
  symS : ∀ u v, S u v = S v u
  loopS : ∀ v, S v v = 0
  symD : ∀ u v, D u v = D v u
  loopD : ∀ v, D v v = 0
  ci : CI (S 0 1) (S 0 2) (S 0 3) (S 1 2) (S 1 3) (S 2 3) (D 0 1) (D 0 2) (D 0 3) (D 1 2) (D 1 3) (D 2 3)
  p0 : (S 0 1 + S 0 2 + S 0 3 + D 0 1 + D 0 2 + D 0 3) % 2 = 0
  p1 : (S 0 1 + S 1 2 + S 1 3 + D 0 1 + D 1 2 + D 1 3) % 2 = 0
  p2 : (S 0 2 + S 1 2 + S 2 3 + D 0 2 + D 1 2 + D 2 3) % 2 = 0
  p3 : (S 0 3 + S 1 3 + S 2 3 + D 0 3 + D 1 3 + D 2 3) % 2 = 0

def upd (S : V → V → ℕ) (p : List V) : V → V → ℕ := fun u v => S u v - edgeUse p u v
def updD (D : V → V → ℕ) (a b : V) : V → V → ℕ :=
  fun u v => D u v - if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 1 else 0

theorem inv_upd {S D : V → V → ℕ} (h : Inv S D) (p : List V) (a b : V)
    (hcp : CP (upd S p 0 1) (upd S p 0 2) (upd S p 0 3) (upd S p 1 2) (upd S p 1 3) (upd S p 2 3)
      (updD D a b 0 1) (updD D a b 0 2) (updD D a b 0 3) (updD D a b 1 2) (updD D a b 1 3) (updD D a b 2 3)) :
    Inv (upd S p) (updD D a b) where
  symS u v := by simp only [upd]; rw [h.symS u v, edgeUse_symm]
  loopS v := by simp [upd, h.loopS]
  symD u v := by
    simp only [updD]; rw [h.symD u v]
    have : ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ↔ ((v = a ∧ u = b) ∨ (v = b ∧ u = a)) := by tauto
    simp only [this]
  loopD v := by simp [updD, h.loopD]
  ci := hcp.1
  p0 := hcp.2.1
  p1 := hcp.2.2.1
  p2 := hcp.2.2.2.1
  p3 := hcp.2.2.2.2

theorem le_of_atoms {S : V → V → ℕ} (hS : ∀ u v, S u v = S v u) (p : List V)
    (h01 : edgeUse p 0 1 ≤ S 0 1) (h02 : edgeUse p 0 2 ≤ S 0 2) (h03 : edgeUse p 0 3 ≤ S 0 3)
    (h12 : edgeUse p 1 2 ≤ S 1 2) (h13 : edgeUse p 1 3 ≤ S 1 3) (h23 : edgeUse p 2 3 ≤ S 2 3) :
    ∀ u v, u ≠ v → edgeUse p u v ≤ S u v := by
  intro u v huv
  fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | assumption | (rwa [edgeUse_symm, hS])


end PlanarPathPairableFourRouting
