import DiscreteHodgeExpanders.GraphTools

/-!
# Bottleneck graphs

Two 4-cliques joined by two bridges (3-regular) or by one bridge (not regular).
-/

namespace DiscreteHodgeExpanders

open Graph

/-- Membership of an unordered pair in an edge list. -/
def inEdges (l : List (Nat × Nat)) (u v : Nat) : Bool :=
  l.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

/-- Two 4-cliques, each missing one edge, joined by two bridges. This graph is 3-regular. -/
def twoBridge : Graph 8 where
  adj u v := inEdges [(0,1),(0,2),(0,3),(1,2),(1,3),(4,5),(4,6),(4,7),(5,6),(5,7),(2,6),(3,7)]
    u.val v.val
  symm := by decide +kernel
  irrefl := by decide +kernel

/-- Two full 4-cliques joined by one bridge. This graph is not regular. -/
def oneBridge : Graph 8 where
  adj u v := inEdges [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7),(3,7)]
    u.val v.val
  symm := by decide +kernel
  irrefl := by decide +kernel

theorem twoBridge_regular : twoBridge.Regular 3 := by decide +kernel

theorem oneBridge_degrees : card (oneBridge.adj 0) = 3 ∧ card (oneBridge.adj 3) = 4 := by
  decide +kernel

/-- Joining two full 4-cliques by one bridge breaks regularity for every degree. -/
theorem oneBridge_not_regular (d : Nat) : ¬ oneBridge.Regular d := fun h => by
  have h0 := h 0
  have h3 := h 3
  rw [oneBridge_degrees.1] at h0
  rw [oneBridge_degrees.2] at h3
  omega
