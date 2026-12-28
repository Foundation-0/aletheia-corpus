import DiscreteHodgeExpanders.GraphTools

/-!
# The three-dimensional cube

A bipartite graph, so the eigenvalue `-3` is present.
-/

namespace DiscreteHodgeExpanders

open Graph

/-- The cube: binary words of length three that differ in one place. -/
def cube : Graph 8 where
  adj u v := u.val ^^^ v.val == 1 || u.val ^^^ v.val == 2 || u.val ^^^ v.val == 4
  symm := by decide +kernel
  irrefl := by decide +kernel

theorem cube_regular : cube.Regular 3 := by decide +kernel
