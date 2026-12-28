import DiscreteGeometryConvexity.ParityData

/-!
# Concrete polygons and coverage of the checker

Each polygon is given by the coordinates of its boundary lattice points in counterclockwise order. The
statement `ValidPick a2 i xs ys` says that the polygon has a valid triangulation, double area `a2` and `i`
interior lattice points, and that Pick's formula holds. The certificates come from `certificates.json`.
-/

namespace DiscreteGeometryConvexity

/-- The double area is computed, not only certified: an L shape has double area ten. -/
theorem l_shape_shoelace : shoelace [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨1, 3⟩, ⟨0, 3⟩,
    ⟨0, 2⟩, ⟨0, 1⟩] = 10 := by decide

/-- The unit square: no interior point, four boundary points. -/
theorem unit_square : ValidPick 2 0 [0, 0, 1, 1] [1, 0, 0, 1] :=
  check_sound ⟨12, [[2, 0], [0, 0, 1, 1], [1, 0, 0, 1], [0, 0, 1, 0, 0, 1], [1, 0, 1, 1]]⟩
    (by decide +kernel)

/-- The right triangle with legs of length three. -/
theorem right_triangle_three : ValidPick 9 1 [2, 1, 0, 0, 0, 0, 1, 2, 3] [1, 2, 3, 2, 1, 0, 0, 0, 0] :=
  check_sound ⟨12, [[9, 1], [2, 1, 0, 0, 0, 0, 1, 2, 3], [1, 2, 3, 2, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 1],
    [1, 0, 1, 1], [3, 0, 0, 2], [2, 0, 2, 0], [0, 0, 1, 2], [6, 0, 0, 3], [5, 0, 2, 1], [6, 1], [7, 0, 3,
    0]]⟩
    (by decide +kernel)

/-- The right triangle with legs of length four. -/
theorem right_triangle_four : ValidPick 16 3 [3, 2, 1, 0, 0, 0, 0, 0, 1, 2, 3, 4] [1, 2, 3, 4, 3, 2, 1, 0,
    0, 0, 0, 0] :=
  check_sound ⟨12, [[16, 3], [3, 2, 1, 0, 0, 0, 0, 0, 1, 2, 3, 4], [1, 2, 3, 4, 3, 2, 1, 0, 0, 0, 0, 0], [0,
    0, 1, 0, 0, 1], [1, 0, 1, 1], [3, 0, 0, 2], [2, 0, 2, 0], [0, 0, 1, 2], [6, 0, 0, 3], [5, 0, 2, 1], [0,
    0, 1, 3], [9, 0, 0, 4], [8, 0, 2, 2], [7, 1], [10, 0, 3, 0], [0, 1], [10, 0, 3, 1], [9, 1], [10, 0, 4,
    0]]⟩
    (by decide +kernel)

/-- The square with side three. -/
theorem square_three : ValidPick 18 4 [2, 1, 0, 0, 0, 0, 1, 2, 3, 3, 3, 3] [3, 3, 3, 2, 1, 0, 0, 0, 0, 1, 2,
    3] :=
  check_sound ⟨12, [[18, 4], [2, 1, 0, 0, 0, 0, 1, 2, 3, 3, 3, 3], [3, 3, 3, 2, 1, 0, 0, 0, 0, 1, 2, 3], [0,
    0, 1, 0, 0, 1], [1, 0, 1, 1], [3, 0, 0, 2], [2, 0, 2, 0], [0, 0, 1, 2], [6, 0, 0, 3], [5, 0, 2, 1], [0,
    0, 1, 3], [8, 0, 2, 2], [6, 1], [9, 0, 3, 0], [0, 1], [9, 0, 3, 1], [0, 0, 2, 3], [10, 0, 3, 2], [8, 1],
    [0, 1], [0, 0, 3, 3]]⟩
    (by decide +kernel)

/-- An L shape of five unit squares, not convex. -/
theorem l_shape : ValidPick 10 0 [2, 1, 1, 1, 0, 0, 0, 0, 1, 2, 3, 3] [1, 1, 2, 3, 3, 2, 1, 0, 0, 0, 0, 1]
    :=
  check_sound ⟨12, [[10, 0], [2, 1, 1, 1, 0, 0, 0, 0, 1, 2, 3, 3], [1, 1, 2, 3, 3, 2, 1, 0, 0, 0, 0, 1], [0,
    0, 1, 0, 0, 1], [1, 0, 1, 1], [3, 0, 0, 2], [2, 0, 2, 0], [0, 0, 1, 2], [6, 0, 0, 3], [6, 0, 1, 3], [5,
    0, 2, 1], [8, 0, 3, 0], [10, 0, 3, 1]]⟩
    (by decide +kernel)

/-- An L shape with arms of width two, not convex. -/
theorem thick_l_shape : ValidPick 24 5 [3, 2, 2, 2, 1, 0, 0, 0, 0, 0, 1, 2, 3, 4, 4, 4] [2, 2, 3, 4, 4, 4,
    3, 2, 1, 0, 0, 0, 0, 0, 1, 2] :=
  check_sound ⟨12, [[24, 5], [3, 2, 2, 2, 1, 0, 0, 0, 0, 0, 1, 2, 3, 4, 4, 4], [2, 2, 3, 4, 4, 4, 3, 2, 1,
    0, 0, 0, 0, 0, 1, 2], [0, 0, 1, 0, 0, 1], [1, 0, 1, 1], [3, 0, 0, 2], [2, 0, 2, 0], [0, 0, 1, 2], [6, 0,
    0, 3], [5, 0, 2, 1], [0, 0, 1, 3], [9, 0, 0, 4], [8, 0, 2, 2], [0, 0, 1, 4], [11, 0, 2, 3], [7, 1], [12,
    0, 3, 0], [0, 1], [12, 0, 3, 1], [0, 1], [0, 0, 2, 4], [8, 1], [12, 0, 4, 0], [0, 0, 3, 2], [13, 0, 4,
    1], [13, 1], [0, 0, 4, 2]]⟩
    (by decide +kernel)

/-- A U shape of five unit squares, not convex. -/
theorem u_shape : ValidPick 10 0 [2, 2, 1, 1, 0, 0, 0, 1, 2, 3, 3, 3] [2, 1, 1, 2, 2, 1, 0, 0, 0, 0, 1, 2]
    :=
  check_sound ⟨12, [[10, 0], [2, 2, 1, 1, 0, 0, 0, 1, 2, 3, 3, 3], [2, 1, 1, 2, 2, 1, 0, 0, 0, 0, 1, 2], [0,
    0, 1, 0, 0, 1], [1, 0, 1, 1], [3, 0, 0, 2], [2, 0, 2, 0], [0, 0, 1, 2], [4, 0, 2, 1], [6, 0, 3, 0], [8,
    0, 3, 1], [9, 0, 2, 2], [9, 0, 3, 2]]⟩
    (by decide +kernel)

/-- A parallelogram that is a sheared square with side two. -/
theorem sheared_parallelogram : ValidPick 8 1 [5, 4, 2, 0, 1, 2, 4, 6] [2, 2, 1, 0, 0, 0, 1, 2] :=
  check_sound ⟨12, [[8, 1], [5, 4, 2, 0, 1, 2, 4, 6], [2, 2, 1, 0, 0, 0, 1, 2], [0, 0, 1, 0, 2, 1], [1, 0,
    3, 1], [2, 0, 2, 0], [4, 0, 4, 1], [0, 0, 4, 2], [4, 0, 5, 2], [7, 1], [5, 0, 6, 2]]⟩
    (by decide +kernel)

/-- A sheared strip of three unit squares. -/
theorem sheared_strip : ValidPick 6 0 [3, 2, 1, 0, 1, 2, 3, 4] [4, 3, 2, 0, 1, 2, 3, 5] :=
  check_sound ⟨12, [[6, 0], [3, 2, 1, 0, 1, 2, 3, 4], [4, 3, 2, 0, 1, 2, 3, 5], [0, 0, 1, 1, 1, 2], [1, 0,
    2, 3], [2, 0, 2, 2], [4, 0, 3, 4], [4, 0, 3, 3], [6, 0, 4, 5]]⟩
    (by decide +kernel)

/-- Every kind of certificate is accepted at least four times and refused at least four times. -/
theorem every_kind_used : (List.range 14).all (fun k =>
    decide (4 ≤ (allRows.filter fun r => r.1 == k + 1 && r.2.2 == 0).length) &&
    decide (4 ≤ (allRows.filter fun r => r.1 == k + 1 && r.2.2 != 0).length)) = true := by decide +kernel

/-- All fault codes. -/
def allFaults : List FaultCode :=
  [.unknownKind, .badArity, .badShape, .badSize, .badDenominator, .negativeWeight, .indexRange, .duplicateIndex,
   .weightSum, .partsOverlap, .pointMismatch, .affineMismatch, .supportTooLarge,
   .tooFewSets, .witnessFails, .multiplierFails,
   .systemMismatch, .dualNegative, .dualNotSeparating, .pointBeyondPlane, .queryNotSeparated,
   .primalInfeasible, .dualInfeasible, .valueGap,
   .degenerate, .notElementary, .pointOutside, .pointIsCorner,
   .notUnitTriangle, .vertexRepeated, .trianglesOverlap, .badStep, .boundaryMismatch, .areaMismatch,
   .interiorMismatch, .badParameter, .volumeMismatch, .countMismatch, .notLeftTurn, .pointOutsideHull]

theorem mem_allFaults (c : FaultCode) : c ∈ allFaults := by cases c <;> decide

/-- Every fault occurs in at least ten rows. -/
theorem every_fault_used : allFaults.all (fun c =>
    decide (10 ≤ (allRows.filter fun r => r.2.2 == c.code).length)) = true := by decide +kernel

end DiscreteGeometryConvexity
