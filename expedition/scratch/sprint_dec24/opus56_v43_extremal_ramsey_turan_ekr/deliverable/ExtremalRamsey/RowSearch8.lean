import ExtremalRamsey.RowSearch

/-! The search for 8 vertices, in its own file so that the build can run both searches at once. -/

namespace ExtremalRamsey.Graph

/-- The search for a graph on 8 vertices with all degrees 3 finds nothing. The first row is `14`: vertex
`0` has the neighbours `1, 2, 3`. -/
theorem search8 : noC4Table 8 3 3 24 [14] = true := by decide +kernel

end ExtremalRamsey.Graph
