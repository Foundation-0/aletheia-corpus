import ExtremalRamsey.RowSearch

/-! The search for 6 vertices, in its own file so that the build can run both searches at once. -/

namespace ExtremalRamsey.Graph

/-- The search on 6 vertices finds nothing. -/
theorem search6 : noC4Table 6 2 5 16 [] = true := by decide +kernel

end ExtremalRamsey.Graph
