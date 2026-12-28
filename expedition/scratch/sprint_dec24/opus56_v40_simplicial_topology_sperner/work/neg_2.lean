import SimplicialTopology
open SimplicialTopology
theorem x : orientB proj6.edges proj6.tris (signOf proj6.tris [1,1,1,1,1,1,1,1,1,1]) = true := by decide +kernel
