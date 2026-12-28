import SimplicialTopology
open SimplicialTopology
theorem x : (K5.deleteEdge (3, 4)).edges.length + 6 < 3 * K5.verts.length := by decide +kernel
