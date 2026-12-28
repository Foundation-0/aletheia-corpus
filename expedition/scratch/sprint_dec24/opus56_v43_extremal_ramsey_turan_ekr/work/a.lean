open Lean in
#check @List.map_coe_finRange
theorem t (n) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp
