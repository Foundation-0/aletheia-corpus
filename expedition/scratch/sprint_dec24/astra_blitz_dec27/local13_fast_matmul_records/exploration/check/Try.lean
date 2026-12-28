import Init
#check List.getD
#check List.ofFn
#check List.map_congr_left
#check List.finRange
#check List.all_eq_true
#check Int.mul_add
#check Int.add_mul
#check List.map_zipWith
#check List.map_map
#check List.all_eq_true_iff
#check List.mem_finRange
#check List.getElem_map
#check List.map_foldl
#check List.getElem?_map
#check List.getD_eq_getElem?_getD
#check List.map_ofFn
#check List.ofFn_get
#check Int.natAbs
#check List.length_zipWith
#check List.foldl_map
#check List.foldl_cons
theorem simple (a b c d : Int) : (a+b)*(c-d) + b*d - a*c = b*c - a*d := by grind
#print axioms simple
