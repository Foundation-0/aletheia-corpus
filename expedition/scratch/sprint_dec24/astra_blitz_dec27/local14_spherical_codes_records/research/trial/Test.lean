import Init
#check List.sum_cons
#check Int.mul_self_nonneg
#check Int.add_mul
#check Int.le_trans
#check List.sum_append
#check List.all_eq_true
#check List.pairwise_cons
#check List.sum_map_add
#check List.sum_nonneg
#check Int.add_le_add
#check List.zipWith
#check List.mem_cons
#check List.sum_map_mul_left
#check Int.mul_assoc
#check Int.add_assoc
#check Int.add_left_comm
#check Int.add_comm
#check Int.sub_nonneg
#check Int.mul_nonneg
#check List.sum_replicate
#check List.foldr
#check Int.ofNat_add
example (a b : Int) : (a+b)*(a+b) = a*a+2*a*b+b*b := by grind
#print axioms Int.mul_self_nonneg
