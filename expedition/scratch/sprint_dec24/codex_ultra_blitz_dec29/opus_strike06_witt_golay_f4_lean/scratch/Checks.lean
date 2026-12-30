#check @List.Nodup.subperm
#check @List.Subperm.length_le
#check @List.range_add
#check @List.nodup_range
#check @Nat.testBit_xor
#check @Nat.testBit_and
#check @Nat.testBit_lt_two_pow
#check @Nat.testBit_two_pow_add_eq
#check @Nat.testBit_two_pow_add_gt
#check @Nat.xor_comm
#check @Nat.xor_assoc
#check @Nat.xor_self
#check @Nat.zero_xor
#check @Nat.eq_of_testBit_eq
#check @List.countP_eq_length_filter
#check @List.sum_append
#check @List.mem_range
#check @List.Nodup.count
#check @List.count_eq_one_of_mem
#check @Nat.log2
#check @List.flatMap
#check @List.Pairwise
#check @Int.emod_emod_of_dvd
#check @List.nodup_iff_count_le_one
example : (5 : Nat) ^^^ 3 = 6 := by decide
example (a b c : Int) : (a + b) * c = a * c + b * c := by grind
