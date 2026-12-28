import DiophantineReciprocity.Certificates
open DiophantineReciprocity
#print axioms check_sound
#print axioms sum_two_squares_iff
example : (pellPow 61 1766319049 226153980 64).1 ≠ 0 := by decide +kernel
example : (mat (List.replicate 64 1)).a = 17167680177565 := by decide +kernel
example : check ⟨.reciprocity, [.int 1999, .int 44, .int 1997, .int 44, .int 1, .int 1, .int 0, .int 0]⟩ = some .latticeSumFirst := by decide +kernel
