namespace EmptyStructure
structure Never where
  impossible : False
theorem t (x : Never) : (0 : Nat) = 1 := False.elim x.impossible
end EmptyStructure
