namespace CleanChoose
theorem ex : ∃ n : Nat, n > 10 := ⟨11, by decide⟩
theorem t : Classical.choose ex > 10 := Classical.choose_spec ex
end CleanChoose
