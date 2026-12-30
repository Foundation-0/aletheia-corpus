namespace CleanPartial
partial def f (n : Nat) : Nat := f (n + 1)
theorem t : f 1 = f 1 := rfl
end CleanPartial
