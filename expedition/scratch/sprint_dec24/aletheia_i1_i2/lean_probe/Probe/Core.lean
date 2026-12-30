namespace Probe

theorem lit_sum : 40 + 2 = 42 := rfl

theorem weak_target {m : Nat} (hm : m = 2) : m + m = 4 := by subst hm; rfl

end Probe
