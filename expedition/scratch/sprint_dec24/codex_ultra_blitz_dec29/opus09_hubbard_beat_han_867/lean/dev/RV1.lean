import Init
set_option linter.unusedVariables false
/-- force a Nat before continuing -/
@[reducible] def force {α : Type} (x : Nat) (f : Nat → α) : α := Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) x
def run (n : Nat) : Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun acc => acc) (fun m ih acc => force (Nat.add acc (Nat.mod (Nat.mul m 7919) 1024)) ih) n
theorem t : Nat.ble 1 (run 10000 0) = true := by decide +kernel
