def run (n : Nat) : Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun acc => acc) (fun m ih acc => force (Nat.add acc (Nat.mod (Nat.mul m 7919) 1024)) ih) n
theorem t : Nat.ble 1 (run NNN 0) = true := by decide +kernel
