-- sorting network on three naturals via min/max arithmetic: no lists
def run (n : Nat) : Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun acc => acc) (fun m ih acc => 
  force (Nat.mod (Nat.mul m 7919) 16777216) fun a => force (Nat.mod (Nat.mul m 104729) 16777216) fun b => force (Nat.mod (Nat.mul m 1299709) 16777216) fun c =>
  force (Nat.add acc (Nat.mod (Nat.add (Nat.add (Nat.mul a a) (Nat.mul b b)) (Nat.mul c c)) 1024)) ih) n
theorem t : Nat.ble 1 (run NNN 0) = true := by decide +kernel
