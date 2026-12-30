import Init
set_option linter.unusedVariables false
/-- force a Nat before continuing -/
@[reducible] def force {α : Type} (x : Nat) (f : Nat → α) : α := Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) x
def ins (x : Nat) (l : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) [x] (fun y ys ih => Bool.rec (motive := fun _ => List Nat) (y :: ih) (x :: y :: ys) (Nat.ble x y)) l
def item (s : Nat) : List Nat := force (Nat.mod (Nat.mul s 7919) 16777216) fun a => force (Nat.mod (Nat.mul s 104729) 16777216) fun b => force (Nat.mod (Nat.mul s 1299709) 16777216) fun c => ins a (ins b (ins c []))
def code (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun y _ ih => Nat.add y (Nat.mul 16777216 ih)) l
def run (n : Nat) : Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun acc => acc) (fun m ih acc => force (Nat.add acc (Nat.mod (code (item m)) 1024)) ih) n
theorem t : Nat.ble 1 (run 5000 0) = true := by decide +kernel
