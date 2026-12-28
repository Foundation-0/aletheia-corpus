import Lean
open Lean Meta Elab Command
theorem t1 (a b : Int) (h : a < b) : a + 1 ≤ b := by omega
theorem t2 (a b : Int) : (a+b)*(a+b) = a*a+2*a*b+b*b := by grind
theorem t4 {α} [Lean.Grind.CommRing α] (a b : α) : (a+b)*(a+b) = a*a+2*a*b+b*b := by grind
theorem t6 (a b : Nat) (h : a % 5 = 3) (g: a ∣ b): a - 2 + 1 ≠ 0 := by omega
theorem t12 (a b : Nat) : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
theorem t15 (p : Prop) [Decidable p] (a b : Int) (h : p → a ≤ b) (g: ¬p → a < b): a ≤ b := by by_cases h : p <;> simp_all <;> omega
def isCl (n : Name) : Bool := (`Classical).isPrefixOf n
partial def go (env : Environment) (n : Name) : StateM (Std.HashMap Name Bool × Array (Name × List Name)) Bool := do
    if n == ``Classical.choice then return true
    if let some b := (← get).1[n]? then return b
    modify fun s => (s.1.insert n false, s.2)
    let some ci := env.find? n | return false
    let us := ci.getUsedConstantsAsSet.toList
    let mut r := false
    for m in us do
      if ← go env m then r := true
    modify fun s => (s.1.insert n r, if r && !isCl n && us.any isCl then s.2.push (n, us.filter isCl) else s.2)
    return r
def rep (root : Name) : CommandElabM Unit := do
  let env ← getEnv
  let (_, st) := (go env root).run ({}, #[])
  let nb : Nat := st.1.fold (fun (k:Nat) _ b => if b then k+1 else k) 0
  logInfo m!"{root}: tainted {nb}; leaves {st.2.size}: {st.2}"
run_cmd rep ``t1
run_cmd rep ``t2
run_cmd rep ``t4
run_cmd rep ``t6
run_cmd rep ``t12
run_cmd rep ``t15
