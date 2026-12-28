import Lean
open Lean Meta Elab Command
theorem t1 (a b : Int) (h : a < b) : a + 1 ≤ b := by omega
theorem t2 (a b : Int) : (a+b)*(a+b) = a*a+2*a*b+b*b := by grind
theorem t4 {α} [Lean.Grind.CommRing α] (a b : α) : (a+b)*(a+b) = a*a+2*a*b+b*b := by grind
theorem t5 (a b : Int) (h : max a b = a) : b ≤ a := by omega
theorem t6 (a b : Nat) (h : a % 5 = 3) (g: a ∣ b): a - 2 + 1 ≠ 0 := by omega
theorem t12 (a b : Nat) : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
theorem t15 (p : Prop) [Decidable p] (a b : Int) (h : p → a ≤ b) (g: ¬p → a < b): a ≤ b := by by_cases h : p <;> simp_all <;> omega

partial def paths (root : Name) : CoreM Unit := do
  let env ← getEnv
  -- compute set of constants that use choice
  let mut memo : NameMap Bool := {}
  let rec go (n : Name) : StateT (NameMap Bool) CoreM Bool := do
    if n == ``Classical.choice then return true
    if let some b := (← get).find? n then return b
    modify (·.insert n false)
    let some ci := env.find? n | return false
    let mut r := false
    for m in ci.getUsedConstantsAsSet do
      if ← go m then r := true
    modify (·.insert n r)
    return r
  let (_, st) ← (go root).run memo
  let bad := st.toList.filter (·.2) |>.map (·.1)
  -- print those which directly reference Classical.*
  let mut out := #[]
  for n in bad do
    let some ci := env.find? n | continue
    let ds := ci.getUsedConstantsAsSet.toList.filter fun m => m == ``Classical.choice || (st.find? m == some true)
    out := out.push m!"{n} <- {ds}"
  logInfo (MessageData.joinSep out.toList "\n")
run_cmd liftCoreM (paths ``t1)
run_cmd liftCoreM (paths ``t2)
run_cmd liftCoreM (paths ``t4)
run_cmd liftCoreM (paths ``t5)
run_cmd liftCoreM (paths ``t6)
run_cmd liftCoreM (paths ``t12)
run_cmd liftCoreM (paths ``t15)
