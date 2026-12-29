import Lean
import OreStrong
open Lean Elab Command

/-- Check every constant whose name mentions `OreStrong` (including private auxiliaries):
the only axioms allowed are `propext` and `Quot.sound`. -/
elab "#audit_ore_strong" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Quot.sound]
  let mut n := 0
  let mut thms := 0
  let mut bad : Array (Name × Array Name) := #[]
  let mut used : NameSet := {}
  for (nm, ci) in env.constants.toList do
    unless (nm.toString.splitOn "OreStrong").length > 1 do continue
    n := n + 1
    if ci matches .thmInfo _ then thms := thms + 1
    let axs ← liftCoreM <| collectAxioms nm
    for a in axs do used := used.insert a
    let off := axs.filter (fun a => !allowed.contains a)
    unless off.isEmpty do bad := bad.push (nm, off)
  if n == 0 then throwError "no OreStrong constants found"
  unless bad.isEmpty do
    throwError m!"axiom audit FAILED for {bad.size} constants: {bad.toList}"
  logInfo m!"axiom audit OK: {n} constants ({thms} theorems) mention OreStrong; axioms used: {used.toList}"

#audit_ore_strong
#print axioms OreStrong.summary
