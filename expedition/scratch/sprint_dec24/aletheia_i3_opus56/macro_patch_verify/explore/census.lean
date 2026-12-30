import Lean
open Lean Meta
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mods := args.toArray.map String.toName
  let env ← importModules (mods.map ({ module := · })) {}
  let ctx : Core.Context := { fileName := "", fileMap := default, options := {}, maxHeartbeats := 0 }
  let act : MetaM Unit := do
    let env ← getEnv
    for m in mods do
      let some i := env.header.moduleNames.idxOf? m | throwError "no {m}"
      let d := env.header.moduleData[i]!
      let mut used : NameSet := {}
      for c in d.constants do
        for u in c.type.getUsedConstants do used := used.insert u
        if let some v := c.value? (allowOpaque := true) then for u in v.getUsedConstants do used := used.insert u
      for c in d.constants do
        let isP ← try isProp c.type catch _ => pure false
        let kind := match c with | .thmInfo _ => "thm" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque" | .axiomInfo _ => "axiom" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .quotInfo _ => "quot"
        unless isP && kind ∉ ["rec", "ctor"] || kind == "axiom" do continue
        let r := declRangeExt.find? (level := .server) env c.name
        IO.println s!"{kind}\t{if r.isSome then "RANGE" else "-"}\t{if used.contains c.name then "used" else "UNUSED"}\t{repr c.name}\t{(toString (← ppExpr c.type)).replace "\n" " " |>.take 170}"
  let _ ← act.run'.toIO ctx { env }
  return 0
