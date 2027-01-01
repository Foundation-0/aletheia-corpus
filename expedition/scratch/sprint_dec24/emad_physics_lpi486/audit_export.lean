import Lean

/- Run from repo after building the four roots and Checks. Stage the TSV using
   audit_emad_lean_graph.py --pack. This reads compiled terms, without replay. -/
open Lean

def inScope (m : Name) : Bool :=
  [`Physics, `Derivations, `Formulation, `Determination, `Bridge, `Limits,
   `Solution, `Reflection, `Checks].any (·.isPrefixOf m)

-- Include the same structural edges as Replay.lean, including recursor rules.
def edges (c : ConstantInfo) : NameSet :=
  c.getUsedConstantsAsSet ++ match c with
  | .inductInfo i => .ofList i.all
  | .ctorInfo i => NameSet.empty.insert i.induct
  | .recInfo i => i.rules.foldl (fun a r => (a.insert r.ctor) ++
      r.rhs.getUsedConstantsAsSet) (NameSet.ofList i.all)
  | _ => {}

def axiomsOf (env : Kernel.Environment) (roots : List Name) : IO NameSet := do
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  let mut axs : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| IO.userError s!"unknown {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe dependency {n}"
    if let .axiomInfo _ := ci then axs := axs.insert n
    for k in edges ci do todo := k :: todo
  return axs

def line (xs : Array Name) := String.intercalate "\t" ((xs.qsort Name.lt).toList.map toString)

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := if args.isEmpty then [`Checks] else args.map String.toName
  let env ← importModules (mods.toArray.map fun m => { module := m }) {} 0 (level := .private)
  let mut own : Std.HashMap Name Name := {}
  for m in env.header.moduleNames do
    if !inScope m then continue
    let some i := env.getModuleIdx? m | throw <| IO.userError s!"missing {m}"
    for ci in env.header.moduleData[i.toNat]!.constants do
      if env.getModuleIdxFor? ci.name != some i then continue
      if ci.isUnsafe || ci.isPartial then continue
      if let .axiomInfo _ := ci then throw <| IO.userError s!"local axiom {ci.name}"
      if let .opaqueInfo _ := ci then throw <| IO.userError s!"local opaque {ci.name}"
      own := own.insert ci.name m
  let k := env.toKernelEnv
  for n in own.keysArray.qsort Name.lt do
    let some ci := k.find? n | throw <| IO.userError s!"missing {n}"
    let refs := (edges ci).toArray.filter (own.contains ·)
    IO.println s!"{own[n]!}\t{n}\t{line refs}"
  for n in [`Physics.fromTrue, `Physics.oneLaw, `Physics.determination, `Equilibrium.Context.all_of_mu] do
    if own.contains n then IO.println s!"!\t{n}\t{line (← axiomsOf k [n]).toArray}"
  IO.println s!"!\t*\t{line (← axiomsOf k own.keysArray.toList).toArray}"
