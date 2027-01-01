import Lean.Replay
import LeanExport.Parse
import Lean.Util.ReplaceExpr

open Lean

-- Mirror the documented metadata erasure, independently of the writer.
-- ConstantInfo BEq uses Expr.eqv, modulo binder spelling and annotations.
partial def clean (x : Expr) : Expr :=
  x.replace fun e => match e with
    | .mdata _ b => some (clean b)
    | .letE n t v b true => some (.letE n (clean t) (clean v) (clean b) false)
    | _ => none

def normalized : ConstantInfo → ConstantInfo
  | .axiomInfo v => .axiomInfo {v with type := clean v.type}
  | .defnInfo v => .defnInfo {v with type := clean v.type, value := clean v.value}
  | .opaqueInfo v => .opaqueInfo {v with type := clean v.type, value := clean v.value}
  | .thmInfo v => .thmInfo {v with type := clean v.type, value := clean v.value}
  | .quotInfo v => .quotInfo {v with type := clean v.type}
  | .inductInfo v => .inductInfo {v with type := clean v.type}
  | .ctorInfo v => .ctorInfo {v with type := clean v.type}
  | .recInfo v => .recInfo {v with type := clean v.type, rules := v.rules.map fun r => {r with rhs := clean r.rhs}}

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .thmInfo _ => "thm"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

def fail {α : Type} (s : String) : IO α := throw <| IO.userError s
def flag (c : ConstantInfo) : IO Nat := do
  if c matches .axiomInfo .. then
    match c.name with
    | `propext => return 1
    | `Classical.choice => return 2
    | `Quot.sound => return 4
    | n => fail s!"unexpected axiom {n}"
  else return 0

-- Fixed point, including cyclic inductive groups. No cached collectAxioms answers.
def propagate (deps : Array (Array Nat)) (initial : Array Nat) : IO (Array Nat) := do
  let mut masks := initial
  let mut rounds := 0
  repeat
    rounds := rounds+1
    let mut changed := 0
    for i in [:deps.size] do
      let old := masks[i]!
      let mut m := old
      for j in deps[i]! do m := m ||| masks[j]!
      if m != old then
        changed := changed + 1
        masks := masks.set! i m
    if changed == 0 then break
  IO.println s!"fixed_point_passes {rounds}"
  return masks

def count (a : Std.HashMap String Nat) (k : String) : Std.HashMap String Nat :=
  a.insert k (a.getD k 0 + 1)

-- Three relations: audit, CollectAxioms (quotients special), and package closure.
def direct (c : ConstantInfo) : NameSet :=
  let s := c.type.getUsedConstantsAsSet
  match c with
  | .inductInfo v => s ++ NameSet.ofList v.ctors
  | _ => match c.value? true with
    | none => s
    | some e => s ++ e.getUsedConstantsAsSet

abbrev RecIndex := NameMap NameSet
def indexRec (rs : RecIndex) (c : ConstantInfo) : RecIndex := Id.run do
  let .recInfo v := c | return rs
  return v.all.foldl (fun acc n => acc.insert n ((acc.getD n {}).insert v.name)) rs

def literals (s : NameSet) (e : Expr) : NameSet := Id.run do
  let mut a := s
  if (e.find? (fun x => x matches .lit (.natVal _))).isSome then a := a.insert `Nat
  if (e.find? (fun x => x matches .lit (.strVal _))).isSome then
    a := (a.insert `Char.ofNat).insert `String.ofList
  return a

def packageRefs (rs : RecIndex) (c : ConstantInfo) (d : NameSet) : NameSet :=
  let s := literals d c.type
  match c with
  | .quotInfo _ => s ++ NameSet.ofList [`Eq, `Quot, `Quot.mk, `Quot.lift, `Quot.ind]
  | .ctorInfo v => s.insert v.induct
  | .recInfo v => v.rules.foldl (fun a r =>
      literals ((a.insert r.ctor) ++ r.rhs.getUsedConstantsAsSet) r.rhs) (s ++ NameSet.ofList v.all)
  | .inductInfo v => s ++ NameSet.ofList v.all ++ rs.getD v.name {}
  | _ => match c.value? true with
    | some e => literals s e
    | none => s

def link (ids : Std.HashMap Name Nat) (n : Name) (s : NameSet) : IO (Array Nat) := do
  let mut a := #[]
  for w in s do
    let some j := ids[w]? | fail s!"missing dependency {w} of {n}"
    a := a.push j
  return a

def reach (g : Array (Array Nat)) (roots : Array Nat) : Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut todo := roots
  while let some i := todo.back? do
    todo := todo.pop
    if seen.contains i then continue
    seen := seen.insert i
    todo := todo ++ g[i]!
  return seen.size

def inventory (env : Environment) (dir : System.FilePath) : IO Unit := do
  let mods ← IO.FS.Handle.mk (dir / "modules.tsv") .write
  for m in env.header.moduleNames do
    mods.putStrLn s!"{m}\t{← findOLean m}"
  mods.flush

def compareAll (env : Environment) (ex : LeanExport.ExportedEnv)
    (roots : Array Name) (dir : System.FilePath) : IO Unit := do
  let mut ids : Std.HashMap Name Nat := {}
  let mut er : RecIndex := {}
  let mut br : RecIndex := {}
  for n in ex.constOrder, i in [:ex.constOrder.size] do
    if ids.contains n then fail s!"duplicate {n}"
    ids := ids.insert n i
    let some c := ex.constMap[n]? | fail s!"order mismatch {n}"
    br := indexRec br c
  unless ids.size == ex.constMap.size do fail "unindexed records"
  let mut rootIds := #[]
  for n in roots do
    unless env.constants.map₁[n]? matches some (.thmInfo _) do fail s!"expected theorem {n}"
    let some i := ids[n]? | fail s!"missing required root {n}"
    rootIds := rootIds.push i
  let mut counts : Std.HashMap String Nat := {}
  for (n,c) in env.constants.map₁ do
    er := indexRec er c
    if !ids.contains n then
      counts := count counts (if c.isUnsafe then "out_unsafe" else if c.isPartial then "out_partial" else "out_safe")
  let mut dep := #[]
  let mut pack := #[]
  let mut api := #[]
  let mut bits := #[]
  let mut edges := 0
  let mut normal := 0
  let mut ruleCount := 0
  let mut metadata := 0
  let mut ax := 0
  for n in ex.constOrder do
    let some a := env.constants.map₁[n]? | fail s!"foreign record {n}"
    let some b := ex.constMap[n]? | fail s!"missing record {n}"
    if a.isUnsafe || a.isPartial then fail s!"unsafe or partial {n}"
    if n != a.name || n != b.name || kind a != kind b then fail s!"name or kind mismatch {n}"
    if a.levelParams != b.levelParams then fail s!"universe parameters mismatch {n}"
    let da := direct a
    let db := direct b
    let pa := packageRefs er a da
    let pb := packageRefs br b db
    if a != b then
      let x := normalized a
      if x.type != b.type then
        if x.type.getForallArity != b.type.getForallArity then
          fail s!"statement arity mismatch {n} {x.type.getForallArity} vs {b.type.getForallArity}"
        fail s!"statement mismatch {n}"
      if x.value? true != b.value? true then
        if da.toList != db.toList then fail s!"body dependency mismatch {n}"
        fail s!"body mismatch {n}"
      if x != b then fail s!"declaration or package mismatch {n}"
      counts := count counts "normalized"
    if !Expr.equal a.type b.type then counts := count counts "different_raw_type"
    if let some av := a.value? true then
      let some bv := b.value? true | fail s!"missing body {n}"
      if !Expr.equal av bv then counts := count counts "different_raw_body"
    if da.toList != db.toList || pa.toList != pb.toList then fail s!"edge mismatch {n}"
    let js ← link ids n pb
    let ds ← link ids n db
    pack := pack.push js
    dep := dep.push ds
    api := api.push (if a matches .quotInfo .. then #[] else ds)
    normal := normal + ds.size
    edges := edges + js.size
    let bit ← flag b
    ax := ax ||| bit
    bits := bits.push bit
    counts := count counts (kind a)
    if let .recInfo v := a then ruleCount := ruleCount + v.rules.length
    if let .inductInfo v := a then
      if v.all.length > 1 then counts := count counts "mutual_inductives"
      if v.numNested > 0 then counts := count counts "nested_inductives"
    else
      for w in a.all do
        if !ids.contains w then
          unless env.constants.map₁.contains w do fail s!"unresolved all field {n} {w}"
          metadata := metadata + 1
  let total := reach pack rootIds
  unless total == ids.size do fail s!"extraneous records {ids.size-total}"
  let raw ← propagate api bits
  let ordinary ← propagate dep bits
  let fixed ← propagate pack bits
  let arcs ← IO.FS.Handle.mk (dir / "edges.tsv") .write
  let log ← IO.FS.Handle.mk (dir / "masks.tsv") .write
  for n in ex.constOrder, i in [:ids.size] do
    let some c := ex.constMap[n]? | fail "missing record"
    arcs.putStrLn s!"{kind c}\t{String.intercalate "," (api[i]!.toList.map toString)}"
    log.putStrLn s!"{n}\t{raw[i]!}\t{ordinary[i]!}\t{fixed[i]!}"
  log.flush
  arcs.flush
  let results ← IO.FS.Handle.mk (dir / "roots.tsv") .write
  for n in roots, i in rootIds do
    let some c := env.constants.map₁[n]? | fail "lost root"
    results.putStrLn s!"{n}\t{c.type.getForallArity}\t{reach dep #[i]}\t{raw[i]!}\t{ordinary[i]!}\t{fixed[i]!}"
  results.flush
  IO.println s!"roots {roots.size}\nrecords {ids.size}\nmodules {env.header.moduleNames.size}\naudit_reachable {reach dep rootIds}\naudit_edges {normal}\npackage_edges {edges}\nrules {ruleCount}\nall_external {metadata}\naxiom_mask {ax}"
  for (k,v) in counts.toList.mergeSort (fun x y => x.1 < y.1) do IO.println s!"{k} {v}"
  IO.println "MATCH"

-- Enumerate proof-module occurrences separately, including those outside the requested closure.
def localAudit (env : Environment) (dir : System.FilePath) : IO Unit := do
  let scope ← IO.FS.Handle.mk (dir / "scope.tsv") .write
  let mut project : NameSet := {}
  let mut fresh : NameSet := {}
  for row in ← IO.FS.lines (dir / "scope.txt") do
    let [g,m] := row.splitOn "\t" | fail row
    project := project.insert m.toName
    if g == "new" then fresh := fresh.insert m.toName
  let mut combined := #[]
  let mut added := #[]
  let mut seenMods : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if !project.contains m then continue
    seenMods := seenMods.insert m
    for n in data.constNames do
      let some c := env.constants.map₁[n]? | fail s!"missing local {n}"
      scope.putStrLn s!"{m}\t{n}\t{kind c}\t{c.isUnsafe}\t{c.isPartial}"
      combined := combined.push n
      if fresh.contains m then added := added.push n
  scope.flush
  if project.toList != seenMods.toList then fail "missing project module"
  for (k,group) in [("ExpandedProofs",added), ("Combined",combined)] do
    let mut todo := group
    let mut seen : NameSet := {}
    let mut bits := 0
    while let some n := todo.back? do
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some c := env.constants.map₁[n]? | fail s!"missing helper {n}"
      bits := bits ||| (← flag c)
      todo := todo ++ (direct c).toArray
    IO.println s!"{k} {group.size} {seen.size} {bits}"

def main (args : List String) : IO Unit := do
  let [mod,path,base] := args | fail "module export scratch"
  let dir := System.FilePath.mk base
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod.toName}] {}
  inventory env dir
  if path == "-" then return
  let roots := (← IO.FS.lines (dir / "roots.txt")).map String.toName
  if roots.isEmpty || (NameSet.ofArray roots).size != roots.size then fail "empty or duplicate roots"
  if ← (dir / "scope.txt").pathExists then localAudit env dir
  let ex ← IO.FS.withFile path .read fun h => LeanExport.parseStream (.ofHandle h)
  compareAll env ex roots dir
