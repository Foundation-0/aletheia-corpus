/-
  uncached_axiom_audit.lean
  Zero-dependency (Lean 4.37.1 toolchain `import Lean` only; zero Mathlib)
  uncached transitive fixed-point axiom auditor.

  Closes Lean 4's `Lean.CollectAxioms` premature-cache bug
  (`Lean/Util/CollectAxioms.lean`: inserting `seen.insert c #[]` before
  recursing into cyclic declarations during `.olean` `exportedAxiomsExt`
  serialization, which causes `#print axioms` and `Lean.collectAxioms` to
  silently drop axioms across module boundaries) as well as missing
  `recInfo.rules` / `inductInfo.all` kernel-closure edges.

  Usage:
    LEAN_PATH=<olean_dir> lean -M 2048 -j 1 --run uncached_axiom_audit.lean \
      <ModuleName> [--root <DeclName>]... [--allow <AxiomName>]... \
      [--strict-zero] [--all] [--compare-lean-cache] [--fail-on-cache-bug]

  Security note:
    By default this tool loads `.olean` files with `loadExts := false` (pure
    kernel `ConstantInfo` data, ZERO untrusted `@[init]` initializer execution).
    Pass `--compare-lean-cache` ONLY on trusted modules to enable
    `enableInitializersExecution` + `loadExts := true` and differentially
    compare against Lean's cached `exportedAxiomsExt` (`#print axioms`).

  Exit codes:
    0 : All audited roots pass allowed-axiom policy (and no cache under-report
        when `--fail-on-cache-bug` is passed).
    1 : Policy violation (unpermitted axiom) or cache-bug under-report with
        `--fail-on-cache-bug`.
    2 : CLI / module-loading / missing-root error.
-/
import Lean

open Lean

namespace UncachedAxiomAudit

structure Config where
  modName          : Name := .anonymous
  roots            : Array Name := #[]
  allowed          : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  strictZero       : Bool := false
  customAllow      : Bool := false
  includeAll       : Bool := false
  compareLeanCache : Bool := false
  failOnCacheBug   : Bool := false
  deriving Repr

def parseArgs (args : List String) : Except String Config := do
  let mut cfg : Config := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--root" :: r :: tl =>
      cfg := { cfg with roots := cfg.roots.push r.toName }
      rest := tl
    | "--allow" :: a :: tl =>
      let base := if cfg.customAllow then cfg.allowed else #[]
      cfg := { cfg with allowed := base.push a.toName, customAllow := true }
      rest := tl
    | "--strict-zero" :: tl =>
      cfg := { cfg with allowed := #[], strictZero := true, customAllow := true }
      rest := tl
    | "--all" :: tl =>
      cfg := { cfg with includeAll := true }
      rest := tl
    | "--compare-lean-cache" :: tl =>
      cfg := { cfg with compareLeanCache := true }
      rest := tl
    | "--fail-on-cache-bug" :: tl =>
      cfg := { cfg with compareLeanCache := true, failOnCacheBug := true }
      rest := tl
    | flag :: _ =>
      if flag.startsWith "-" then
        throw s!"unknown or incomplete flag: {flag}"
      else if cfg.modName == .anonymous then
        cfg := { cfg with modName := flag.toName }
        rest := rest.tail!
      else
        throw s!"unexpected positional argument: {flag}"
    | [] => break
  if cfg.modName == .anonymous then
    throw "usage: uncached_axiom_audit.lean <ModuleName> [--root <DeclName>]... [--allow <AxiomName>]... [--strict-zero] [--all] [--compare-lean-cache] [--fail-on-cache-bug]"
  return cfg

/-- Exact edge relation used by `Lean.CollectAxioms.collect` (minus caching). -/
def collectAxiomsEdges (c : ConstantInfo) : Array Name := Id.run do
  let mut out : Array Name := #[]
  match c with
  | .axiomInfo v  => out := v.type.getUsedConstants
  | .defnInfo v   => out := v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v    => out := v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => out := v.type.getUsedConstants ++ v.value.getUsedConstants
  | .quotInfo _   => out := #[]
  | .ctorInfo v   => out := v.type.getUsedConstants
  | .recInfo v    => out := v.type.getUsedConstants
  | .inductInfo v => out := v.type.getUsedConstants ++ v.ctors.toArray
  return out

abbrev RecIndex := Std.HashMap Name (Array Name)

def buildRecIndex (env : Environment) : RecIndex := Id.run do
  let mut idx : RecIndex := {}
  for (_, c) in env.constants.map₁ do
    if let .recInfo v := c then
      for ind in v.all do
        let prev := idx.getD ind #[]
        idx := idx.insert ind (prev.push v.name)
  return idx

/-- Hardened kernel-package edge relation (adds `inductInfo.all`, `ctorInfo.induct`,
    `recInfo.all` + `recInfo.rules`, `quotInfo.type`, and recursors attached to inductives). -/
def hardenedEdges (recIdx : RecIndex) (c : ConstantInfo) : Array Name := Id.run do
  let mut out := c.type.getUsedConstants
  if let some val := c.value? (allowOpaque := true) then
    out := out ++ val.getUsedConstants
  match c with
  | .inductInfo v =>
    out := out ++ v.all.toArray ++ v.ctors.toArray ++ (recIdx.getD v.name #[])
  | .ctorInfo v =>
    out := out.push v.induct
  | .recInfo v =>
    out := out ++ v.all.toArray
    for r in v.rules do
      out := out.push r.ctor
      out := out ++ r.rhs.getUsedConstants
  | _ => pure ()
  return out

structure GraphResult where
  nodeIds   : Std.HashMap Name Nat
  axiomList : Array Name
  masks     : Array Nat
  passes    : Nat

/-- Build reachable subgraph from `roots` and solve exact transitive axiom closure
    by monotonic fixed-point iteration using arbitrary-precision `Nat` bitmasks.
    Zero premature caching! -/
def solveUncachedFixedPoint
    (env : Environment)
    (edgeFn : ConstantInfo → Array Name)
    (roots : Array Name) : IO GraphResult := do
  let mut nodeIds : Std.HashMap Name Nat := {}
  let mut nodes : Array Name := #[]
  let mut queue : Array Name := #[]

  let addNode (n : Name) (ids : Std.HashMap Name Nat) (ns : Array Name) (q : Array Name) :=
    if ids.contains n then (ids, ns, q)
    else (ids.insert n ns.size, ns.push n, q.push n)

  for r in roots do
    let (ids', ns', q') := addNode r nodeIds nodes queue
    nodeIds := ids'; nodes := ns'; queue := q'

  let mut head := 0
  let mut adj : Array (Array Nat) := #[]
  let mut axiomIds : Std.HashMap Name Nat := {}
  let mut axiomList : Array Name := #[]
  let mut initialMasks : Array Nat := #[]

  while head < queue.size do
    let cur := queue[head]!
    head := head + 1
    let mut mask : Nat := 0
    let mut nbrs : Array Nat := #[]
    match env.find? cur with
    | some info =>
      if info matches .axiomInfo _ then
        let axIdx ←
          match axiomIds[cur]? with
          | some k => pure k
          | none =>
            let k := axiomList.size
            axiomIds := axiomIds.insert cur k
            axiomList := axiomList.push cur
            pure k
        mask := 1 <<< axIdx
      let mut seenLocal : Std.HashSet Nat := {}
      for dep in edgeFn info do
        let (ids', ns', q') := addNode dep nodeIds nodes queue
        nodeIds := ids'; nodes := ns'; queue := q'
        let depId := nodeIds[dep]!
        if !seenLocal.contains depId then
          seenLocal := seenLocal.insert depId
          nbrs := nbrs.push depId
    | none => pure ()
    adj := adj.push nbrs
    initialMasks := initialMasks.push mask

  -- Monotonic fixed-point propagation over arbitrary cycles (zero premature #[] sentinel).
  let mut masks := initialMasks
  let mut passes := 0
  repeat
    passes := passes + 1
    let mut changed := false
    for i in [:adj.size] do
      let old := masks[i]!
      let mut m := old
      for j in adj[i]! do
        m := m ||| masks[j]!
      if m != old then
        masks := masks.set! i m
        changed := true
    if !changed then break

  return { nodeIds, axiomList, masks, passes }

def decodeMask (axiomList : Array Name) (mask : Nat) : Array Name := Id.run do
  let mut out : Array Name := #[]
  for i in [:axiomList.size] do
    if ((mask >>> i) &&& 1) == 1 then
      out := out.push axiomList[i]!
  return out.qsort Name.lt

def diffArrays (a b : Array Name) : Array Name := Id.run do
  let mut bSet : NameSet := {}
  for x in b do bSet := bSet.insert x
  let mut out : Array Name := #[]
  for x in a do
    if !bSet.contains x then out := out.push x
  return out.qsort Name.lt

def moduleRoots (env : Environment) (modName : Name) (includeAll : Bool) : IO (Array Name) := do
  let mut found : Option Nat := none
  for i in [:env.header.moduleNames.size] do
    if env.header.moduleNames[i]! == modName then
      found := some i
      break
  let some idx := found
    | throw <| IO.userError s!"module '{modName}' not found in imported environment"
  let data := env.header.moduleData[idx]!
  let mut roots : Array Name := #[]
  for n in data.constNames do
    if includeAll || !n.isInternalDetail then
      roots := roots.push n
  return roots.qsort Name.lt

def runLeanCollectAxioms (env : Environment) (roots : Array Name) : IO (Std.HashMap Name (Array Name)) := do
  let ctx : Core.Context := { fileName := "<uncached_axiom_audit>", fileMap := default }
  let action : CoreM (Std.HashMap Name (Array Name)) := do
    let mut out : Std.HashMap Name (Array Name) := {}
    for r in roots do
      let axs ← Lean.collectAxioms r
      out := out.insert r (axs.qsort Name.lt)
    return out
  let (res, _) ← action.toIO ctx { env }
  return res

def formatNames (xs : Array Name) : String :=
  "[" ++ String.intercalate ", " (xs.toList.map toString) ++ "]"

end UncachedAxiomAudit

open UncachedAxiomAudit in
unsafe def main (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"ERROR: {e}"
      return 2

  initSearchPath (← findSysroot)
  -- Safe default: `loadExts := false` loads kernel constants as pure data with ZERO
  -- untrusted initializer execution. Opt-in `--compare-lean-cache` loads `exportedAxiomsExt`
  -- to differentially expose Lean's `#print axioms` premature-cache under-reporting.
  let rawEnv ←
    if cfg.compareLeanCache then
      enableInitializersExecution
      importModules #[{ module := cfg.modName }] {} (loadExts := true)
    else
      importModules #[{ module := cfg.modName }] {} (loadExts := false)
  let env := rawEnv.setExporting false

  let roots ←
    if cfg.roots.isEmpty then
      moduleRoots env cfg.modName cfg.includeAll
    else
      for r in cfg.roots do
        unless (env.find? r).isSome do
          IO.eprintln s!"ERROR: root declaration '{r}' not found in module '{cfg.modName}'"
          return 2
      pure cfg.roots

  let recIdx := buildRecIndex env
  let exactRes ← solveUncachedFixedPoint env collectAxiomsEdges roots
  let hardRes  ← solveUncachedFixedPoint env (hardenedEdges recIdx) roots
  let leanMap  ←
    if cfg.compareLeanCache then runLeanCollectAxioms rawEnv roots
    else pure ({} : Std.HashMap Name (Array Name))

  let mut allowedSet : NameSet := {}
  for a in cfg.allowed do allowedSet := allowedSet.insert a

  let mut policyViolations := 0
  let mut cacheBugCount := 0
  let mut kernelEdgeGaps := 0

  IO.println s!"MODULE {cfg.modName}"
  IO.println s!"MODE {if cfg.compareLeanCache then "uncached+compare-lean-cache" else "uncached-safe-data-only"}"
  IO.println s!"ROOTS_AUDITED {roots.size}"
  IO.println s!"ALLOWED_AXIOMS {formatNames (cfg.allowed.qsort Name.lt)}"
  IO.println s!"EXACT_GRAPH_NODES {exactRes.nodeIds.size} FIXED_POINT_PASSES {exactRes.passes}"
  IO.println s!"HARDENED_GRAPH_NODES {hardRes.nodeIds.size} FIXED_POINT_PASSES {hardRes.passes}"

  for r in roots do
    let exactId := exactRes.nodeIds[r]!
    let hardId  := hardRes.nodeIds[r]!
    let exactAxs := decodeMask exactRes.axiomList exactRes.masks[exactId]!
    let hardAxs  := decodeMask hardRes.axiomList hardRes.masks[hardId]!
    let leanAxs  := leanMap.getD r #[]

    let missedByLean := if cfg.compareLeanCache then diffArrays exactAxs leanAxs else #[]
    let extraKernel  := diffArrays hardAxs exactAxs
    let unpermitted  := hardAxs.filter fun a => !allowedSet.contains a

    if !missedByLean.isEmpty then
      cacheBugCount := cacheBugCount + 1
      IO.println s!"CACHE_UNDERREPORT {r} lean_collect={formatNames leanAxs} uncached_exact={formatNames exactAxs} missed={formatNames missedByLean}"

    if !extraKernel.isEmpty then
      kernelEdgeGaps := kernelEdgeGaps + 1
      IO.println s!"KERNEL_CLOSURE_EXTRA {r} exact={formatNames exactAxs} hardened={formatNames hardAxs} extra={formatNames extraKernel}"

    if !unpermitted.isEmpty then
      policyViolations := policyViolations + 1
      IO.println s!"UNPERMITTED_AXIOM {r} hardened={formatNames hardAxs} disallowed={formatNames unpermitted}"

    if missedByLean.isEmpty && extraKernel.isEmpty && unpermitted.isEmpty then
      IO.println s!"OK {r} axioms={formatNames hardAxs}"

  IO.println s!"SUMMARY policy_violations={policyViolations} cache_underreports={cacheBugCount} kernel_closure_extras={kernelEdgeGaps}"
  if policyViolations > 0 || (cfg.failOnCacheBug && cacheBugCount > 0) then
    return 1
  return 0
