import Lean
import HarnessLisp

open Lean

-- Source syntax also covers examples that do not leave named declarations.
-- Comments and string literals cannot match these keyword tokens.
private def checkSource (env : Environment) (mod : Name) : IO Unit := do
  let path := mod.toString.replace "." "/" ++ ".lean"
  let text ← IO.FS.readFile path
  let tree ← Parser.testParseModule env path text
  if let some bad := tree.raw.find? (fun s =>
      s.isAtom && ["axiom", "sorry", "admit"].contains s.getAtomVal) then
    let pos := (FileMap.ofString text).toPosition (bad.getPos?.getD 0)
    throw <| IO.userError s!"{path}:{pos.line}: forbidden token '{bad.getAtomVal}'"

-- Follow proof terms, including private declarations. The old proof
-- shares interfaces with the new one and is imported by the library.
private partial def closure (env : Environment) (n : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains n then return seen
  let mut visited := seen.insert n
  let some decl := env.find? n | return visited
  for dep in decl.getUsedConstantsAsSet do
    visited := closure env dep visited
  return visited

private def checkDependencies (env : Environment) : IO Unit := do
  let original := [`HarnessLisp.DataIso.direct, `HarnessLisp.DataIso.unique,
    `HarnessLisp.Conjugacy, `HarnessLisp.DataModel.categorical,
    `HarnessLisp.DataMain.necessity, `HarnessLisp.UniversalIso.necessity,
    `HarnessLisp.UniversalIso.categorical, `HarnessLisp.UniversalIso.characterization]
  let machinery := [`HarnessLisp.DataRoute, `HarnessLisp.Unary.twisted,
    `HarnessLisp.Unary.simultaneous, `HarnessLisp.Unary.theorem30]
  let check (root : Name) (blocked : List Name) : IO Unit := do
    unless env.contains root do throw <| IO.userError s!"Missing {root}"
    for dep in closure env root {} do
      if blocked.any (·.isPrefixOf dep) then
        throw <| IO.userError s!"{root} depends on forbidden declaration {dep}"
  for target in [`HarnessLisp.Unary.Protocol.present_system,
      `HarnessLisp.Unary.Protocol.reduction, `HarnessLisp.Unary.Stream.reduction,
      `HarnessLisp.Unary.Reduction.from_naturals] do
    check target (original ++ machinery)
  -- The separate unary proof may use alternating paths.
  check `HarnessLisp.Unary.theorem30 original
  -- Attainment, the lower bound and the separating examples are
  -- independent of categoricity and of the alternative unary proof.
  for target in [`HarnessLisp.Width.generator, `HarnessLisp.Width.least, `HarnessLisp.Width.relaxed,
      `HarnessLisp.Width.tie, `HarnessLisp.Width.Infinite.counterexample] do
    check target (original ++ [`HarnessLisp.Unary])
  -- Cost and feasibility quantify over unmarked systems. In particular,
  -- the old completeness test and its stronger code supply formulation
  -- must not occur in the objective or in the comparison class.
  for target in [`HarnessLisp.Relay.Optimal, `HarnessLisp.Relay.JointMinimum] do
    check target [`HarnessLisp.RichTree.T, `HarnessLisp.RichTree.Use,
      `HarnessLisp.Recovery.Iso, `HarnessLisp.UniversalHarness,
      `HarnessLisp.DataFlow.Complete, `HarnessLisp.DataCriterion,
      `HarnessLisp.DataInternal.Full, `HarnessLisp.DataInternal.Binds,
      `HarnessLisp.Unmarked.System.Strong, `HarnessLisp.Width.Candidate]
  -- The equivalence to the old completeness test is proved before
  -- invoking either classification theorem to conclude isomorphism.
  for target in [`HarnessLisp.Relay.complete_iff, `HarnessLisp.Relay.separate,
      `HarnessLisp.Relay.intermediate, `HarnessLisp.Relay.no_product] do
    check target (original ++ [`HarnessLisp.Unary, `HarnessLisp.Recovery.Iso])

-- Use Lean's elaborated names and direct imports. Inspect every declaration
-- before narrowing the public theorem list to source declarations.
run_cmd do
  let env ← getEnv
  checkDependencies env
  let mut modules := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`HarnessLisp).isPrefixOf mod do continue
    checkSource env mod
    let mut names := #[]
    for c in data.constants do
      if let some .axiom := getOriginalConstKind? env c.name then
        throwError "{mod}: forbidden axiom {c.name}"
      if c.type.hasSorry || (c.value? true).any Expr.hasSorry then
        throwError "{mod}: sorry in {c.name}"
      if wasOriginallyTheorem env c.name && !isPrivateName c.name &&
          !env.isProjectionFn c.name && (← findDeclarationRangesCore? c.name).isSome then
        names := names.push c.name.toString
    let imports := data.imports.map (·.module.toString)
    let info := Json.mkObj [("imports", toJson imports), ("theorems", toJson names)]
    modules := modules.push (mod.toString, info)
  IO.println (Json.mkObj modules.toList).compress
