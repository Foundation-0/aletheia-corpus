import Lean.Elab.Command

/-!
Traverse actual kernel declarations, independently of stored axiom summaries.
Audit each endpoint, every local declaration and every declaration of the
loaded project proof modules. Test commands and signature witnesses are
outside these proof roots. Adapted from the earlier joint audit.
-/
open Lean Elab Command in
def verifyStrengthening (targets : Array Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let mut roots : Array Name := #[]
  let mut fresh : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if #[`Tests, `tests].any (·.isPrefixOf mod) then throwError "imported prior test module {mod}"
    if #[`Comparison, `Boundary, `Integration, `Foundations, `UniversalDet, `Unified, `Category, `Cone, `Cover, `Transfer, `Strengthening].any (·.isPrefixOf mod) then
      logInfo m!"SOURCE {mod}"
      roots := roots ++ data.constNames
      if #[`Category, `Cone, `Cover, `Transfer, `Strengthening].any (·.isPrefixOf mod) then fresh := fresh ++ data.constNames
  if roots.isEmpty || fresh.isEmpty || targets.isEmpty then throwError "empty declaration scope"
  for n in targets do
    unless roots.contains n do throwError "target outside new proof scope {n}"
    let some (.thmInfo th) := env.checked.get.find? n | throwError "expected theorem {n}"
    logInfo m!"TARGET {n} : {th.type}"
  for n in fresh do
    if let some (.thmInfo _) := env.checked.get.find? n then
      logInfo m!"LOCAL-THEOREM {n}"
  for (label, group) in ((targets.map fun n => (n, #[n])).push (`Strengthening, fresh)).push (`Combined, roots) do
    let mut todo := group
    let mut seen : NameSet := {}
    let mut axioms : NameSet := {}
    while let some n := todo.back? do
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some i := env.checked.get.find? n | throwError "missing {n}"
      todo := todo ++ i.type.getUsedConstants
      match i with
      | .defnInfo d => todo := todo ++ d.value.getUsedConstants
      | .thmInfo d => todo := todo ++ d.value.getUsedConstants
      | .opaqueInfo d => todo := todo ++ d.value.getUsedConstants
      | .inductInfo d => todo := todo ++ d.ctors.toArray
      | .axiomInfo _ =>
        axioms := axioms.insert n
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains n do
          throwError "unapproved axiom {n}"
      | _ => pure ()
    logInfo m!"CLOSURE {label} roots {group.size} visited {seen.size} axioms {axioms.toArray}"
    if label == `Combined then continue
    let watch := #[`UniversalDet.Unified.paper, `UniversalDet.Foundations.Closed.simultaneous,
      `UniversalDet.Foundations.Concrete.tower_theorem, `UniversalDet.Foundations.solovay,
      `UniversalDet.Integration.core, `UniversalDet.Integration.Joint.approx,
      `UniversalDet.Boundary.Sacks, `UniversalDet.Boundary.Solovay, `UniversalDet.Boundary.Goldberg420,
      `UniversalDet.Boundary.ad_real_choice, `UniversalDet.Boundary.oracle_coding,
      `UniversalDet.Forcing.DC, `UniversalDet.Weak.Universal,
      `UniversalDet.Stronger.Cone.proved, `UniversalDet.Stronger.Category.union,
      `UniversalDet.Stronger.Category.difference, `UniversalDet.Stronger.Category.decision,
      `UniversalDet.Stronger.Cover.proved, `UniversalDet.Stronger.Transfer.proved,
      `UniversalDet.Stronger.martin_part, `UniversalDet.Stronger.fine_failure,
      `UniversalDet.Stronger.example_on_reals, `UniversalDet.Stronger.transfer]
    logInfo m!"WATCH {label} {watch.filter (seen.contains ·)}"
    for n in #[`UniversalDet.Integration.joint, `UniversalDet.Integration.canonical,
        `UniversalDet.Foundations.NeemanAtExtendibles, `UniversalDet.Foundations.Berkeley.Two.simultaneous,
        `UniversalDet.Integration.Cover37, `UniversalDet.TA.Application.Hamkins39,
        `UniversalDet.TA.Application.Berkeley37, `UniversalDet.TA.Square.Goldberg38] do
      if seen.contains n then throwError "{label} reaches excluded input {n}"
