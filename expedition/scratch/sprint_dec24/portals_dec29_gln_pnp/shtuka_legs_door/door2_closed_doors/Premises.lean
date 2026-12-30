import Challenge
open Lean Meta
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.proofs false
set_option pp.deepTerms true
set_option pp.maxSteps 200000
set_option maxRecDepth 8192

def doorHead (e : Expr) : String :=
  match e.getAppFn with
  | .const n _ => n.toString
  | .fvar _ => "(variable)"
  | .sort _ => "(sort)"
  | .forallE .. => "(forall)"
  | _ => "(other)"

def doorPremises (ty : Expr) : MetaM Json :=
  forallTelescope ty fun xs b => do
    let mut vars : Array Json := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let domain := d.type
      let prop ← isProp domain
      vars := vars.push <| Json.mkObj [
        ("name",toJson d.userName.toString), ("type",toJson (← ppExpr domain).pretty),
        ("isProp",toJson prop), ("instance",toJson d.binderInfo.isInstImplicit),
        ("sameAsConclusion", toJson (domain == b)), ("head",toJson (doorHead domain)),
        ("usedInConclusion",toJson (b.containsFVar x.fvarId!))]
    return Json.mkObj [("binders",toJson vars),("conclusion",toJson (← ppExpr b).pretty),("head",toJson (doorHead b))]

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? `Results.words | throwError "no Results"
  let h ← IO.FS.Handle.mk "evidence/premises.ndjson" .write
  for c in env.header.moduleData[idx.toNat]!.constants do
    if c.getUsedConstantsAsSet.contains `sorryAx then
      let obs ← Elab.Command.liftTermElabM do doorPremises c.type
      h.putStrLn <| Json.compress <| Json.mkObj [("name", toJson c.name.toString), ("outer",obs)]
  h.flush
