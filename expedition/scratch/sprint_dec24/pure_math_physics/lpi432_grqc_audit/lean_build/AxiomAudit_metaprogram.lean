import OctonionicReality
open Lean Elab Command

/-- Clean-room auditor: for every theorem defined in the audited modules, list the axioms
its proof term depends on (transitively), as computed by `Lean.collectAxioms`. -/
elab "#audit_axioms " pfx:str* : command => do
  let env ← getEnv
  let pfxs := pfx.map (·.getString)
  let mut lines : Array String := #[]
  for (n, ci) in env.constants.toList do
    if n.isInternal then continue
    let some idx := env.getModuleIdxFor? n | continue
    let mod := (env.header.moduleNames[idx.toNat]!).toString
    unless pfxs.any (fun p => mod.startsWith p) do continue
    let kind := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "AXIOM"
      | .opaqueInfo _ => "opaque" | _ => "other"
    if kind == "theorem" || kind == "AXIOM" || kind == "opaque" then
      let axs ← Lean.collectAxioms n
      let s := ",".intercalate ((axs.map toString).qsort (· < ·)).toList
      lines := lines.push s!"{mod}|{kind}|{n}|{s}"
  for l in lines.qsort (· < ·) do
    logInfo l

#audit_axioms "OctonionicReality" "ParticleTheory" "DynamicalFields" "Common" "PhysicsCommon"
