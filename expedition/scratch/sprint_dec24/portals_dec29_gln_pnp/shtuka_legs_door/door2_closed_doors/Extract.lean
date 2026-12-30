import Challenge
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.fullNames true
set_option pp.proofs false
set_option pp.maxSteps 200000
set_option pp.deepTerms true

def catKind : ConstantInfo → String
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .inductInfo _ => "inductive"
  | .recInfo _ => "recursor"
  | .ctorInfo _ => "constructor"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quot"

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? `Results.words | throwError "no Results"
  let cs := env.header.moduleData[idx.toNat]!.constants
  let out ← IO.FS.Handle.mk "evidence/lean_graph.ndjson" .write
  for c in cs do
    let r ← findDeclarationRanges? c.name
    let lines := r.map fun x => #[x.range.pos.line, x.range.endPos.line, x.range.pos.column, x.range.endPos.column]
    let t := c.type.getUsedConstants.map (·.toString)
    let all := c.getUsedConstantsAsSet.toList.map (·.toString)
    out.putStrLn <| Json.compress <| Json.mkObj [("name",toJson c.name.toString), ("kind",toJson (catKind c)), ("range",toJson lines), ("type",toJson t), ("all", toJson all)]
  out.flush
  let targets := (← IO.FS.lines "evidence/all_names.txt").foldl (fun (s : Std.HashSet String) x => s.insert x) {}
  let h ← IO.FS.Handle.mk "evidence/types.ndjson" .write
  for c in cs do
    if targets.contains c.name.toString then
      let ty ← Elab.Command.liftTermElabM do
        return (← Meta.ppExpr c.type).pretty 150
      h.putStrLn <| Json.compress <| Json.mkObj [("name",toJson c.name.toString), ("signature",toJson ty)]
  h.flush
