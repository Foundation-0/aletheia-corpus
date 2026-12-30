import Challenge
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.fullNames true
set_option pp.proofs false
set_option pp.maxSteps 200000
set_option pp.deepTerms true
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? `Results.words | throwError "no Results"
  let h ← IO.FS.Handle.mk "evidence/definitions.ndjson" .write
  for c in env.header.moduleData[idx.toNat]!.constants do
    if let .defnInfo d := c then
      let (t,v) ← Elab.Command.liftTermElabM do
        return ((← Meta.ppExpr d.type).pretty 150, (← Meta.ppExpr d.value).pretty 150)
      h.putStrLn <| Json.compress <| Json.mkObj [("name",toJson c.name.toString), ("signature",toJson t), ("body",toJson v)]
  h.flush
