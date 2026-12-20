import HasseWeilGlobalParityDraft

open Lean in
run_cmd do
  let env ← getEnv
  let root := `HasseWeilGlobalParityDraft
  let names := env.header.moduleNames.filter (fun m => (`OAI).isPrefixOf m)
  IO.FS.writeFile "HasseWeilGlobalParityDraft.oai"
    (String.intercalate "\n" (names.toList.map toString) ++ "\n")
  IO.println s!"{root} has {names.size} OAI dependencies"
  let mut graph := ""
  for m in env.header.moduleNames do
    if (`OAI).isPrefixOf m || m.toString.startsWith "HasseWeil" then
      let some i := env.getModuleIdx? m | throwError "Missing module {m}"
      let deps := env.header.moduleData[i]!.imports.map (fun d => d.module.toString)
      graph := graph ++ String.intercalate "\t" (m.toString :: deps.toList) ++ "\n"
  IO.FS.writeFile "imports.tsv" graph
  let some i := env.getModuleIdx? root | throwError "Missing module {root}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for c in env.header.moduleData[i]!.constants do
    if c.isAxiom then throwError "Axiom in {root} named {c.name}"
    let axs ← collectAxioms c.name
    unless axs.all (fun a => allowed.contains a) do
      throwError "Unexpected dependencies for {c.name} {axs}"
  IO.println "All compiled declarations checked for extra axioms."
