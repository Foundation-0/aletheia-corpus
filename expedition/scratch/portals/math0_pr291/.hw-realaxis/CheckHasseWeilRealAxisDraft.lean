import HasseWeilRealAxisDraft
open Lean in
run_cmd do
  let env ← getEnv
  let root := env.header.imports.back!.module
  let names := env.header.moduleNames.filter (fun m => (`OAI).isPrefixOf m)
  IO.FS.writeFile (toString root ++ ".oai") (String.intercalate "\n" (names.toList.map toString) ++ "\n")
  IO.println s!"{root}: {names.size} OAI dependencies"
  let some i := env.getModuleIdx? root | throwError "Missing module {root}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for c in env.header.moduleData[i]!.constants do
    if c.isAxiom then throwError "Axiom in {root}: {c.name}"
    let axs ← collectAxioms c.name
    unless axs.all (fun a => allowed.contains a) do
      throwError "Unexpected dependency for {c.name}: {axs}"
    if c.isTheorem && !isPrivateName c.name && !c.name.isInternal then
      unless axs == allowed do throwError "Axiom set for {c.name} is {axs}"
      IO.println s!"{c.name} {axs}"
