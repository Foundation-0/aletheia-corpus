import Lean
import CombinatorialGames
open Lean

/-- Compiler generated companions, which are not statements of the project. -/
def isGenerated (env : Environment) : Name → Bool
  | .str p s =>
    (["injEq", "inj", "sizeOf_spec", "noConfusion", "congr_simp", "hcongr_1"].contains s
      || s.startsWith "match_" || s.startsWith "congr_simp" || s.startsWith "hcongr"
      || s.startsWith "eq_" && (s.drop 3).all Char.isDigit || s == "eq_def" || s == "eq_unfold"
      || s.startsWith "induct" || s.startsWith "fun_cases" || s.startsWith "below" || s.startsWith "brecOn"
      || s == "ctorIdx_eq" ) && env.contains p
  | _ => true

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let mut thms : Array Name := #[]
  let mut skipped : Array Name := #[]
  let mut total := 0
  let mut bad : Array (Name × Name) := #[]
  let mut uns : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`CombinatorialGames).isPrefixOf m then
      for n in d.constNames do
        let some ci := env.find? n | continue
        total := total + 1
        if ci.isUnsafe || ci.isPartial then uns := uns.push n
        for a in ← collectAxioms n do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains a do bad := bad.push (n, a)
        if ci matches .thmInfo _ then
          if !n.isInternalDetail && !isPrivateName n then
            if isGenerated env n || n.components.any (fun c => c.toString.startsWith "match_" || c.toString.startsWith "congr_eq") then skipped := skipped.push n else thms := thms.push n
  let sorted := thms.qsort (fun a b => a.toString < b.toString)
  let body := "\n".intercalate (sorted.toList.map fun n => s!"#print axioms {n}")
  IO.FS.writeFile "AxiomAudit.lean" ("import CombinatorialGames\n\n" ++ body ++ "\n")
  IO.println s!"constants {total}, public theorems {sorted.size}, forbidden {bad.size} {bad.toList.take 5}, unsafe/partial {uns.toList.take 8}"
  IO.println s!"skipped {skipped.size}: {(skipped.toList.map (·.getString!)).eraseDups.take 30}"
