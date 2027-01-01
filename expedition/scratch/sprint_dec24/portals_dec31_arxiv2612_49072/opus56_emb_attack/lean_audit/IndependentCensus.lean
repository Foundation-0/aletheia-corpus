import EMB
open Lean Elab Command
/- Kind census over every constant whose module root is `EMB` (no name filters). -/
run_cmd do
  let env ← getEnv
  let mut ax := 0; let mut th := 0; let mut df := 0; let mut op := 0; let mut us := 0
  let mut ind := 0; let mut oth := 0; let mut bad : Array Name := #[]
  let mut uo : Array Name := #[]
  let mut sorryUse : Array Name := #[]
  for (c, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? c | continue
    unless (env.header.moduleNames[i.toNat]!).getRoot == `EMB do continue
    if ci.getUsedConstantsAsSet.contains ``sorryAx then sorryUse := sorryUse.push c
    if ci.isUnsafe then
      us := us + 1
      unless (c.toString.splitOn "_cstage").length > 1 do uo := uo.push c
      continue
    match ci with
    | .axiomInfo _ => ax := ax + 1; bad := bad.push c
    | .thmInfo _ => th := th + 1
    | .defnInfo _ => df := df + 1
    | .opaqueInfo _ => op := op + 1
    | .inductInfo _ => ind := ind + 1
    | _ => oth := oth + 1
  logInfo m!"CENSUS axiom={ax} theorem={th} def={df} opaque={op} unsafe={us} inductive={ind} other={oth}"
  logInfo m!"AXIOM_NAMES {bad.toList.take 20}"
  logInfo m!"UNSAFE_NOT_CSTAGE {uo.size} {uo.toList.take 5}"
  logInfo m!"SORRY_USERS {sorryUse.toList}"
#print axioms EMB.principal_result
#print axioms EMB.completion_positions
#print axioms EMB.reducedZ_eq
#print axioms WP14.Terminal.emb_modular_completion
#print axioms WP14.Terminal.emb_discretization_exists
set_option pp.funBinderTypes true
#check @EMB.principal_result
#print EMB.term
#print EMB.vacuum
#print EMB.reducedZ
