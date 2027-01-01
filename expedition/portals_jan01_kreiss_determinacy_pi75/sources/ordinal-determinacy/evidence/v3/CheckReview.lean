import V3Becker.Review
import Lean.Elab.Command

open Lean Elab Command UniversalDet

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let fetch (n : Name) : CommandElabM TheoremVal := do
    let some (.thmInfo th) := env.checked.get.find? n | throwError "missing theorem {n}"
    return th
  let old ← fetch ``V3Main.combined
  let fresh ← fetch ``V3Becker.with_opening
  let .forallE _ a (.forallE _ b q _) _ := fresh.type | throwError "expected Ω and one premise"
  let .forallE _ r (.forallE _ s t _) _ := old.type | throwError "predecessor arity"
  unless a == r && b == s && b.isAppOf ``Standard.StructureVopenka && q.isAppOfArity ``And 2 &&
      t.isAppOfArity ``And 2 && q.getAppArgs[1]! == t.getAppArgs[1]! do
    throwError "changed premise or freestanding corollaries"
  let mut x := q.getAppArgs[0]!
  let mut y := t.getAppArgs[0]!
  let mut conjuncts : Nat := 0
  let mut binders : Nat := 0
  for _ in [:55] do
    if y.isAppOfArity ``Exists 2 then
      unless x.isAppOfArity ``Exists 2 && x.getAppArgs[0]! == y.getAppArgs[0]! do
        throwError "changed existential type after {binders} binders"
      let .lam nx dx ux bx := x.getAppArgs[1]! | throwError "missing new predicate"
      let .lam ny dy uy by' := y.getAppArgs[1]! | throwError "missing old predicate"
      unless nx == ny && dx == dy && bx == by' do throwError "changed binder {nx}"
      x := ux
      y := uy
      binders := binders + 1
    else if y.isAppOfArity ``And 2 then
      unless x.isAppOfArity ``And 2 && x.getAppArgs[0]! == y.getAppArgs[0]! do
        throwError "changed original conjunct {conjuncts}"
      x := x.getAppArgs[1]!
      y := y.getAppArgs[1]!
      conjuncts := conjuncts + 1
    else break
  unless binders == 5 && conjuncts == 40 && x.isAppOfArity ``And 2 && x.getAppArgs[0]! == y &&
      y == mkApp2 (mkConst ``V3Main.Further) (mkBVar 4) (mkBVar 2) &&
      x.getAppArgs[1]! == mkApp2 (mkConst ``V3Becker.NewOpening) (mkBVar 4) (mkBVar 2) do
    throwError "changed last clause or moved parameters at {conjuncts}, {binders}"
  logInfo m!"JOINT same premise, {binders} binders, {conjuncts} left conjuncts, final Further and same D W"
  let mut todo := fresh.value.getUsedConstants
  let mut seen : NameSet := {}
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
      unless #[``propext,``Classical.choice,``Quot.sound].contains n do throwError "unapproved {n}"
    | _ => pure ()
  for k in #[``V3Main.combined,``V3Becker.verdicts,``V3Becker.start,
      ``V3Becker.illustration,``V3Becker.Blocks.abstract_positive,``GoldIntegration.paper,``VerificationMaster.result,``V3Main.applications,
      ``V3Main.paper,``V3Main.binary_contrast,``V3Main.exact_remainder,
      ``V3Main.Exchange.isomorphism,``V3Main.poset_size,``V3Main.cohen_hereditary,``V3Main.actual_ch,``V3Transfer.hod_failure,``V3Main.Trace.simultaneous,
      ``V3Reflection.letters,``V3Main.ideal_theorem,``V3Main.strict_on_pair,
      ``V3Invariant.on_pair,``V3Invariant.escape,``V3Main.distinct,
      ``V3Transfer.invariant_least,``V3Main.no_real_order,
      ``VerificationMaster.Goldberg.goldberg420,``VerificationMaster.Goldberg.all_ordinals] do
    unless seen.contains k do throwError "absent proof path to {k}"
  for k in #[``V3Transfer.BeckerLowerBound,``V3Transfer.invariant_from_becker] do
    if seen.contains k then throwError "unexpected proof path to {k}"
  logInfo m!"ROUTE proof-only closure {seen.size}"
