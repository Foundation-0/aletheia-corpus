import GoldIntegration.Paper
import Lean.Elab.Command

/-! Extra checks of the proof-only starting points. Every reference reached
from a proof contributes both its type and its value. This is independent of
the all-root walks, which include the initial type as well. -/
open Lean Elab Command UniversalDet Boundary VerificationMaster

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let fetch (n : Name) : CommandElabM TheoremVal := do
    let some (.thmInfo th) := env.checked.get.find? n | throwError "expected theorem {n}"
    return th
  let core ← fetch ``VerificationMaster.result
  let joint ← fetch ``GoldIntegration.paper
  let cor ← fetch ``GoldIntegration.corollary
  let some (.defnInfo _) := env.checked.get.find? ``Boundary.Goldberg420 |
    throwError "the former input must be a defined proposition"
  let .forallE _ a (.forallE _ b q _) _ := joint.type | throwError "expected Ω and one premise"
  let .forallE _ r (.forallE _ s t _) _ := core.type | throwError "changed joint arity"
  unless a == r && b == s && b.isAppOf ``Standard.StructureVopenka &&
      q.isAppOfArity ``And 2 && q.getAppArgs[0]! == t && q.getAppArgs[1]! == cor.type do
    throwError "changed joint statement or model quantifiers"
  let .lam _ _ (.lam _ _ pr _) _ := joint.value | throwError "expected two lambdas"
  let p := pr.consumeMData
  unless p.isAppOfArity ``And.intro 4 do throwError "expected direct conjunction"
  let x := p.getAppArgs[2]!.consumeMData
  let y := p.getAppArgs[3]!.consumeMData
  unless x.isAppOfArity ``VerificationMaster.result 2 &&
      x.getAppArgs[0]!.consumeMData == mkBVar 1 && x.getAppArgs[1]!.consumeMData == mkBVar 0 &&
      y.isConstOf ``GoldIntegration.corollary do
    throwError "joint tuple was not supplied unchanged"
  logInfo "JOINT exact original type and direct proof application (two binders)"
  let pos := #[``Goldberg.first_fits, ``Goldberg.first_lists, ``Goldberg.names_in_level,
    ``Goldberg.copy_early, ``Goldberg.Window.five_iff, ``Goldberg.Grid.listing,
    ``Goldberg.dense_fits, ``Goldberg.first_presentation, ``Goldberg.first_initial,
    ``Goldberg.first_total, ``Goldberg.first_small, ``Goldberg.success_tree_relative,
    ``Goldberg.early_reflection, ``Goldberg.from_first_fits, ``Sample.from_base,
    ``Sample.realize, ``Sample.dependent, ``Boundary.theta_exists, ``Descent.heights,
    ``Exclusion.exact_rank, ``Descent.from_rank]
  let neg := #[``Goldberg.single_image, ``Literature.joined_club, ``Literature.clubexample]
  let via := #[``VerificationMaster.paper, ``Revised.paper, ``Expanded.paper,
    ``Unified.jointWithBasis, ``Stronger.on_pair, ``Expanded.on_pair]
  let goals := #[
    (``Goldberg.goldberg420, pos), (``Goldberg.ordinal_ua, pos), (``Goldberg.relative, pos),
    (``Goldberg.ordinal_pair, pos.push ``Goldberg.goldberg420),
    (``Goldberg.commonreal, (pos ++ neg).push ``Goldberg.ordinal_pair),
    (``GoldIntegration.negative, neg), (``GoldIntegration.mixed, pos.push ``Goldberg.ordinal_pair),
    (``GoldIntegration.intervals, pos ++ #[``Goldberg.ordinal_ua, ``Goldberg.residual, ``CommonBase.remaining]),
    (``GoldIntegration.base, #[``Goldberg.first_base, ``Goldberg.first_fits, ``Sample.from_base]),
    (``GoldIntegration.corollary, pos ++ neg ++ #[``Goldberg.commonreal, ``GoldIntegration.negative]),
    (``VerificationMaster.result, via),
    (``GoldIntegration.paper, pos ++ neg ++ via ++ #[``VerificationMaster.result, ``GoldIntegration.corollary])]
  for (n,expected) in goals do
    let th ← fetch n
    let mut todo := th.value.getUsedConstants
    let mut seen : NameSet := {}
    let mut axs : NameSet := {}
    while let some k := todo.back? do
      todo := todo.pop
      if seen.contains k then continue
      seen := seen.insert k
      let some i := env.checked.get.find? k | throwError "missing {k}"
      todo := todo ++ i.type.getUsedConstants
      match i with
      | .defnInfo d => todo := todo ++ d.value.getUsedConstants
      | .thmInfo d => todo := todo ++ d.value.getUsedConstants
      | .opaqueInfo d => todo := todo ++ d.value.getUsedConstants
      | .inductInfo d => todo := todo ++ d.ctors.toArray
      | .axiomInfo _ =>
        axs := axs.insert k
        unless #[``propext,``Classical.choice,``Quot.sound].contains k do
          throwError "unapproved axiom {k}"
      | _ => pure ()
    for k in expected do
      unless seen.contains k do throwError "missing proof dependency {n} → {k}"
    if seen.contains n then throwError "cycle at {n}"
    if #[``Goldberg.goldberg420, ``Goldberg.ordinal_ua, ``Goldberg.relative,
        ``VerificationMaster.result, ``GoldIntegration.negative].contains n &&
        seen.contains ``Boundary.Goldberg420 then
      throwError "unexpected conditional dependency {n}"
    if n == ``VerificationMaster.result && seen.toArray.any (fun k =>
        (`VerificationMaster.Goldberg).isPrefixOf k || (`GoldIntegration).isPrefixOf k) then
      throwError "extension dependency on original joint route"
    if n == ``GoldIntegration.negative && (seen.contains ``Sample.dependent ||
        seen.contains ``Goldberg.all_ordinals) then
      throwError "ambient positive argument used in the obstruction"
    logInfo m!"ROUTE {n} {seen.size} required {expected.size} axioms {axs.toArray} predicate {seen.contains ``Boundary.Goldberg420}"
