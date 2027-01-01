import Goldberg.CommonReal
import Lean.Elab.Command

open Lean Elab Command
open UniversalDet Measure TA Boundary Integration
open VerificationMaster VerificationMaster.Goldberg

/- These are the actual imported declarations at the handoff. -/
#print Separates
#print Replaces
#print ModelsZF
#print ModelsZFC
#print ChoiceIn
#print RealInner
#print IsLR
#print Forcing.DC
#print worldGames
#print Scope.Can
#print Scope.Determined
#print AD
#print IsPayoff
#print WinnerIn
#print Ultra
#print TA.powers
#print IsMeasure
#print Boundary.AE
#print Boundary.Family
#print Boundary.Law
#print Boundary.Coupling
#print ProductTest
#print Boundary.Step
#print Boundary.Pt
#print Boundary.Over
#print Boundary.Internal
#print Boundary.Raw
#print Boundary.Upper
#print Boundary.Square
#print OrdinalUA
#print TA.Square.Commute
#print TA.Square.UAAt
#print TA.UA
#print Boundary.enlargeTo
#print ImageOf
#print RealUA
#print ArbitraryUA
#print Boundary.Goldberg420
#print Sample.tuples
#print Sample.tests
#print Sample.check
#print Sample.Fits
#print RealTest.Approximates
#print Goldberg.from_first_fits
#print Goldberg.first_fits
#print Goldberg.all_ordinals
#print Goldberg.goldberg420
#print Goldberg.ordinal_ua
#print Goldberg.ordinal_pair
#print Goldberg.relative
#print Goldberg.single_image
#print Goldberg.commonreal

/- Spell out the former interval and the two families of the product test. -/
example {W D K T : Z} (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (k : OmegaOne D K) (t : Theta D T) :
    ∀ L ∈ T, K ∈ L → Literature.Propagation.Initial D L → TA.Square.UAAt D L :=
  (CommonBase.remaining w lr ad k t).mp (Goldberg.ordinal_ua w lr ad)

example {W D I J U V : Z} (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (a : I.IsOrdinal) (b : J.IsOrdinal) (u : IsMeasure D I U) (v : IsMeasure D J V) :
    ∃ Q ∈ D, ∃ P ∈ D, ZFSet.IsFunc I (measures D J) Q ∧ ZFSet.IsFunc J (measures D I) P ∧
      ∀ E ∈ powers D (ZFSet.prod I J),
        (AE U fun i => AE (ev Q i) fun j => ZFSet.pair i j ∈ E) ↔
        (AE V fun j => AE (ev P j) fun i => ZFSet.pair i j ∈ E) := by
  obtain ⟨_,_,h⟩ := (Goldberg.ordinal_pair w lr ad a b u v).1
  exact ⟨_,h.row.1,_,h.col.1,h.row.2,h.col.2,h.tests⟩

/- Compute the dependency closure of each proof term separately, starting from
its value only. The referenced declarations contribute both type and body.
The ordinary full audit also visits the root theorem's type. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let positive := #[
    ``Goldberg.early_reflection, ``Goldberg.success_tree_relative,
    ``Goldberg.first_presentation, ``Goldberg.first_initial, ``Goldberg.first_total,
    ``Goldberg.first_small, ``Goldberg.first_fits, ``Goldberg.first_lists,
    ``Goldberg.names_in_level, ``Goldberg.copy_early, ``Goldberg.Window.five_iff,
    ``Goldberg.Grid.listing, ``Goldberg.dense_fits, ``Goldberg.from_first_fits,
    ``Sample.from_base, ``Sample.dependent, ``Boundary.theta_exists,
    ``Sample.realize, ``Descent.heights, ``Exclusion.exact_rank, ``Descent.from_rank]
  let both := #[``Goldberg.ordinal_pair, ``Goldberg.single_image,
    ``Literature.clubexample, ``Literature.joined_club]
  for name in #[``Goldberg.goldberg420, ``Goldberg.ordinal_ua, ``Goldberg.ordinal_pair,
      ``Goldberg.relative, ``Goldberg.commonreal] do
    let some (.thmInfo th) := env.checked.get.find? name | throwError "missing theorem {name}"
    let mut todo := th.value.getUsedConstants
    let mut seen : NameSet := {}
    let mut axs : NameSet := {}
    while let some n := todo.back? do
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some info := env.checked.get.find? n | throwError "missing {n}"
      todo := todo ++ info.type.getUsedConstants
      match info with
      | .defnInfo d => todo := todo ++ d.value.getUsedConstants
      | .opaqueInfo d => todo := todo ++ d.value.getUsedConstants
      | .thmInfo d => todo := todo ++ d.value.getUsedConstants
      | .inductInfo d => todo := todo ++ d.ctors.toArray
      | .axiomInfo _ =>
        axs := axs.insert n
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains n do
          throwError "unapproved {n}"
      | _ => pure ()
    let names := if name == ``Goldberg.commonreal then positive ++ both else positive
    for required in names do
      unless seen.contains required do throwError "missing route {name} to {required}"
    if #[``Goldberg.goldberg420, ``Goldberg.ordinal_ua, ``Goldberg.relative].contains name then
      if seen.contains ``Boundary.Goldberg420 then throwError "unexpected reference from {name}"
    if seen.contains name then throwError "unexpected self reference {name}"
    logInfo m!"PROOF {name} reaches {seen.size} constants, {names.size} required. Axioms {axs.toArray}."
