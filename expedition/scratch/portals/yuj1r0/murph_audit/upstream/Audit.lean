import Lean
import Formality

/- Inspect declarations by namespace in the compiled environment. Built-in
   logical axioms are allowed and their actual occurrences are reported.
   A conditional theorem may have explicit hypotheses even with no axioms. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut total := 0
  let mut uses := 0
  for (name, ci) in env.constants.toList do
    unless (`Formality).isPrefixOf name do continue
    match ci with
    | .thmInfo _ =>
      let deps ← collectAxioms name
      for dep in deps do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
          throwError "{name} depends on {dep}"
      if ci.isTheorem && !name.isInternal then
        total := total + 1
        if !deps.isEmpty then
          uses := uses + 1
    | _ => pure ()
  if total == 0 then throwError "No project theorems found"
  logInfo m!"Checked theorem declarations in the Formality namespace. No unexpected axiom dependencies.\n{total} non-internal theorem declarations including Lean-generated lemmas, {uses} using standard axioms."

#print axioms Formality.Extensions.not_expressible_in
#print axioms Formality.Extensions.factors_of_expressible
#print axioms Formality.Witness.conclusion_without_replay
#print axioms Formality.Protocol.target_by_split
#print axioms Formality.Lamps.Example.separation
#print axioms Formality.Length.gap_exact
#print axioms Formality.Length.soloGap_iff_shortest
#print axioms Formality.Length.soloGap_iff_not_polyEquivalent
#print axioms Formality.Length.MurphConjecture.soloGap
#print axioms Formality.Length.fitsBudget_iff_shortest
#print axioms Formality.Length.soloGap_iff_deadlines
#print axioms Formality.Length.soloGap_iff_no_bigO
#print axioms Formality.Length.no_optimal_of_gaps
#print axioms Formality.Strength.strictComparison
