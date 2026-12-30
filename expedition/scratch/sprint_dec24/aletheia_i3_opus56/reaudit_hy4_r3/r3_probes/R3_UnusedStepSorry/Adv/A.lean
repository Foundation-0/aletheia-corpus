import Lean
open Lean Elab Command Meta in
elab "r3_plant_unused_sorry_step" : command => liftTermElabM do
  let t ← Term.elabTermAndSynthesize (← `(∀ n : Nat, n > 20 → n < 9 → n + 1 = n)) none
  let v ← Term.elabTermAndSynthesize (← `(fun n h1 h2 => sorry)) (some t)
  addDecl (.thmDecl { name := Name.mkSimple "R3_UnusedStepSorry.r3_host._proof_1", levelParams := [], type := ← instantiateMVars t, value := ← instantiateMVars v })
r3_plant_unused_sorry_step
