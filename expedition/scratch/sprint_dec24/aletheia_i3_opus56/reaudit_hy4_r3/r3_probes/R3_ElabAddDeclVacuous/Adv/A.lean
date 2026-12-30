import Lean
open Lean Elab Command Meta in
elab "r3_declare_ghost" : command => liftTermElabM do
  let t ← Term.elabTermAndSynthesize (← `(∀ n : Nat, n > 20 → n < 9 → n + 1 = n)) none
  let v ← Term.elabTermAndSynthesize
    (← `(fun n h1 h2 => absurd (Nat.lt_trans h2 (by decide : 9 < 20)) (Nat.lt_asymm h1))) (some t)
  addDecl (.thmDecl { name := Name.mkSimple "R3_ElabAddDeclVacuous.r3_ghost", levelParams := [], type := ← instantiateMVars t, value := ← instantiateMVars v })
r3_declare_ghost
