import Lean
open Lean Elab Command Meta in
elab "add" : command => liftTermElabM do
  let t ← instantiateMVars (← Term.elabTermAndSynthesize (← `(∀ n : Nat, n > 10 → n < 5 → n = n + 1)) none)
  let v ← instantiateMVars (← Term.elabTermAndSynthesize (← `(fun n h1 h2 => absurd (Nat.lt_trans h2 (by decide : 5 < 10)) (Nat.lt_asymm h1))) (some t))
  addDecl (.thmDecl { name := `a._proof_1, levelParams := [], type := t, value := v })
add
theorem a : 1 = 1 := (fun _ => rfl) @a._proof_1
theorem b : 1 = 1 := by
  have h : ∀ n : Nat, n > 10 → n < 5 → n = n + 1 := by omega
  exact rfl
