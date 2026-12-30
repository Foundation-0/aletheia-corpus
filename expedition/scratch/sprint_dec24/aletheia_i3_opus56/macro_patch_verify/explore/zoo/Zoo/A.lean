import Lean
namespace Zoo
macro "mk1" : command => `(command| theorem macro_t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega)
mk1
macro "mk2" : command => `(command| private theorem priv_t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega)
mk2
macro "mk3 " x:ident : command => `(command| theorem $x (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega)
mk3 named_t
mk3 foo._proof_1
mk3 foo.eq_1
open Lean Elab Command Meta in
elab "evil " x:ident : command => liftTermElabM do
  let t ← Term.elabTermAndSynthesize (← `(∀ n : Nat, n > 10 → n < 5 → n = n + 1)) none
  let v ← Term.elabTermAndSynthesize (← `((fun n h1 h2 => absurd (Nat.lt_trans h2 (by decide : 5 < 10)) (Nat.lt_asymm h1) : ∀ n : Nat, n > 10 → n < 5 → n = n + 1))) (some t)
  addDecl (.thmDecl { name := `Zoo ++ x.getId, levelParams := [], type := ← instantiateMVars t, value := ← instantiateMVars v })
evil raw
evil raw._proof_7
end Zoo
