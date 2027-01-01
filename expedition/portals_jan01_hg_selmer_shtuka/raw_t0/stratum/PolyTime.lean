import Mathlib.Computability.TuringMachine.Computable

namespace PostMillenniumProblems.Complexity

/-- A language `L : List Bool → Bool` is in `P` if its decision function is computable
in polynomial time by a `FinTM2` machine (`Turing.TM2ComputableInPolyTime`). -/
def InP (L : List Bool → Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime (α := List Bool) (β := Bool)
    (αΓ := Bool) (βΓ := Bool) id (fun b => [b]) L)

/-- A language `L : List Bool → Bool` is in `NP` if there exist a polynomial `p : Polynomial ℕ`
and a polynomial-time verifier `V : List Bool × List Bool → Bool` (with input `(x, w)` encoded
over `Option Bool` using `none` as a separator) such that `L x = true` iff there exists a
witness `w` of length at most `p.eval x.length` with `V (x, w) = true`. -/
def InNP (L : List Bool → Bool) : Prop :=
  ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime (α := List Bool × List Bool) (β := Bool)
      (αΓ := Option Bool) (βΓ := Bool)
      (fun xw => xw.1.map some ++ [none] ++ xw.2.map some) (fun b => [b]) V) ∧
    ∀ x : List Bool, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true

end PostMillenniumProblems.Complexity
