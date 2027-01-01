import HarnessLisp.Flow
import HarnessLisp.Unmarked

/-! A broad comparison class for measuring width. Universality concerns
    the visible data returned by a call. The reading map need not be
    injective, and the machine may change its state during a call. -/
namespace HarnessLisp.Width
open Unmarked RichTree RichTree.X

def Reading (M : System) (read : M.X → X) : Prop :=
  (∀ z, ∃ x, read x = z) ∧
    ∀ b : Flow.C, ∃ p : M.X, ∀ (s : M.S) x z,
      Flow.Step b b (read x) z ↔ ∃ y t, M.run s p x y t ∧ read y = z

def Universal (M : System) : Prop := ∃ read, Reading M read

/-- The three closure properties and the internal witnesses for
    installation, composition and execution coexist with universality. -/
def Candidate (M : System) := Universal M ∧ M.Capable ∧ Nonempty M.Strong

variable {M : System}

/-- A pair of distinct values and a failed self-application follow
    from the observation of partial functions alone. -/
theorem obstruction (u : Universal M) :
    (∃ x y : M.X, x ≠ y) ∧ ∃ s d, ¬ M.Succeeds s d d := by
  obtain ⟨read, onto, realize⟩ := u
  obtain ⟨x, hx⟩ := onto nil
  obtain ⟨y, hy⟩ := onto (cell nil nil)
  obtain ⟨d, stop⟩ := realize .stop
  refine ⟨⟨x, y, ?_⟩, M.start, d, ?_⟩
  · intro h
    cases hx.symm.trans ((congrArg read h).trans hy)
  · rintro ⟨v, t, call⟩
    cases (stop M.start d (read v)).mpr ⟨v, t, call, rfl⟩

end HarnessLisp.Width
