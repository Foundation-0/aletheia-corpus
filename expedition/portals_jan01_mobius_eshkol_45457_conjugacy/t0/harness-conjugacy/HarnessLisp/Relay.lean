import HarnessLisp.WidthClass

/-! Recovery through a channel that transmits only the observable datum.
    The channel may replace both the snapshot and the representative of
    that datum. A finite external tag chooses one of several routes. -/
namespace HarnessLisp.Relay
open Unmarked RichTree RichTree.X

/-- A reading witnessing the same data universality as Width.Universal. -/
def Reads (M : System) (d : M.X → X) := Width.Reading M d

/-- The tag may depend arbitrarily on the entire source configuration.
    Neither call has access to a saved snapshot or the original argument
    across the channel. At k = 1 there is no choice of route to transmit. -/
def Routes (M : System) (d : M.X → X) (k : Nat) :=
  ∃ send recv : Fin k → M.X, ∀ (s : M.S) (x : M.X),
    ∃ (i : Fin k) (y : M.X) (t : M.S), M.run s (send i) x y t ∧
      ∀ (u : M.S) z, d z = d y → M.run u (recv i) z x s

theorem positive {M : System} {d : M.X → X} {k : Nat} (h : Reads M d)
    (r : Routes M d k) : 1 ≤ k := by
  obtain ⟨x, _⟩ := h.1 nil
  obtain ⟨_, _, hits⟩ := r
  obtain ⟨i, _⟩ := hits M.start x
  have := i.isLt
  omega

end HarnessLisp.Relay
