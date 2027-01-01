import Erdos1183.TreePieceSquares

/-! Three local failures. The cap row and tiny row both come from
DisjointTail. No overlap control between these and square requests
is imposed. -/

namespace Erdos1183.Tree.Pieces
open Finset Growth Terminal Erdos1183.Tree.Dyadic Compare.Clock
open scoped Classical BigOperators
noncomputable section

variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {w : Ω → ℕ → Bool}
    {x a B n k N L : ℕ} {S : Finset ℕ}

def fails (a B n : ℕ) (i : Fin 3) (Y : Finset ℕ) :=
  if i = 0 then flagged (lg n/a) Y
  else if i = 1 then flagged (B*lg n) Y
  else ¬ RectangleFree Y (square (idx n+1))

def dirty (a B n : ℕ) (Y : Finset ℕ) := ∃ i, fails a B n i Y

theorem clean (h : ¬dirty a B n S) :
    ¬flagged (lg n/a) S ∧ ¬flagged (B*lg n) S ∧ RectangleFree S (square (idx n+1)) := by
  refine ⟨fun h₀ => h ⟨0,by simpa [fails] using h₀⟩,fun h₁ => h ⟨1,by simpa [fails] using h₁⟩,?_⟩
  by_contra h₂
  exact h ⟨2,by simpa [fails] using h₂⟩

theorem priced (hr : ∀ n ≥ L, Room a B n) (hl : 2 ≤ L)
    (hp : DisjointTail μ w a N L) (hq : LocalSets μ w N L) :
    Priced (dirty a B) N L (power B) w μ := by
  intro n hn x hx b k hk hk'
  apply combine (bad := fails a B n) (by simp) (hl.trans hn) hk
  intro i j hj hj'
  have h := hr n hn
  by_cases h₀ : i = 0
  · subst i
    exact h.row_price hp hn hx b hj le_rfl
  by_cases h₁ : i = 1
  · subst i
    exact h.row_price hp hn hx b hj
      ((Nat.div_le_self _ _).trans (Nat.le_mul_of_pos_left _ (by have := h.cap;omega)))
  have h₂ : i = 2 := by omega
  subst i
  exact h.square_price hq hn hx b hj (hj'.trans hk')

end
end Erdos1183.Tree.Pieces


