import Erdos1183.WorldMark

/-! Deterministic row requirements on an absolute footprint. Only
the bounded-step range is padded or guarded. -/

namespace Erdos1183.Terminal.Run.Anchor
open Finset Growth Growth.Time Growth.Design Word Near.Schedule
open scoped Classical
noncomputable section

def Collar (P : World) (S A : Finset ℕ) (n l : ℕ) :=
  ∀ x ∈ A, ∀ k ≤ n^4, x+k ∈ S ∧
    P.book.Q (border l) (P.atPos (x+k)) = P.book.Q (border l) (P.atPos x)

def TierCollar (P : World) (S A : Finset ℕ) (N l : ℕ) :=
  ∀ x ∈ A, ∀ i, l ≤ i → i ≤ lg (lg (N+1)) →
    ∀ k ≤ pad i * min N (P.book.D (i+1)), x+k ∈ S ∧
    P.book.Q (border i) (P.atPos (x+k)) = P.book.Q (border i) (P.atPos x)

structure Guarded (P : World) (S X : Finset ℕ) (l u : ℕ) : Prop where
  cap : ∀ r : World.Ray, l ≤ r.i → r.i ≤ u → r.Full P S → (∀ j < r.n, r.point j ∈ X) → False
  few : ∀ r : World.Ray, l ≤ r.i → r.i ≤ u → r.Fits P S → r.Deficient P →
    (∀ j < r.n, r.point j ∈ X) → False

end
end Erdos1183.Terminal.Run.Anchor
