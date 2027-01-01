import Erdos1183.WorldSight
import Erdos1183.FiniteLaw
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The old-anchor input for accepted starts near their class cap.
All accepted-sign queries are on the actual footprint A. Extension
through a legal padded ray is a requirement on the geometry only. -/

namespace Erdos1183.Terminal.Run
open Finset Growth Growth.Time Growth.Design Word Near.Schedule
open scoped Classical
noncomputable section

variable {Ω : Type*} [Fintype Ω]

def anchorKey (P : World) (i x : ℕ) :=
  P.book.plus P.top (back i) i (P.atPos x)

def oldTimes (P : World) (i n d : ℕ) {q : ℕ} (x : Fin q → ℕ) (j : Fin q) :=
  (univ : Finset (Fin n)).filter fun r =>
    ∃ k < j, ∃ t : Fin n, P.Sight (exacted (epoch P.B i)) (group i)
      (x j + r.val*d) (x k + t.val*d)

structure Anchored (P : World) (S A : Finset ℕ) (i n d t : ℕ) {q : ℕ}
    (x : Fin q → ℕ) : Prop where
  index : t < n
  near : ∀ j, n ≤ (World.Ray.mk i (x j) d n).size P ∧
    (World.Ray.mk i (x j) d n).size P ≤ n+budget i*i
  fits : ∀ j, (World.Ray.mk i (x j) d n).Fits P S
  support : ∀ j, ∀ r < n, x j+r*d ∈ A
  span : ∀ j k, x j ≤ x k+d
  common : ∀ j k, anchorKey P i (x j+t*d) = anchorKey P i (x k+t*d)
  stale : ∀ j, (oldTimes P i n d x j).card ≤ 3

def anchorPrice (i q K : ℕ) : ℝ :=
  Real.exp (-((budget i * i^2 * q:ℕ):ℝ)/K)

def AnchorQuote (μ : Law Ω) (B : Set Ω) (X : Ω → Finset ℕ) (P : World)
    (S A : Finset ℕ) (i q K : ℕ) : Prop :=
  ∀ n d t, ∀ x : Fin q → ℕ, Anchored P S A i n d t x →
    μ.P {ω | ω ∈ B ∧ ∀ j, ∀ r < n, x j+r*d ∈ X ω} ≤ anchorPrice i q K

end
end Erdos1183.Terminal.Run
