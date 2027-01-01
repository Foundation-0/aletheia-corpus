import Erdos1183.WorldRay
import Erdos1183.CleanYFloors

/-!
The pre-remote inventory passed from the earlier comparison at U.
For a fixed tag the counted observations are the literal old W
letters on the actual sites. An anchor may be anywhere among
those sites. The same row can occur at several tags.
-/
namespace Erdos1183.World.Lid
open Finset Growth Growth.Time Near.Schedule
open scoped Classical
noncomputable section

def word (P : World) (U m : ℕ) (r : Ray) (j : Fin m) :=
  P.phase.slow U (r.point j)

def priorBits (i h : ℕ) := (rank i+1)^10*(budget i+i*h)

structure Recall (P : World) (S : Finset ℕ) (A U : ℕ) where
  rows : ℕ → ℕ → ℕ → Finset Ray
  spec : ∀ i m h, ∀ r ∈ rows i m h,
    r.i = i ∧ r.n = m ∧ r.Fits P S ∧ A ≤ i ∧ i < 2*A ∧ h ≤ m ∧
      budget i ≤ 1048576*i*h
  through : ∀ i m h, ∀ x ∈ S,
    Row.Few ((rows i m h).filter fun r => ∃ j < m, P.phase.slow U (r.point j) = P.phase.slow U x)
      (word P U m) (2^priorBits i h)

end
end Erdos1183.World.Lid
