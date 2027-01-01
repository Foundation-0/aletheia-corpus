import Erdos1183.CarryWord
import Mathlib.Data.Matrix.Mul

/-! Record the choice of one of k reference trajectories in k+1 integer
coordinates, irrespective of the number of observation times. -/
namespace Erdos1183.Trajectory
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row

variable {S : Finset ℕ} {k M D : ℕ}


structure Match (S : Finset ℕ) (k M : ℕ) where
  d : ℤ
  ref : Fin k → ℤ
  pick : ℕ → Fin k
  t : ℕ → ℤ
  u : ℕ → ℤ
  main : ∀ x ∈ S, 0 ≤ t x ∧ t x ≤ M
  other : ∀ x ∈ S, 0 ≤ u x ∧ u x ≤ M

namespace Match
variable (A : Match S k M)

def here (x : ℕ) := (x:ℤ) + A.t x*A.d
def there (x : ℕ) := A.ref (A.pick x) + A.u x*A.d

def code (x : ℕ) : Fin (k+1) → ℤ :=
  Fin.cons (A.u x-A.t x) (fun j : Fin k => if A.pick x = j then (1:ℤ) else 0)

def linearForm (d : ℤ) (r : Fin k → ℤ) : Fin (k+1) → ℤ := Fin.cons d r

theorem evaluate (d : ℤ) (r : Fin k → ℤ) (x : ℕ) :
    linearForm d r ⬝ᵥ A.code x = d*(A.u x-A.t x) + r (A.pick x) := by
  simp [dotProduct,Fin.sum_univ_succ,linearForm,code]

theorem bounded (hm : 0 < M) (x : ℕ) (hx : x ∈ S) (i : Fin (k+1)) :
    (A.code x i).natAbs ≤ M := by
  have ht := A.main x hx
  have hu := A.other x hx
  cases i using Fin.cases with
  | zero => change (A.u x-A.t x).natAbs ≤ M; omega
  | succ i =>
    simp only [code,Fin.cons_succ]
    split <;> simp; omega

theorem physical (x : ℕ) :
    (x:ℤ) - linearForm A.d A.ref ⬝ᵥ A.code x = A.here x-A.there x := by
  rw [evaluate,here,there]
  ring

def offset (D : ℕ) : Fin (k+1) → ℤ :=
  linearForm (A.d/(D:ℤ)) (fun i => A.ref i/(D:ℤ))

def error (D x : ℕ) :=
  A.here x/(D:ℤ) - A.there x/(D:ℤ) - ((x:ℤ)/D - A.offset D ⬝ᵥ A.code x)

theorem error_bound (hD : 0 < D) (x : ℕ) (hx : x ∈ S) :
    |A.error D x| ≤ 2*(M:ℤ) := by
  let X := fun n : ℕ => (n:ℤ)
  let Y := fun n : ℕ => A.ref (A.pick n)
  let V := fun _n : ℕ => A.d
  have ht : ∀ _i : Unit, |A.t x| ≤ (M:ℤ) := fun _ => by
    have := A.main x hx; rw [abs_le]; omega
  have hu : ∀ _i : Unit, |A.u x| ≤ (M:ℤ) := fun _ => by
    have := A.other x hx; rw [abs_le]; omega
  have hd : (0:ℤ) < D := by exact_mod_cast hD
  let c := fun i : Unit => A.t x
  let c' := fun i : Unit => A.u x
  have h1 := carry_le (t := c) hd ht X V x ()
  have h2 := carry_le (t := c') hd hu Y V x ()
  have e : A.error D x = carry D c X V x () - carry D c' Y V x () := by
    have h := floor_split hd c X V x ()
    have h' := floor_split hd c' Y V x ()
    unfold error here there offset
    rw [evaluate]
    dsimp only [X,Y,c,c',V] at h h'
    dsimp only [X,Y,c,c',V]
    linarith only [h,h']
  rw [e]
  exact (abs_sub _ _).trans (by omega)

end Match
end
end Erdos1183.Trajectory
