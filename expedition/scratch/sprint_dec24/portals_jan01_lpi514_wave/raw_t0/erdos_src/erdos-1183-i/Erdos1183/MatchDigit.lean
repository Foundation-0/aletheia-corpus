import Erdos1183.ReferenceMatch
import Erdos1183.SlotInput
import Erdos1183.PhysicalIdentity

/-! Translate an observed equality between physical rows into a bounded
first-match view. No restriction on the signs of the unwrapped digits. -/
namespace Erdos1183.Trajectory
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Terminal Erdos1183.Terminal.Correction

variable {S : Finset ℕ} {k N M D m : ℕ} {p : Fin m → ℕ} {b : Choice p} {q L B C : ℤ}

namespace Match
variable (A : Match S k M)


def changeAt (D r : ℕ) (x : ℕ) : ℤ :=
  (A.here x/(D:ℤ))%(r:ℤ) - (A.there x/(D:ℤ))%(r:ℤ)

theorem change_bound {r : ℕ} (hr : 0 < r) (D x : ℕ) :
    |A.changeAt D r x| ≤ (r:ℤ) := by
  have h : (0:ℤ) < r := by exact_mod_cast hr
  unfold changeAt
  have hu := Int.emod_lt_of_pos (A.here x/(D:ℤ)) h
  have hv := Int.emod_lt_of_pos (A.there x/(D:ℤ)) h
  have hu' := Int.emod_nonneg (A.here x/(D:ℤ)) h.ne'
  have hv' := Int.emod_nonneg (A.there x/(D:ℤ)) h.ne'
  rw [abs_le]; constructor <;> omega

theorem change_mod (D r x : ℕ) : (A.changeAt D r x : ZMod r) =
    ((A.here x/(D:ℤ) - A.there x/(D:ℤ) : ℤ) : ZMod r) := by
  rw [changeAt,Int.cast_sub,Int.cast_sub,emod_cast,emod_cast]

def Hits (D : ℕ) (b : Choice p) (L B : ℤ) :=
  ∀ x ∈ S, joint b L B (A.here x/(D:ℤ)) = joint b L B (A.there x/(D:ℤ))

def view (hp : ∀ i, (p i).Prime) (hl : 0 < L) (hd : 0 < D) (he : A.Hits D b L B) :
    View S A.code D (A.changeAt D (radix p)) b L (2*(M:ℤ)) where
  v x := smallVector b (A.here x/(D:ℤ)) (A.there x/(D:ℤ))
  ref := A.offset D
  err := A.error D
  prime := hp
  hd := hd
  epos := by positivity
  small x hx := smallVector_bound hl (he x hx)
  residue x _ := by
    intro i
    rw [smallVector_rep hp b _ _ i,coord,coord,mod_lower (A.change_mod D (radix p) x) i]
  close x hx := A.error_bound hd x hx
  matched x _ := by
    rw [change_mod]
    congr 1
    unfold level error
    ring

variable (P : Correction S (k+1) N) {J I : Type*} [Fintype J] [Fintype I]

theorem physical_split (D r : J → ℕ) (D₀ r₀ : I → ℕ)
    (h : ∀ x ∈ S, A.here x-A.there x =
      (∑ j, (D j:ℤ)*A.changeAt (D j) (r j) x) +
        (∑ i, (D₀ i:ℤ)*A.changeAt (D₀ i) (r₀ i) x)) :
    PhysicalIdentity P (P.apply A.code) D (fun j => A.changeAt (D j) (r j))
      (P.lowerPart D₀ (fun i => A.changeAt (D₀ i) (r₀ i))) := by
  apply P.physical (a := linearForm A.d A.ref)
  intro x hx
  rw [add_assoc,← h x hx]
  have := A.physical x
  omega

end Match
end
end Erdos1183.Trajectory
