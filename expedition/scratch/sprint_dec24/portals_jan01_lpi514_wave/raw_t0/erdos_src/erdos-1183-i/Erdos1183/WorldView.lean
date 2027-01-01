import Erdos1183.WorldReads

/-! A fixed query at a site sees all assigned entries there.
The size of the comparison is charged in sites and levels. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {ι Y : Type*} {x y : ℕ}
namespace Record
variable {r s : Record}

def site (r : Record) (x : ℕ) :=
  (r.base x,(fun i => r.signBit i x),(fun u => r.super u x),(fun u l => r.trial u l x))

def view (S : Finset ℕ) (r : Record) := fun x => if x ∈ S then some (r.site x) else none

abbrev View := ℕ → Option (Bool × (ℕ → Bool) × (ℕ → Bool) × (ℕ → ℕ → Bool))

theorem view_iff : view S r = view S s ↔ ∀ x ∈ S, r.site x = s.site x := by
  refine ⟨fun he x hx => ?_,fun h => ?_⟩
  · simpa [view,hx] using congrFun he x
  funext x
  by_cases hx : x ∈ S
  · simp [view,hx,h _ hx]
  simp [view,hx]

theorem view_subset (ht : T ⊆ S) (he : view S r = view S s) : view T r = view T s :=
  view_iff.mpr fun x hx => view_iff.mp he x (ht hx)

namespace Same
variable (he : r.site x = s.site x)
include he
theorem base : r.base x = s.base x := congrArg Prod.fst he
theorem sign (i : ℕ) : r.signBit i x = s.signBit i x := congrArg (fun e => e.2.1 i) he
theorem cover (u : ℕ) : r.super u x = s.super u x := congrArg (fun e => e.2.2.1 u) he
theorem trial (u l : ℕ) : r.trial u l x = s.trial u l x := congrArg (fun e => e.2.2.2 u l) he

theorem mask (P : World) (u l : ℕ) : r.mask P u x l = s.mask P u x l := by
  induction l with
  | zero => rw [Record.mask,Record.mask,cover he,trial he]
  | succ l ih => rw [Record.mask,Record.mask,ih,trial he]

theorem shift (P : World) (i u : ℕ) : r.shift P i u x = s.shift P i u x := by
  exact congrArg₂ Bool.xor (congrArg₂ Bool.xor (base he)
    (blend_congr fun _ _ => sign he _)) (blend_congr fun _ _ => mask he P _ _)

theorem input (P : World) (i : ℕ) : r.incoming P i x = s.incoming P i x := shift he P _ _
end Same
end Record
end World
end
end Erdos1183
