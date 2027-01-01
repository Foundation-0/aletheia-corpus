import Erdos1183.CleanLidDay
import Erdos1183.CleanLidBands

/-!
The members of the ordinary band list with height below the
current day were present on the previous day. Joining records
and exposing the new signs preserve all their holdings.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Near.Remote Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S : Finset ℕ} {J n D i : ℕ} {Q : Record} {K : Type}

def Carry (P : World) (S : Finset ℕ) (J : ℕ) (Q : Record) :=
  ∀ z : P.Item S (bands P J), z.val.1.i < J → Q.Holds P z.val J

theorem old_band_sign (h : OldSigns P D J) (hj : epoch P.B J = J)
    (hi : P.B < i) (hu : i < J) : assign (epoch P.B i) ≤ D :=
  h _ (epoch_idem ..) (le_of_not_gt fun he =>
    ((epoch_le hi).trans_lt hu).not_ge (earlier_of_lt (epoch_idem ..) hj he))

namespace Carry

theorem initial (P : World) (S : Finset ℕ) (Q : Record) : Carry P S (P.day 0) Q :=
  fun z hz => False.elim (z.good.active.not_ge (Nat.le_of_lt_succ hz))

theorem retain (h : ∀ z : P.Item S (bands P J), Q.Holds P z.val (nextEpoch J)) :
    Carry P S (nextEpoch J) Q := by
  intro z hz
  exact h ⟨z.val,mem_closed.mpr ⟨previous_band z.member hz,z.complete,z.cut⟩⟩

theorem sign_step (h : Carry P S (P.day n) Q)
    (hi : P.beginSign n ≤ D) (z : P.Signs S D → Bool) :
    Carry P S (P.day n) (P.addSign S D Q z) := by
  intro u hu
  have ha := old_band_sign (oldSigns_day P n) (epoch_first ..) u.good.active hu
  exact (h u hu).later_sign u.scale D (ha.trans hi) _

theorem stitch (a : P.Partition S (slab J) K) (hj : epoch P.B J = J)
    {f : K → Record} (h : ∀ k, Carry P (a.part k) (nextEpoch J) (f k)) :
    Carry P S (nextEpoch J) (a.stitch f) := by
  intro z hz
  have hp : P.B < J := hj ▸ epoch_gt P.B J
  have hs := (assigned_here P.B z.val.1.i).trans_le (assign_mono
    ((P.ahead _ z.good.active).trans (earlier_of_lt hj (epoch_idem ..)
      ((epoch_le z.good.active).trans_lt hz))))
  have hr := a.ray z.good (P.inside _ hp _ hs)
  let u : P.Item (a.part (a.atSite z.val.1.x)) (bands P (nextEpoch J)) :=
    ⟨z.val,mem_closed.mpr ⟨z.member,⟨hr,z.complete.exactLen⟩,z.cut⟩⟩
  exact (h _ u hz).same z.scale (fun j => a.site (hr.covers j))

theorem join (a : P.Partition S (slab (P.day n)) K) {α : K → Type}
    (F : ∀ k, α k → Record) (z : ∀ k, α k)
    (h : ∀ k, Carry P (a.part k) (P.day (n+1)) (F k (z k))) :
    Carry P S (P.day (n+1)) (a.join F z) :=
  stitch a (epoch_first ..) (f := fun k => F k (z k)) h

end Carry
end
end Erdos1183.World.Lid
