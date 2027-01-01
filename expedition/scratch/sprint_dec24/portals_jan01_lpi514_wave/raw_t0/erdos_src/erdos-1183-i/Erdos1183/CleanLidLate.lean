import Erdos1183.CleanLidUpgrade
import Erdos1183.CleanLidHeavy

/-!
Late witness rows need no archive. The repeated anchor count
at the original band controls the old words. Their exact
disclosure at the new epoch is paid once per literal row.
-/
namespace Erdos1183.World.Lid
open Finset Near Near.Schedule Growth Growth.Time Growth.Design
open Erdos1183.Row
open scoped Classical
noncomputable section

variable {P : World} {S : Finset ℕ} {i n J : ℕ}
    {w : P.phase.Alphabet S J 0}

def witnessBits (i : ℕ) := (stretch i + 10*stretch i) + extraBits i

theorem late_list (w : P.phase.Alphabet S J 0) (hi : P.B < i)
    (hp : priced P i) (hu : paid P i) :
    Few ((heavy P S i).hitBy w) (fun r => (r.n,raw P (P.phase.exacted J) i r))
      (2^witnessBits i) := by
  let d := heavy P S i
  have h := d.anchored w
  have hn : Few (d.hitBy w) Ray.n (2^stretch i) := by
    refine ⟨range (pad i+1),by rw [card_range]; exact lengths hi,?_⟩
    intro r hr
    exact mem_range.mpr (Nat.lt_succ_of_le
      ((show r.i = i from h.band _ hr) ▸ (h.fits _ hr).bound))
  have hv := h.small (K := i) hp (show i ≤ 2*i by omega) (horizon_ge i)
    (fun _ hr => deficit (mem_filter.mp hr).1)
  have hm := hn.pair hv
  rw [← pow_add] at hm
  refine h.upgrade hu hm ?_
  intro r _ q _ he hf
  obtain ⟨hn,ho⟩ := Prod.mk.inj he
  exact Prod.ext hn (funext fun j => hf j (downgrade ho j))

variable {X : Set (P.phase.Alphabet S J 0)}
    {Q : Finset (Slip (P.phase.Alphabet S J 0))} {T : Finset Q}

theorem late_through (hi : P.B < i) (hp : priced P i) (hu : paid P i)
    (ht : ∀ u ∈ T, u.val ∈ (heavy P S i).issues J X ∧ w ∈ (u.val.test n).test.scope) :
    T.card ≤ 2^witnessBits i := by
  let d := heavy P S i
  refine d.through (late_list w hi hp hu) ?_ ht
  intro r hr q hq he
  obtain ⟨hn,hw⟩ := Prod.mk.inj he
  exact ⟨chosen (d.band _ hr) (d.band _ hq) hn hw,fun j _ => congrFun hw j⟩

end
end Erdos1183.World.Lid
