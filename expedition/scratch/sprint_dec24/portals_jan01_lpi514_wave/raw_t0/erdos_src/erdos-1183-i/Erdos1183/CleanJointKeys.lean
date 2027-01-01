import Erdos1183.WorldMasked
import Erdos1183.CleanJointLottery

/-!
One combined resampling chooses the fair signs at the core and
only the final trial of one eligible epoch elsewhere. Every site
has a different resampled address.
-/
namespace Erdos1183.World.Scan
open Finset Law Near Near.Schedule Growth Growth.Time Word
open scoped Classical
noncomputable section

variable {P : World} {S H K : Finset ℕ} {A B D U i J g x y u l k : ℕ}
    {Y ι : Type*} {p : Pins ι Y} {r : Record} {a : Y} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool} {v : ι} {w : ℕ → Bool}

structure Combined (P : World) (S H K : Finset ℕ) (A B D U i J g : ℕ) : Prop
    extends Span P i g A B D where
  kept : K ⊆ H
  legal : H ⊆ S
  core : Set.InjOn (P.refined i) ↑K
  labels : Set.InjOn (P.phase.slow J) ↑H
  time : J = epoch P.B i
  low : B ≤ J
  upper : i < U

def key (p : Pins ι Y) (K : Finset ℕ) (i J x : ℕ) :=
  if x ∈ K then p.sign i x else p.trial J (group J) x

namespace Combined
variable (h : Combined P S H K A B D U i J g)
    (hv : p.Valid P S A B D U U)
include h

theorem fixed : epoch P.B J = J := by rw [h.time,epoch_idem]

theorem young : P.B < J := by rw [h.time]; exact epoch_gt ..

theorem bound : J < U := by rw [h.time]; exact (epoch_le h.high).trans_lt h.upper

theorem thin (hx : x ∈ H) (hy : y ∈ H)
    (he : P.phase.name J l x = P.phase.name J l y) : x = y :=
  h.labels hx hy (Prod.mk.inj he).1

include hv

theorem home_label (hx : x ∈ H) (hl : l ≤ group J) [DecidableEq ι]
    (he : v ∈ path p J l x) : P.phase.slow J (p.home v) = P.phase.slow J x := by
  rcases mem_union.mp he with hm|hm
  · have ht := (hv.masks.tag J h.low h.bound x (h.legal hx) v hm).2
    rw [h.fixed] at ht
    exact (Prod.mk.inj ht).1
  obtain ⟨k,hk,rfl⟩ := in_gates hm
  exact (Prod.mk.inj (hv.trials.tag J h.low h.bound _ (hk.trans hl) x (h.legal hx)).2).1

theorem last_inj : Set.InjOn (p.trial J (group J)) ↑H := by
  intro x hx y hy he
  have hx' := (hv.trials.tag J h.low h.bound _ le_rfl x (h.legal hx)).2
  have hy' := (hv.trials.tag J h.low h.bound _ le_rfl y (h.legal hy)).2
  rw [he] at hx'
  exact h.thin hx hy (hx'.symm.trans hy')

theorem last_sign (hx : x ∈ H) (hy : y ∈ H) : p.sign i x ≠ p.trial J (group J) y := by
  intro he
  have hh := (hv.signs.tag i h.start (h.seen.trans_le h.stop) x (h.legal hx)).1
  rw [he,(hv.trials.tag J h.low h.bound _ le_rfl y (h.legal hy)).1] at hh
  contradiction

theorem injective : Set.InjOn (key p K i J) ↑H := by
  intro x hx y hy he
  unfold key at he
  split at he <;> split at he
  · exact inject hv h.toSpan (h.kept.trans h.legal) h.core ‹_› ‹_› he
  · exact False.elim (h.last_sign hv hx hy he)
  · exact False.elim (h.last_sign hv hy hx he.symm)
  exact h.last_inj hv hx hy he

end Combined

end
end Erdos1183.World.Scan
