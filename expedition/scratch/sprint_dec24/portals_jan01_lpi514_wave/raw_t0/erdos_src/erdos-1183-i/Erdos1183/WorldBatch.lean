import Erdos1183.WorldReads
import Erdos1183.WorldTicket
import Erdos1183.WorldUpgrade
import Erdos1183.CleanLevyLimits

/-! The actual schedule of rows within an arbitrary current slab.
For old rows the horizon is measured from the original height. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
variable {L : Finset ℕ}

def delay (J : ℕ) := nextEpoch J - J

theorem finish_at (J : ℕ) : J + delay J = nextEpoch J :=
  Nat.add_sub_of_le (Nat.le_add_right _ _)

def Late (B : ℕ) := ∀ i > B, Levy.Good i ∧
    Bits (extension (group i)).period (burst i) ∧
    ∀ t, i ≤ t → t ≤ horizon i → Levy.net t + (((t+1)^6:ℕ):ℝ) ≤ saving i

theorem late_all : ∀ᶠ B in atTop, Late B := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (Levy.good.and (period_increment.and Levy.slack))
  filter_upwards [eventually_ge_atTop m] with B h
  intro i hi
  obtain ⟨hg,he,hs⟩ := hm i (h.trans hi.le)
  exact ⟨hg,extension_price he,hs⟩

structure Batch (P : World) (J : ℕ) (S L : Finset ℕ) : Prop where
  late : Late P.B
  room : J ≤ slab J
  tested : P.B < J
  fixed : epoch P.B J = J
  region : P.phase.Region S (slab J)
  opened : ∀ i ∈ L, i < nextEpoch J
  near : ∀ i ∈ L, nextEpoch J ≤ i^2+1
  live : ∀ i ∈ L, nextEpoch J ≤ horizon i+1

namespace Batch
variable (p : P.Batch J S L)
include p

theorem high : 100 ≤ J := P.large.trans p.tested.le
theorem short : nextEpoch J ≤ 2*J := by have := next_small p.high; omega
theorem at_epoch (hu : J ≤ u) (hv : u < nextEpoch J) :
    epoch P.B u = J := by
  have hh := epoch_range (B := P.B) (t := J) (J := u)
  rw [p.fixed] at hh
  exact hh hu hv

theorem exacted_le (hu : J ≤ u) (hv : u < nextEpoch J) :
    P.phase.exacted u ≤ slab J := by
  change exacted (epoch P.B u) ≤ _
  rw [p.at_epoch hu hv]
  have hp : 0 < J := by have := p.high;omega
  exact (Nat.pow_le_pow_right (by decide)
    (show 4*lg J/5 ≤ lg J by omega)).trans ((lg_lo hp).trans p.room)

theorem birth_eq (hi : i ∈ L) (hl : J ≤ i) : epoch P.B i = J :=
  p.at_epoch hl (p.opened i hi)
end Batch

abbrev Item (P : World) (S L : Finset ℕ) := ↥(P.closed S L)
abbrev KeysAt (P : World) (S : Finset ℕ) := P.phase.Alphabet S

namespace Item
variable (z : P.Item S L)

theorem member : z.val.1.i ∈ L := (mem_closed.mp z.property).1
theorem complete : z.val.1.Full P S := (mem_closed.mp z.property).2.1
theorem good : z.val.1.Fits P S := z.complete.toFits
theorem cut : z.val.2 ∈ cuts z.val.1.n := (mem_closed.mp z.property).2.2
theorem sizes : 2^z.val.1.i ≤ 2*z.val.1.n ∧ z.val.1.n ≤ 4*2^z.val.1.i := z.complete.sizes

theorem scale : Scale (epoch P.B z.val.1.i) z.val.1.i z.val.1.n (budget z.val.1.i : ℝ) :=
  z.good.prepared.scale _ (epoch_le z.good.active) _ z.sizes.1 z.sizes.2
end Item
end World
end
end Erdos1183
