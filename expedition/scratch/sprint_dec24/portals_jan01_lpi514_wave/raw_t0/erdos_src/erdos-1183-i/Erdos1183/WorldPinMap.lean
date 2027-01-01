import Erdos1183.WorldCover

/-! Factor each physical occurrence through the single representative
picked for its table key, independent of the actual word. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {ι Y : Type*} {x y : ℕ}
variable {A B D U V : ℕ} {α Ξ : Type*} {R : α → Record}
namespace Pins
variable {p : Pins ι Y} {r : Record} {b₀ : Bank ι} {o : Y}
  {read : (ι → Bool) → Record} {v : ι} {f f' : ι → Bool}
variable (hd : p.Decoded P S A B D J (nextEpoch J) r o b₀ read)
    (hv : p.Valid P S A B D J (nextEpoch J)) (hc : Covers P L A B D J (nextEpoch J))

theorem Covers.low (hc : Covers P L A B D J (nextEpoch J))
    (hu : P.Spans L J u) : B ≤ u := by
  obtain ⟨i,hi,h⟩ := hu.2
  exact (hc.first _ hi).trans h

def pin (p : Pins ι Y) (P : World) (S : Finset ℕ) (u l : ℕ) (k : P.KeysAt S u l) :=
  p.trial u l (pickKey k)

def set (p : Pins ι Y) (P : World) (S : Finset ℕ) (u : ℕ) (k : P.KeysAt S u 0) :=
  p.bits u (pickKey k)

def allowed (p : Pins ι Y) (P : World) (S : Finset ℕ) (o : Y) (u : ℕ) (k : P.KeysAt S u 0) :=
  o ∈ p.hit (pickKey k) u

include hv hc

theorem pin_mark (hu : P.Carries L J u l) (k : P.KeysAt S u l) :
    p.mark P (p.pin P S u l k) (.trial u l) (pickKey k) :=
  hv.trials.tag _ (hc.low hu.1) hu.2.1 _ hu.2.2 _ (pick_spec k).1

theorem mask_mark (hu : P.Spans L J u) {k : P.KeysAt S u 0} (h : v ∈ p.set P S u k) :
    p.mark P v (.mask (epoch P.B u)) (pickKey k) :=
  hv.masks.tag _ (hc.low hu) hu.1 _ (pick_spec k).1 v h

theorem pin_eq (hu : P.Carries L J u l) (x : S) :
    p.pin P S u l (P.phase.key S u l x) = p.trial u l x.val :=
  hv.trials.eq _ (hc.low hu.1) hu.2.1 _ hu.2.2 _ (pick_spec _).1 _ x.property
    (pick_spec (P.phase.key S u l x)).2

theorem mask_eq (hu : P.Spans L J u) (x : S) :
    p.set P S u (P.phase.key S u 0 x) = p.bits u x.val ∧
      p.hit (pickKey (P.phase.key S u 0 x)) u = p.hit x.val u :=
  hv.masks.eq _ (hc.low hu) hu.1 _ (pick_spec _).1 _ x.property
    (pick_spec (P.phase.key S u 0 x)).2

variable [Fintype ι]

theorem trial_track (hu : P.Carries L J u l)
    (k : P.KeysAt S u l) (h : p.pin P S u l k ∈ p.footprint P x) :
    k.val = P.phase.name u l x :=
  (pick_spec k).2.symm.trans (tagged (pin_mark hv hc hu k) h)

theorem trial_inj (hu : P.Carries L J u l) :
    Function.Injective (p.pin P S u l) := by
  intro k q he
  exact Subtype.ext ((trial_track hv hc hu k (he.symm ▸ marked (pin_mark hv hc hu q))).trans
    (pick_spec q).2)

theorem mask_track (hu : P.Spans L J u) (x : S)
    (h : v ∈ p.set P S u (P.phase.key S u 0 x)) (hb : v ∈ p.footprint P y) :
    P.baseName x.val = P.baseName y := by
  rw [(mask_eq hv hc hu x).1] at h
  have he := tagged (hv.masks.tag _ (hc.low hu) hu.1 _ x.property _ h) hb
  have hh := P.phase.zero.mp he
  exact Layout.w_eq.mpr ((Layout.w_eq.mp hh).mono le_rfl le_rfl (Nat.zero_le _))

end Pins
end World
end
end Erdos1183
