import Erdos1183.WorldPinMap

/-! Compile the assignment bank into the physical circuit used for a sweep. -/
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

variable [Fintype ι]
def circuit (hd : p.Decoded P S A B D J (nextEpoch J) r o b₀ read)
    (hv : p.Valid P S A B D J (nextEpoch J)) (hc : Covers P L A B D J (nextEpoch J)) :
    Circuit P S L J ι where
  toStrip := strip hd hv hc
  trial := p.pin P S
  residual := p.set P S
  allowed := p.allowed P S o
  inj _ _ hu := trial_inj hv hc hu
  sep _ _ hu _ _ ht k q he := Field.trial.inj
    (((pin_mark hv hc hu k).1.symm.trans (congrArg p.field he)).trans (pin_mark hv hc ht q).1)
  late _ _ _ _ hu hb k _ _ := ignores (pin_mark hv hc hu k) (not_lt.mpr hb)
  diff := by
    intro i hi u l hu k x hx he
    have hp := (pin_mark hv hc hu k).1
    have hs := (hv.signs.tag _ (hc.lower _ hi) (hc.upper _ hi) _ hx).1
    cases (hp.symm.trans (congrArg p.field he)).trans hs
  raw := by
    intro i hi x hx u hu k he
    have hs := (hv.signs.tag _ (hc.lower _ hi) (hc.upper _ hi) _ hx).1
    cases hs.symm.trans (mask_mark hv hc hu he).1
  split := by
    intro t l ht q u hu k he
    cases (pin_mark hv hc ht q).1.symm.trans (mask_mark hv hc hu he).1
  keptTrial := by
    intro u l hu x
    rw [pin_eq hv hc hu x]
    exact marked (hv.trials.tag _ (hc.low hu.1) hu.2.1 _ hu.2.2 _ x.property)
  trackTrial _ _ hu k _ _ := trial_track hv hc hu k
  keptMask := by
    intro u hu x z hz
    rw [(mask_eq hv hc hu x).1] at hz
    exact marked (hv.masks.tag _ (hc.low hu) hu.1 _ x.property _ hz)
  trackMask _ hu x _ _ _ hz := mask_track hv hc hu x hz

theorem realizes : (circuit hd hv hc).Realizes read b₀ := by
  refine ⟨original hd hv hc,?_,?_,?_⟩
  · intro u l hu k
    exact hd.rate _ (hc.low hu.1) hu.2.1 _ hu.2.2 _ (pick_spec k).1
  · intro f u l hu x
    change _ = f (p.pin _ _ _ _ _)
    rw [pin_eq hv hc hu x]
    exact hd.trial _ _ (hc.low hu.1) hu.2.1 _ hu.2.2 _ x.property
  intro f u hu x
  rw [hd.cover f _ (hc.low hu) hu.1 _ x.property]
  simp only [Circuit.opens,circuit,allowed,admits,(mask_eq hv hc hu x).1,(mask_eq hv hc hu x).2]

end Pins
end World
end
end Erdos1183
