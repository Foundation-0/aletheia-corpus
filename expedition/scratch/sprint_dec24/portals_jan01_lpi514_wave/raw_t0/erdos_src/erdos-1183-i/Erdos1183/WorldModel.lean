import Erdos1183.WorldReset

/-! Existential reference representation for a cutoff. Keeping this
as data lets independent regions use different finite alphabets. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {A B D U V x y : ℕ}
variable {α : Type} [Fintype α] {R : α → Record} {μ ν : Law α} {c d : ℝ}

structure Model (P : World) (S : Finset ℕ) (A B D U V : ℕ)
    (R : α → Record) (μ : Law α) (c : ℝ) where
  ext : Type
  old : Type
  addr : Type
  [extFin : Fintype ext]
  [oldFin : Fintype old]
  [addrFin : Fintype addr]
  [addrEq : DecidableEq addr]
  display : Presentation P S A B D U V R ext old addr
  against : P.Against S A B R μ display.source.law c

attribute [instance] Model.extFin Model.oldFin Model.addrFin Model.addrEq

namespace Model

def start (P : World) (S : Finset ℕ) (A B : ℕ) (R : α → Record) (μ : Law α) :
    P.Model S A B A B B R μ 0 where
  ext := α
  old := Unit
  addr := Unit
  display := P.reset S A B R μ
  against := reset_against

def raise (m : P.Model S A B D U V R μ c) (h : c ≤ d) :
    P.Model S A B D U V R μ d where
  ext := m.ext
  old := m.old
  addr := m.addr
  display := m.display
  against := m.against.add h

def prior (m : P.Model S A B D J (nextEpoch J) R μ c)
    (hc : Pins.Covers P L A B D J (nextEpoch J))
    (hn : 0 ≤ c) (hp : c * (4*2^nextEpoch J) ≤ 1) :
    P.Prior J S L R μ m.ext m.old m.addr :=
  m.display.prior hc m.against hn hp

theorem reports (m : P.Model S A B D J J R μ c)
    (batch : P.Batch J S L) (hc : Pins.Covers P (Lid.newBands L J) A B D J J)
    (hn : 0 ≤ c) (hp : c * (4*2^nextEpoch J) ≤ 1)
    (h : List (Lid.Sample P S L J)) (hh : h.length = moment J) :
    Nonempty (Lid.Prior P S L J R μ h Record.View m.ext m.old m.addr) :=
  m.display.admits batch hc m.against hn hp h hh

end Model
end World
end
end Erdos1183
