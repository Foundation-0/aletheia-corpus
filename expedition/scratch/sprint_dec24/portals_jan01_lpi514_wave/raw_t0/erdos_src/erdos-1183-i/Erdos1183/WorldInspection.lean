import Erdos1183.WorldBirth
import Erdos1183.WorldTrim
import Erdos1183.CleanLidStep
import Erdos1183.CleanLidLaunch

/-! Separate the fixed numerical prerequisites of the schedule
from the simultaneous pre-remote inventory estimate. -/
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
variable {e p : ℕ}
variable {C : ℕ}
open Lid

structure Conditions (P : World) (C : ℕ) : Prop where
  ready : Lid.Available P.B C
  soft : Solvent P.B
  funded : Lid.Funded P
  fees : ∀ i > P.B, P.FeesAt i

theorem conditions {H : ℕ} (v : Kit H) (C : ℕ) :
    ∀ᶠ B in atTop, ∀ P : World, P.B = B → P.book = v.book → P.Conditions C := by
  filter_upwards [Lid.available C,solvent,Lid.funded v,current_fees] with B ha hb hc hd
  intro P h hv
  subst B
  exact ⟨ha,hb,hc P rfl hv,hd P rfl⟩

def passesStock (P : World) (S : Finset ℕ) (C J : ℕ) (R : α → Record) : Set α :=
  {a | ∀ A, Newly P C J A → Counted P S A J (R a)}

def Inspection (P : World) (C : ℕ) :=
  ∀ (S : Finset ℕ) (n : ℕ), slab (P.day n) ≤ P.top →
    P.phase.Region S (slab (P.day n)) →
    ∀ (α : Type) [Fintype α] (R : α → Record) (μ : Law α),
    (∀ a, 0 < μ.mass a → (R a).Legal P S) →
    P.Ledger S (n+1) (P.beginSign (n+1)) (P.day (n+1)) (P.day (n+1)) R μ →
    Keeps μ (P.passesStock S C (P.day n) R) (Levy.charge (P.day n))

theorem high_bands (P : World) (J : ℕ) : ∀ i ∈ bands P J, P.B < i :=
  fun _ hi => (mem_bands.mp hi).2.1

end World
end
end Erdos1183
