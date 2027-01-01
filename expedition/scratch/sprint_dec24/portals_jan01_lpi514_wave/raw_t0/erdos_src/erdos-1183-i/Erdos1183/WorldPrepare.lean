import Erdos1183.WorldLedger
import Erdos1183.WorldIssue

/-! The physical state at the beginning of a day and the successive
states during assignment of fresh signs. -/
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

structure Stage (P : World) (S : Finset ℕ) (C n D e : ℕ) where
  sample : Type
  [finite : Fintype sample]
  read : sample → Record
  law : Law sample
  ledger : P.Ledger S e D (P.day n) (P.day n) read law
  guards : ∀ x, 0 < law.mass x → Guards P S C D (P.day n) (read x)
  holds : ∀ x, 0 < law.mass x → Carry P S (P.day n) (read x)
  issued : ∀ x, 0 < law.mass x → P.Issued S n (read x)

attribute [instance] Stage.finite

abbrev State (P : World) (S : Finset ℕ) (C n : ℕ) :=
  P.Stage S C n (P.beginSign n) n

namespace Stage
def initial (P : World) (S : Finset ℕ) (C : ℕ) : P.State S C 0 where
  sample := Unit
  read := fun _ => ⟨fun _ => false,fun _ _ => false,fun _ _ => false,fun _ _ _ => false⟩
  law := uniform _
  ledger := fun _ he => False.elim (Nat.not_lt_zero _ he)
  guards := fun _ _ => Guards.initial _ (by constructor <;> intros <;> rfl) (fun _ _ _ => rfl)
  holds := fun _ _ => Carry.initial P S _
  issued := fun _ _ => Issued.initial P S _

def reset (w : P.State S C n) : P.Stage S C n (P.beginSign n) (n+1) :=
  ⟨w.sample,w.read,w.law,w.ledger.reset,w.guards,w.holds,w.issued⟩

theorem sign (w : P.Stage S C n i (n+1)) (hs : Solvent P.B) (hl : P.beginSign n ≤ i)
    (hu : i < P.beginSign (n+1)) (ht : slab (P.day n) ≤ P.top) :
    Nonempty (P.Stage S C n (i+1) (n+1)) := by
  obtain ⟨K,hd⟩ := obtain_draw ((P.begin_early n).trans_le hl)
    ((P.inside _ (P.day_pos n) i hu).trans ht) (fun a ha => (w.guards a ha).legal)
  exact ⟨_,P.put S i w.read,w.law.step K,w.ledger.sign hl hs hd,
    Guards.sign_step hl w.guards hd,fun a ha =>
      (w.holds _ (step_support ha).1).sign_step hl a.2,fun a ha =>
      (w.issued _ (step_support ha).1).sign_step hl a.2⟩

theorem prepare (w : P.State S C n) (hs : Solvent P.B) (ht : slab (P.day n) ≤ P.top) :
    Nonempty (P.Stage S C n (P.beginSign (n+1)) (n+1)) := by
  suffices ∀ j, P.beginSign n ≤ j → j ≤ P.beginSign (n+1) →
      Nonempty (P.Stage S C n j (n+1)) from this _ (P.begin_mono (Nat.le_succ _)) le_rfl
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => exact fun _ => ⟨reset w⟩
  | succ j hj ih =>
    intro hu
    obtain ⟨z⟩ := ih (Nat.le_of_succ_le hu)
    exact z.sign hs hj hu ht

def join {K : Type} [Fintype K] [DecidableEq K] (a : P.Partition S (slab (P.day n)) K)
    (w : ∀ k, P.State (a.part k) C (n+1)) : P.State S C (n+1) where
  sample := ∀ k, (w k).sample
  read := a.join fun k => (w k).read
  law := product fun k => (w k).law
  ledger := Ledger.stitch a (fun k => (w k).ledger)
  guards := fun z hz => Guards.join a _ z (fun k => (w k).guards _ (Partition.positive hz k))
  holds := fun z hz => Carry.join a _ z (fun k => (w k).holds _ (Partition.positive hz k))
  issued := fun z hz => Issued.join a _ z (fun k => (w k).issued _ (Partition.positive hz k))

end Stage
end World
end
end Erdos1183
