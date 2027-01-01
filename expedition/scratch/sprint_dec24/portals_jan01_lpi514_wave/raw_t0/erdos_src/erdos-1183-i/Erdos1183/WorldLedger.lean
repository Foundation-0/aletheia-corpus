import Erdos1183.WorldMerge
import Erdos1183.WorldDay
import Erdos1183.WorldSignModel

/-! Maintain comparisons for every earlier epoch, including the one
just about to open. The first sign at a cutoff is its reveal frontier. -/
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

def Solvent (B : ℕ) := ∀ i > B, Fees.Paid i ∧ Fees.Cheap i

theorem solvent : ∀ᶠ B in atTop, Solvent B := by
  obtain ⟨b,h⟩ := eventually_atTop.mp (Fees.paid.and Fees.cheap)
  exact (eventually_ge_atTop b).mono (fun _ ht _ hi => h _ (ht.trans hi.le))

abbrev Account (P : World) (S : Finset ℕ) (e D U V : ℕ) (R : α → Record) (μ : Law α) :=
  P.Model S (P.beginSign e) (P.day e) D U V R μ (Fees.balance (P.day e) D U V)

def Ledger (P : World) (S : Finset ℕ) (n D U V : ℕ) (R : α → Record) (μ : Law α) :=
  ∀ e < n, Nonempty (P.Account S e D U V R μ)

namespace Ledger

theorem reset (h : P.Ledger S n (P.beginSign n) (P.day n) (P.day n) R μ) :
    P.Ledger S (n+1) (P.beginSign n) (P.day n) (P.day n) R μ := by
  intro e he
  rcases (Nat.lt_succ_iff.mp he).eq_or_lt with rfl|hh
  · exact ⟨(Model.start P S (P.beginSign e) (P.day e) R μ).raise (Fees.total_nn ..)⟩
  exact h _ hh

theorem sign (h : P.Ledger S (n+1) i U V R μ)
    {K : α → Law (P.Signs S i → Bool)} (hl : P.beginSign n ≤ i)
    (hs : Solvent P.B) (hd : P.Draw S i R μ K) :
    P.Ledger S (n+1) (i+1) U V (P.put S i R) (μ.step K) := by
  intro e he
  have ha := (P.begin_mono (Nat.lt_succ_iff.mp he)).trans hl
  have hp := (hs _ (P.day_pos e)).1.sign i ((P.begin_day e).trans ha)
  obtain ⟨m⟩ := h _ he
  refine ⟨(m.sign ha hd).raise ?_⟩
  unfold Fees.balance
  linarith only [hp]

theorem stitch {K : Type} [Fintype K] [DecidableEq K] {Ω : K → Type}
    [∀ k, Fintype (Ω k)] {w : ∀ k, Ω k → Record} {p : ∀ k, Law (Ω k)}
    (a : P.Partition S (slab (P.day n)) K)
    (h : ∀ k, P.Ledger (a.part k) (n+1) (P.beginSign (n+1)) U V (w k) (p k)) :
    P.Ledger S (n+1) (P.beginSign (n+1)) U V (a.join w) (product p) := by
  intro e he
  exact ⟨a.merge (P.begin_early e) (covers_signs (P.day_pos n))
    (slab_mono (P.day_mono.monotone (Nat.lt_succ_iff.mp he)))
    (fun k => Classical.choice (h k e he))⟩

end Ledger
end World
end
end Erdos1183
