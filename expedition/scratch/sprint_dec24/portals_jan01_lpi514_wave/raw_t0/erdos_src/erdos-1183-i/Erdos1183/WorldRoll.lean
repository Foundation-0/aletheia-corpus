import Erdos1183.WorldLedger
import Erdos1183.WorldZModel
import Erdos1183.WorldTrialModel
import Erdos1183.WorldTrim

/-! Keep the whole family of comparison cutoffs across an opening,
a sweep and an optional end-of-epoch conditioning. -/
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
namespace Ledger
open Fees Lid Remote
open scoped Lid.Setup

theorem opening {G : Type} [Fintype G] [DecidableEq G]
    {v : Lid.Setup P S L (P.day n) n G} {k : v.First α} {ρ : Law (α × v.Draws)}
    (h : P.Ledger S (n+1) D (P.day n) (P.day n) R μ) (hs : Solvent P.B)
    (hp : v.Passed k R μ ρ)
    (d : ∀ e ≤ n, v.Division k R μ (P.beginSign e) (P.day e)) :
    P.Ledger S (n+1) D (P.day n) (P.day (n+1)) (v.next R) ρ := by
  intro e he
  obtain ⟨m⟩ := h _ he
  have hl := P.day_mono.monotone (Nat.le_of_lt_succ he)
  have hb := P.day_pos e
  refine ⟨((d e (Nat.le_of_lt_succ he)).advance hl hb m hp).raise ?_⟩
  unfold balance
  rw [P.day_next]
  linarith only [(hs _ hb).1.mask _ hl]

variable {η : Law (P.task (P.day n) S L R).Space}
  (h : P.Ledger S (n+1) D (P.day n) (P.day (n+1)) R μ)
  (hs : Solvent P.B) (v : P.Batch (P.day n) S L)
  (hh : (P.task (P.day n) S L R).done μ η)
include h hs v hh

theorem sweep :
    P.Ledger S (n+1) D (P.day (n+1)) (P.day (n+1)) (P.ink (P.day n) S L R) η := by
  intro e he
  obtain ⟨m⟩ := h _ he
  have hl := P.day_mono.monotone (Nat.le_of_lt_succ he)
  refine ⟨(m.sweep v hl hh).raise ?_⟩
  have ht := (hs _ (P.day_pos e)).1.trial _ hl
  have hz : 0 < Levy.charge (P.day n) := Real.exp_pos _
  unfold balance
  rw [P.day_next]
  linarith only [ht,hz]

theorem trim {E : Set (P.task (P.day n) S L R).Space}
    (hk : Keeps η E (Levy.charge (P.day n))) :
    P.Ledger S (n+1) D (P.day (n+1)) (P.day (n+1)) (P.ink (P.day n) S L R) (η.cond hk.pos) := by
  intro e he
  obtain ⟨m⟩ := h _ he
  have hl := P.day_mono.monotone (Nat.le_of_lt_succ he)
  refine ⟨(hk.impose (m.sweep v hl hh)).raise ?_⟩
  have ht := (hs _ (P.day_pos e)).1.trial _ hl
  unfold balance
  rw [P.day_next]
  linarith only [ht]

end Ledger
end World
end
end Erdos1183
