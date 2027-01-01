import Erdos1183.CleanRegister
import Erdos1183.CleanHits

/-!
The symbolic collision rule and the old-process register produce
all the concrete evidence for one extension of a moment tuple.
-/
namespace Erdos1183.Near.Schedule.Board
open Finset Law
open scoped Classical
noncomputable section

variable {s : ℕ} {ι γ Y : Type*} {κ : ℕ → ℕ → Type*}
  [DecidableEq ι] [Fintype ι] [DecidableEq γ] [∀ u l, Fintype (κ u l)]
  {a : Board s ι κ} {p : Bank ι} {old : Finset ι}
  {H : Hits s} {c : Register γ Y} {y : Y} {key : Fin s → γ}

theorem Wired.justify (w : a.Wired p c.startOf) (f : a.Compatible old H)
    (r : H.fresh → a.actual → a.Recorded p c y key H.main) :
    Reads (κ := fun _ => Bool) a.scope (ind a.bad) ∧
    Evidence κ p old c.fees y a.bad (H.price a.toForm) (H.sites a.toForm key) := by
  refine ⟨w.bad_reads,?_⟩
  rw [Hits.price,Hits.sites]
  by_cases hf : H.fresh
  · rw [ite_eq_left hf]
    by_cases ha : a.actual
    · rw [ite_eq_left ha,ite_eq_left ⟨hf,ha⟩]
      exact .fresh a.event (w.actual_term (f.main hf) ha)
        ((r hf ha).allocated w (f.main hf) ha)
    rw [ite_eq_right ha,ite_eq_right (fun h => ha h.2)]
    exact .short a.event (w.short_term (f.main hf) ha)
  rw [ite_eq_right hf,ite_eq_right (show ¬ (H.fresh ∧ a.actual) from fun h => hf h.1)]
  rcases a.lower.eq_or_lt with he|hi
  · rw [ite_eq_left he]
    exact .now a.event (w.copy f.current)
  rw [ite_eq_right hi.ne]
  by_cases hr : H.few (group a.i)
  · rw [ite_eq_left hr]
    exact .original a.event (w.original_term hi hr (f.level _ le_rfl (a.reached hi).1))
  rw [ite_eq_right hr]
  by_cases hh : group a.i < a.h ∧ H.few a.h
  · rw [ite_eq_left hh]
    exact .raised a.event (w.promoted hi hh.2 hh.1 (f.level _ hh.1.le le_rfl))
  rw [ite_eq_right hh]
  exact .now a.event (w.copy f.current)

end
end Erdos1183.Near.Schedule.Board
