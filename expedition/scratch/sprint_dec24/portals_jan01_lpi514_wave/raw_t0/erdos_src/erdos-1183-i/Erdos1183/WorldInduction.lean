import Erdos1183.WorldProceed

/-! Every epoch uses the same scheme on each high-key region,
then takes their independent product. -/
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

namespace Conditions
variable (h : P.Conditions C) (hc : P.Inspection C)
include h hc

theorem region (ht : slab (P.day n) ≤ P.top)
    (hr : P.phase.Region S (slab (P.day n))) (w : P.State S C n) :
    Nonempty (P.State S C (n+1)) := by
  obtain ⟨q⟩ := w.prepare h.soft ht
  have hb := Lid.batch h.ready (epoch_first P.B n) hr
  have hz := h.ready.ready _ (P.day_pos n)
  have hs := Lid.Setup.scheduled hb hz h.ready.calendar rfl
  obtain ⟨ρ,hp⟩ := q.begin h hs
  exact q.close h hs hp hc ht hr

theorem all (n : ℕ) (ht : ∀ k < n, slab (P.day k) ≤ P.top) (S : Finset ℕ) :
    Nonempty (P.State S C n) := by
  induction n generalizing S with
  | zero => exact ⟨Stage.initial P S C⟩
  | succ n ih =>
    let a := P.divide S (slab (P.day n))
    refine ⟨Stage.join a fun k => Classical.choice ?_⟩
    exact h.region hc (ht _ (Nat.lt_succ_self _)) (a.region k)
      (Classical.choice (ih (fun j hj => ht _ (Nat.lt_succ_of_lt hj)) _))

theorem run (ht : slab (P.day n) ≤ P.top) (S : Finset ℕ) :
    Nonempty (P.State S C (n+1)) :=
  h.all hc _ (fun k hk => (slab_mono (P.day_mono.monotone (Nat.lt_succ_iff.mp hk))).trans ht) S

end Conditions
end World
end
end Erdos1183
