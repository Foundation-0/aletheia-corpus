import Erdos1183.WorldInk
import Erdos1183.WorldFlat

/-! One stored column at a physical site. During an old row the
zero trial includes its W gate, in both the history and the new bank. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {α : Type*} {R : α → Record} {g : Near.Schedule.Slot}
  {z q : P.Item S L}

variable {w : (P.task J S L R).Space} {r s : Record}

theorem picked_site (hr : r.Legal P S) (x : S) (u l : ℕ) :
    r.trial u l (pickKey (P.phase.key S u l x)) = r.trial u l x.val ∧
    r.super (epoch P.B u) (pickKey (P.phase.key S u l x)) =
      r.super (epoch P.B u) x.val := by
  let k := P.phase.key S u l x
  have hm := (pick_spec k).1
  have hn : P.phase.name u l (pickKey k) = P.phase.name u l x.val := (pick_spec k).2
  exact ⟨hr.trials _ _ _ hm _ x.property hn,hr.cover hm x.property hn⟩

theorem ink_column (hr : (R w.1).Legal P S) (z : P.Item S L) (x : S) :
    ((P.task J S L R).row z).column J w u l (P.phase.key S u l x) =
      ((if z.val.1.i < J ∧ l = 0 then (R w.1).super (epoch P.B u) x.val else true) &&
        (P.ink J S L R w).trial u l x.val) := by
  have h := picked_site hr x u l
  rw [Track.column]
  by_cases hm : (u,l) ∈ (P.task J S L R).table
  · rw [ite_eq_left hm,ink_new hm]
    cases l with
    | zero =>
      change (if z.val.1.i < J then
        fun k => P.lid S (R w.1) u k && unwrap w.2 u 0 k else unwrap w.2 u 0)
        (P.phase.key S u 0 x) = _
      by_cases hi : z.val.1.i < J <;> simp [hi,lid,h.2]
    | succ l =>
      simp [Track.renew]
  rw [ite_eq_right hm]
  change P.frozen S J z.val.1.i (R w.1) u l (P.phase.key S u l x) = _
  simp only [frozen,ink,ite_eq_right hm,h.1,h.2]

def localEpoch {κ : ℕ → ℕ → Type*} (p : Epoch n κ) : Epoch n (fun _ _ => Fin n) :=
  ⟨p.word,p.Z,fun _ _ => id,fun u l j => p.table u l (p.key u l j)⟩

theorem localEpoch_renamed {κ : ℕ → ℕ → Type*} (p : Epoch n κ) :
    p.Renamed (localEpoch p) := ⟨rfl,rfl,fun _ _ _ => rfl⟩

end World
end
end Erdos1183
