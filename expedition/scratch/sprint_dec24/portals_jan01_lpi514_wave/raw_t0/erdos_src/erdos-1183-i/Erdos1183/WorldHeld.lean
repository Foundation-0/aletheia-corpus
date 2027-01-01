import Erdos1183.WorldFlat
import Erdos1183.WorldPanel

/-! The invariant on an old physical row uses every actual edit
through the previous cutoff and no later assignments. -/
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

variable {a : α}

theorem frozen_at (hr : r.Legal P S) (hi : i < J) (x : S) (u l : ℕ) :
    P.frozen S J i r u l (P.phase.key S u l x) = r.gates P u l x.val := by
  let k := P.phase.key S u l x
  have hm := (pick_spec k).1
  have hn := (pick_spec k).2
  change P.phase.name u l (pickKey k) = P.phase.name u l x.val at hn
  change P.frozen S J i r u l k = _
  simp only [frozen,hi,true_and,Record.gates,hr.trials _ _ _ hm _ x.property hn,
    hr.cover hm x.property hn]

theorem renamed_at (hr : (R a).Legal P S) (z : P.Item S L) (hi : z.val.1.i < J) :
    ((R a).flat P z.val.1).Renamed (((P.task J S L R).row z).earlier J a) := by
  refine ⟨rfl,?_,?_⟩
  · exact (ite_eq_left hi).symm
  intro u l j
  exact (frozen_at hr hi (z.good.path.site j) u l).symm

theorem carry_at (hr : (R a).Legal P S) (z : P.Item S L)
    (hh : (R a).Holds P z.val J) :
    ((P.task J S L R).row z).carried J (fun i => budget i) a := by
  have hi : ((P.task J S L R).row z).height < J := hh.later
  rw [Track.carried,ite_eq_left hi]
  exact (renamed_at hr z hi).held hh

theorem admitted_at [Fintype α] {ν : Law α}
    (hr : ∀ a, 0 < ν.mass a → (R a).Legal P S)
    (hn : ∀ a, 0 < ν.mass a → ∀ z : P.Item S L, J ≤ z.val.1.i →
      ((P.task J S L R).row z).carried J (fun i => budget i) a)
    (ho : ∀ a, 0 < ν.mass a → ∀ z : P.Item S L, z.val.1.i < J → (R a).Holds P z.val J) :
    (P.task J S L R).admitted ν := by
  intro a ha z
  rcases le_or_gt J z.val.1.i with hi|hi
  · exact hn _ ha z hi
  exact carry_at (hr _ ha) z (ho _ ha z hi)

theorem Record.Holds.margin {z : Ticket} (h : r.Holds P z t)
    (v : Scale (epoch P.B z.1.i) z.1.i z.1.n (budget z.1.i)) :
    (budget z.1.i : ℝ)/(4096*z.1.i) <
      ((errors (Record.row (r.bandWord P z.1.i t) z.1) (Ticket.target z)).card:ℝ) := by
  have hm := Epoch.Held.margin h v
  rw [r.output_at P z.1 (v.epoch.trans h.later.le)] at hm
  exact hm

end World
end
end Erdos1183
