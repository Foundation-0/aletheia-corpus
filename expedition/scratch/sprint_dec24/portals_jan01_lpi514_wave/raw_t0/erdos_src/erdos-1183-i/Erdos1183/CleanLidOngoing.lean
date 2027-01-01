import Erdos1183.CleanLidMerge

/-!
At the end of opening all older groups and witnesses are protected
up to the next epoch. The ordinary trials propagate those guarantees
without reading any fresh counts. The only further data needed at
close are the newly filed groups whose archive time is this epoch.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Near.Remote Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J C A : ℕ} {R : Record}

theorem Due.parent (h : Due P C (nextEpoch J) A) (hj : epoch P.B J = J) :
    previous P.B A = J ∨ Due P C J A := by
  rcases (earlier_of_lt hj (previous_epoch ..) h.prior).eq_or_lt with he|ht
  · exact .inl he
  right
  exact ⟨h.dyadic,h.large,le_of_not_gt fun he =>
    ht.not_ge (earlier_of_lt (previous_epoch ..) hj he),
    (Nat.le_add_right J _).trans h.live⟩

structure Ongoing (P : World) (S : Finset ℕ) (C J : ℕ) (R : Record) : Prop where
  witnesses : ∀ r : Ray, r.Fits P S → r.Deficient P → J ≤ 2^(C*root r.i) →
    R.Intact P r (nextEpoch J)
  files : ∀ A, Due P C J A → Filed P S A (previous P.B A) R
  caps : ∀ A, Due P C J A → ∀ r : Ray, r.Full P S → A ≤ r.i → r.i < 2*A →
    R.Secured P r (begins P.B A) (nextEpoch J)

def Newly (P : World) (C J A : ℕ) :=
  Due P C (nextEpoch J) A ∧ previous P.B A = J

theorem Ongoing.close (h : Ongoing P S C J R) (hj : epoch P.B J = J)
    (hn : ∀ A, Newly P C J A → Filed P S A J R) :
    Patrol P S C (nextEpoch J) R := by
  constructor
  · exact fun _ hr hd ht => h.witnesses _ hr hd ((Nat.le_add_right J _).trans ht)
  · intro A ha
    rcases ha.parent hj with he|ha'
    · rw [he]
      exact hn A ⟨ha,he⟩
    exact h.files _ ha'
  intro A ha r hr hl hu
  rcases ha.parent hj with he|ha'
  · unfold begins
    rw [he]
    exact (hn A ⟨ha,he⟩).start hr hl hu
  exact h.caps _ ha' _ hr hl hu

variable {Ω : Type*} [Fintype Ω] {F : Ω → Record} {w : (P.task J S L F).Space}

theorem Ongoing.ink (h : Ongoing P S C J (F w.1)) :
    Ongoing P S C J (P.ink J S L F w) := by
  have he := ink_prior (A := assign J) (w := w) le_rfl
  constructor
  · exact fun _ hr hd ht => Erosion.transfer (h.witnesses _ hr hd ht)
      (fun _ _ _ _ _ => rfl)
  · intro A ha
    exact (h.files _ ha).transfer ha.minimal (assign_mono ha.prior.le) ha.ready
      (congrArg (Record.view S) he.symm)
  intro A ha r hr hl hu
  have ht := (epoch_le hr.active).trans (hu.le.trans (ha.minimal.trans ha.prior.le))
  exact (h.caps _ ha _ hr hl hu).transfer
    (fun j => Record.Same.earlier (congrArg (fun a : Record => a.site (r.point j)) he)
      P (assign_mono ht) ha.ready) (fun _ _ _ _ _ => rfl)

end
end Erdos1183.World.Lid
