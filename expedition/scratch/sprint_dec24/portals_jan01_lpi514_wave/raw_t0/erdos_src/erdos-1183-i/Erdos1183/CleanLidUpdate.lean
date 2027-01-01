import Erdos1183.CleanLidAdvance
import Erdos1183.CleanLidGroups

/-!
Update the physical protection inequalities by one opening.
The witness uses the independent thinning while within range,
and its own dyadic group at all later epochs.
-/
namespace Erdos1183.World.Lid.Setup
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J n U : ℕ} {G Ω : Type*}
    [Fintype G] [DecidableEq G] [Fintype Ω]
    {v : Setup P S L J n G} {R : Ω → Record} {μ : Law Ω}
    {s : v.Shelf Ω} {hf : Funded P} {ρ : Law (Ω × v.Draws)}
    {a : Ω × v.Draws} {r : Ray}

namespace Passed
variable (h : v.Passed (s.kernel hf) R μ ρ) (ha : 0 < ρ.mass a)
    (hn : first P.B n = J)
include h ha hn

theorem intact (hr : r.Fits P S) (hd : r.Deficient P)
    (hl : horizon r.i < J → ∃ g, v.groups.band g ≤ r.i ∧ r.i < 2*v.groups.band g)
    (ho : (R a.1).Intact P r J) :
    (v.next R a).Intact P r (nextEpoch J) := by
  apply Lid.Erosion.step ho hn (fun _ _ ht _ _ => v.old _ _ ht.ne)
  intro hs
  rcases le_or_gt J (horizon r.i) with ht|ht
  · have hh : Live P J r.i :=
      ⟨hr.active,(assigned_here ..).trans_le (assign_mono hs),ht⟩
    refine (h.early ha hh hr hd).trans ?_
    exact le_mul_of_one_le_left (Remote.quota_nn
      (by unfold Remote.witnessBudget; positivity) _) (by norm_num)
  obtain ⟨g,hi,hu⟩ := hl ht
  exact h.witness ha g hi hu hr hd

theorem secured (hr : r.Fits P S) (ht : U ≤ J)
    (g : G) (hu : r.i < 2*v.groups.band g)
    (hc : ∀ c ∈ cuts r.n, s.Covers a.1 g hr ((R a.1).amount P r c U))
    (ho : (R a.1).Secured P r U J) :
    (v.next R a).Secured P r U (nextEpoch J) := by
  intro c he
  have hw : (v.next R a).amount P r c U = (R a.1).amount P r c U :=
    v.write_amount _ _ ht _ _
  rw [hw]
  have hh := ho c he
  exact ⟨hh.1,hh.2.step hn (fun _ _ ht _ _ => v.old _ _ ht.ne)
    (fun _ => h.cap ha g hu hr (hc c he))⟩

end Passed
end
end Erdos1183.World.Lid.Setup
