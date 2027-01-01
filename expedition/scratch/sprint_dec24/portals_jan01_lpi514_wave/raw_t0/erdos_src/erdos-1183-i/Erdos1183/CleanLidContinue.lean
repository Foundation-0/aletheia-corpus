import Erdos1183.CleanLidLaunch
import Erdos1183.CleanLidOngoing

/-!
The entire older invariant propagates at any successful physical
opening with the canonical inventory. Reclosing the invariant at
the next epoch needs only the new anchored counts and the final
ordinary margins for the newly filed groups.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Near.Remote Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J n C A : ℕ} {G Ω : Type*}

theorem Newly.early (h : Newly P C J A) {i : ℕ} (hu : i < 2*A) : i < J :=
  hu.trans_le (h.1.minimal.trans_eq h.2)

theorem Newly.near (h : Newly P C J A) (hw : Calendar P.B C)
    {i : ℕ} (hl : A ≤ i) : nextEpoch J ≤ horizon i := by
  have he := (hw.before h.1.large).trans (horizon_increasing hl)
  rw [begins,h.2] at he
  exact he

theorem Ongoing.finish {Q : Record} (h : Ongoing P S C J Q)
    (hj : epoch P.B J = J) (hw : Calendar P.B C)
    (hl : ∀ i, P.B < i → i < J → nextEpoch J ≤ horizon i → i ∈ L)
    (ho : ∀ z : P.Item S L, Q.Holds P z.val (nextEpoch J))
    (hc : ∀ A, Newly P C J A → Counted P S A J Q) :
    Patrol P S C (nextEpoch J) Q := by
  refine h.close hj (fun A ha => file (hc A ha) ?_)
  intro r hr hi hu c hh
  have hm := hl _ hr.active (ha.early hu) (ha.near hw hi)
  exact ho ⟨(r,c),mem_closed.mpr ⟨hm,hr,hh⟩⟩

namespace Setup
variable [Fintype G] [DecidableEq G] [Fintype Ω]
    {v : Setup P S L J n G} {R : Ω → Record} {μ : Law Ω}
    {hf : Funded P} {ρ : Law (Ω × v.Draws)} {a : Ω × v.Draws}

theorem Passed.ongoing (h : v.Passed ((v.built R).kernel hf) R μ ρ)
    (hs : v.Scheduled C) (ha : 0 < ρ.mass a)
    (ho : Patrol P S C J (R a.1)) : Ongoing P S C J (v.next R a) := by
  constructor
  · exact fun _ hr hd ht => h.intact ha hs.timed hr hd
      (fun hl => hs.late hr.active hl ht) (ho.witness hr hd ht)
  · intro A he
    exact (ho.files A he).transfer he.minimal (assign_mono he.prior.le) he.ready
      (congrArg (Record.view S) (v.write_before (R a.1) a.2 le_rfl).symm)
  intro A he r hr hi hu
  obtain ⟨g,rfl⟩ := hs.complete A he
  have hw := ho.files _ he
  refine h.secured ha hs.timed hr.toFits he.ready g hu ?_ (ho.caps _ he _ hr hi hu)
  exact fun c hc => v.built_covers R g hr hi hu hc (hw.quoted r hr hi hu c hc).2 hw.count

end Setup
end
end Erdos1183.World.Lid
