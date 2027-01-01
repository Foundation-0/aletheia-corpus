import Erdos1183.CleanLidDay
import Erdos1183.CleanLidBands

/-!
Complete deterministic conclusion of a successful opening and
ordinary sweep. The new group count bound can be imposed by
trimming at the end of the sweep.
-/
namespace Erdos1183.World.Lid.Setup
open Finset Law Near Near.Schedule Near.Remote Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S : Finset ℕ} {J n C : ℕ}
    {G Ω : Type*} [Fintype G] [DecidableEq G] [Fintype Ω]
    {v : Setup P S (bands P J) J n G} {R : Ω → Record} {μ : Law Ω}
    {hf : Funded P} {ρ : Law (Ω × v.Draws)}
    {w : (P.task J S (bands P J) (v.next R)).Space}

namespace Passed
variable (h : v.Passed ((v.built R).kernel hf) R μ ρ) (hs : v.Scheduled C)
include h hs

theorem guards (hw : 0 < ρ.mass w.1)
    (ho : Guards P S C (assign J) J (R w.1.1))
    (hq : ∀ z : P.Item S (bands P J),
      (P.ink J S (bands P J) (v.next R) w).Holds P z.val (nextEpoch J))
    (hc : ∀ A, Newly P C J A → Counted P S A J (P.ink J S (bands P J) (v.next R) w)) :
    Guards P S C (assign J) (nextEpoch J) (P.ink J S (bands P J) (v.next R) w) := by
  have he := (ink_prior (A := assign J) (w := w) le_rfl).trans
    (v.write_before (R w.1.1) w.1.2 le_rfl)
  have hg : Seals P S (assign J) (v.next R w.1) := ho.seals.opening v w.1.2
  have ht : Ongoing P S C J (v.next R w.1) :=
    h.ongoing hs hw (ho.past.current v.batch.fixed)
  exact ⟨ink_legal (v.legal _ _ ho.legal),ho.quiet,
    hg.ink (w := w) v.batch.fixed,
    ho.past.advance v.batch.fixed he
      ((ht.ink (w := w)).finish_bands v.batch.fixed hq hc)⟩

theorem finish {η : Law (P.task J S (bands P J) (v.next R)).Space}
    (hd : (P.task J S (bands P J) (v.next R)).done ρ η)
    (ho : ∀ a, 0 < μ.mass a → Guards P S C (assign J) J (R a))
    (hw : 0 < η.mass w)
    (hc : ∀ A, Newly P C J A → Counted P S A J (P.ink J S (bands P J) (v.next R) w)) :
    Guards P S C (assign J) (nextEpoch J) (P.ink J S (bands P J) (v.next R) w) ∧
    ∀ z : P.Item S (bands P J), (P.ink J S (bands P J) (v.next R) w).Holds P z.val (nextEpoch J) := by
  obtain ⟨ha,_,hq⟩ := v.batch.preserve hd
    (fun _ hx => h.legal (fun a ht => (ho a ht).legal) hx) w hw
  have he := Plane.Kernel.Success.support h (x := w.1.1) (y := w.1.2) ha
  exact ⟨h.guards hs ha (ho _ he.1) hq hc,hq⟩

end Passed
end
end Erdos1183.World.Lid.Setup
