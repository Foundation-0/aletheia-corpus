import Erdos1183.WorldPrepare
import Erdos1183.WorldInspection
import Erdos1183.WorldRoll

/-! A local transition on a single physical region. The opening
selection is performed once. Its law is then used for all old
cutoffs and for the trial sweep. -/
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
open Near.Remote
open scoped Lid.Setup
namespace Stage
variable {G : Type} [Fintype G] [DecidableEq G]
variable {v : Lid.Setup P S (bands P (P.day n)) (P.day n) n G}
    (w : P.Stage S C n (P.beginSign (n+1)) (n+1)) (h : P.Conditions C)
    (hs : v.Scheduled C)
include h hs

theorem begin :
    ∃ ρ, v.Passed ((v.built w.read).kernel h.funded) w.read w.law ρ := by
  obtain ⟨e,he⟩ := v.batch.readyAt (high_bands P _)
  obtain ⟨m⟩ := w.ledger e (Nat.lt_succ_iff.mpr he.before)
  exact v.start (β := Record.View) (Ξ := m.ext) (Y := m.old) (ι := m.addr)
    _ h.funded.early hs.indexed (fun _ r hr _ =>
      m.reports v.batch (v.batch.initial_coverage he) (Fees.total_nn ..)
        ((h.soft _ (P.day_pos e)).2.light he.early) r hr)

variable {ρ : Law (w.sample × v.Draws)}
  (hp : v.Passed ((v.built w.read).kernel h.funded) w.read w.law ρ)
include hp

theorem advance :
    P.Ledger S (n+1) (P.beginSign (n+1)) (P.day n) (P.day (n+1)) (v.next w.read) ρ :=
  w.ledger.opening h.soft hp (fun e _ =>
    hs.division w.read w.law h.funded (oldSigns_day P e))

theorem close (hc : P.Inspection C) (ht : slab (P.day n) ≤ P.top)
    (hr : P.phase.Region S (slab (P.day n))) : Nonempty (P.State S C (n+1)) := by
  have hl := fun a ha => (w.guards a ha).legal
  have hl' := fun a ha => hp.legal hl (a := a) ha
  have hm := w.advance h hs hp
  obtain ⟨η,he⟩ := v.batch.pass_day (high_bands P _) h.soft h.fees hl'
    (hp.admitted hl w.holds) hm
  have hk := hc _ _ ht hr _ _ η (fun a ha => (v.batch.preserve he hl' a ha).2.1)
    (hm.sweep h.soft v.batch he)
  refine ⟨_,_,η.cond hk.pos,hm.trim h.soft v.batch he hk,?_,?_,?_⟩
  · intro a ha
    exact (hp.finish hs he w.guards (hk.live ha).1 (hk.live ha).2).1
  · intro a ha
    exact Carry.retain (v.batch.preserve he hl' _ (hk.live ha).1).2.2
  intro a ha
  obtain ⟨hw,_,hz⟩ := v.batch.preserve he hl' a (hk.live ha).1
  have hf := Plane.Kernel.Success.support hp (x := a.1.1) (y := a.1.2) hw
  exact (w.issued _ hf.1).advance ((ink_prior (w := a) le_rfl).trans
    (v.write_before (w.read a.1.1) a.1.2 le_rfl)) hz

end Stage
end World
end
end Erdos1183
