import Erdos1183.CleanLidDivide
import Erdos1183.CleanLidFiles

/-!
The remote invariant at a cutoff. Its only stochastic contents are
the pre-remote literal counts, the witness exposures and the cap
exposures. A single old observation suffices for its transfer.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Near.Remote Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S T L : Finset ℕ} {J n D C t A i : ℕ}
    {R Q : Record} {r : Ray}

structure Due (P : World) (C t A : ℕ) : Prop where
  dyadic : root A = A
  large : P.B < 2*A
  ready : begins P.B A ≤ t
  live : t ≤ 2^(C*A)

theorem Due.of_band (hi : P.B < i) (hl : begins P.B (root i) ≤ t) (ht : t ≤ 2^(C*root i)) :
    Due P C t (root i) := ⟨root_eq _,hi.trans (root_high _),hl,ht⟩

theorem Due.prior (h : Due P C t A) : previous P.B A < t :=
  (next_growth (Nat.zero_lt_of_lt (show P.B < previous P.B A from epoch_gt ..))).trans_le h.ready

theorem Due.minimal (_h : Due P C t A) : 2*A ≤ previous P.B A := by
  have := wide P A
  omega

structure Patrol (P : World) (S : Finset ℕ) (C t : ℕ) (R : Record) : Prop where
  witnesses : ∀ r : Ray, r.Fits P S → r.Deficient P → t ≤ 2^(C*root r.i) → R.Intact P r t
  files : ∀ A, Due P C t A → Filed P S A (previous P.B A) R
  caps : ∀ A, Due P C t A → ∀ r : Ray, r.Full P S → A ≤ r.i → r.i < 2*A →
    R.Secured P r (begins P.B A) t

namespace Patrol

theorem initial (P : World) (S : Finset ℕ) (C : ℕ) (R : Record) :
    Patrol P S C (P.B+1) R := by
  have hh (A : ℕ) (ha : Due P C (P.B+1) A) : False :=
    (show P.B < previous P.B A from epoch_gt ..).not_ge (Nat.le_of_lt_succ ha.prior)
  exact ⟨fun _ _ _ _ => Erosion.empty (sign_gt ..),
    fun A h => (hh A h).elim,fun A h => (hh A h).elim⟩

theorem subset (h : Patrol P S C t R) (ht : T ⊆ S) : Patrol P T C t R :=
  ⟨fun r hr => h.witnesses r (hr.expand ht),fun _ ha => (h.files _ ha).subset ht,
    fun _ ha r hr => h.caps _ ha r ⟨hr.toFits.expand ht,hr.exactLen⟩⟩

theorem transfer (h : Patrol P S C t R) (hd : OldSigns P D t)
    (he : Record.view S (R.before D t) = Record.view S (Q.before D t)) :
    Patrol P S C t Q := by
  have hs (A : ℕ) (ha : Due P C t A) :=
    hd (previous P.B A) (previous_epoch ..) ha.ready
  constructor
  · intro r hr hf ht
    refine (h.witnesses r hr hf ht).earlier (A := D) le_rfl ?_
    exact fun j hj => Record.view_iff.mp he.symm _
      (hr.legal j ((mem_range.mp (hf.picked_sites.sub hj)).le.trans hr.bound))
  · exact fun A ha => (h.files A ha).transfer ha.minimal (hs A ha) ha.ready he
  intro A ha r hr hl hu
  have hb := (assign_mono ((epoch_le hr.active).trans (hu.le.trans ha.minimal))).trans (hs A ha)
  exact (h.caps _ ha r hr hl hu).earlier hb ha.ready le_rfl
    (fun j => Record.view_iff.mp he.symm _ (hr.toFits.covers j))

theorem sign_step (h : Patrol P S C t R) (hd : OldSigns P D t)
    (hi : D ≤ i) (z : P.Signs S i → Bool) :
    Patrol P S C t (P.addSign S i R z) :=
  h.transfer hd (congrArg (Record.view S) (addSign_before hi).symm)

theorem witness (h : Patrol P S C t R)
    (hr : r.Fits P S) (hf : r.Deficient P) (ht : t ≤ 2^(C*root r.i)) :
    R.Intact P r t := h.witnesses _ hr hf ht

theorem secured (h : Patrol P S C t R) (hr : r.Full P S)
    (hl : begins P.B (root r.i) ≤ t) (ht : t ≤ 2^(C*root r.i)) :
    R.Secured P r (begins P.B (root r.i)) t :=
  h.caps _ (Due.of_band hr.active hl ht) _ hr (root_low hr.toFits.ipos) (root_high _)

end Patrol
end
end Erdos1183.World.Lid
