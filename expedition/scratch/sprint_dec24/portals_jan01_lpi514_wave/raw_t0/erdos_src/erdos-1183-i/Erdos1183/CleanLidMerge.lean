import Erdos1183.CleanLidPatrol

/-!
Merge old assignment zones at the close of an epoch. Witnesses
only become relevant once their sign has appeared, at which
point all their padded sites lie in a single old zone.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Near.Remote Growth Growth.Time Word
open scoped Classical
noncomputable section

variable {P : World} {S T : Finset ℕ} {J C A U i : ℕ} {R Q : Record} {r : Ray}

theorem earlier_of_lt (hj : epoch P.B J = J)
    (hu : epoch P.B U = U) (hh : U < nextEpoch J) : U ≤ J := by
  by_contra! ht
  have he := epoch_range (hj.le.trans ht.le) (hh.trans_eq (congrArg nextEpoch hj.symm))
  exact ht.ne (hj.symm.trans (he.symm.trans hu))

theorem around_more (hu : U ≤ J) (x : ℕ) :
    P.around S (slab U) {x} ⊆ P.around S (slab J) {x} := by
  intro y hy
  obtain ⟨hy,z,hz,he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,z,hz,coarsen (slab_mono hu) he⟩

theorem signed_sites (hr : r.Fits P S) (hi : sign P.B r.i ≤ J)
    (ht : P.around S (slab J) {r.point 0} ⊆ T) :
    r.Fits P T := by
  have hu := (sign_gt ..).trans_le hi
  have hs := (assigned_here ..).trans_le (assign_mono hi)
  refine {hr with legal := ?_}
  intro j hj
  have he : P.zone (border r.i) (r.point j) = P.zone (border r.i) (r.point 0) :=
    Layout.key_eq.mpr (Layout.Agree.of_quot
      ((hr.localize j hj).trans (hr.localize 0 (Nat.zero_le _)).symm) hr.top)
  exact ht (mem_filter.mpr ⟨hr.legal _ hj,_,mem_singleton_self _,
    coarsen (P.inside _ hu _ hs) he⟩)

namespace Patrol

theorem same (h : Patrol P S C (nextEpoch J) R)
    (he : Record.view S R = Record.view S Q) : Patrol P S C (nextEpoch J) Q :=
  h.transfer (oldSigns_succ P J) (Record.view_iff.mpr fun x hx =>
    Record.Same.restrict_before (Record.view_iff.mp he x hx) _ _)

theorem merge (hj : epoch P.B J = J)
    (hh : ∀ x ∈ S, ∃ T, P.around S (slab J) {x} ⊆ T ∧ Patrol P T C (nextEpoch J) R) :
    Patrol P S C (nextEpoch J) R := by
  have hu {A} (ha : Due P C (nextEpoch J) A) :=
    earlier_of_lt hj (previous_epoch ..) ha.prior
  constructor
  · intro r hr hd ht
    rcases lt_or_ge (sign P.B r.i) (nextEpoch J) with hs|hs
    · obtain ⟨T,hs',hw⟩ := hh _ (hr.legal 0 (Nat.zero_le _))
      exact hw.witness (signed_sites hr (earlier_of_lt hj (epoch_sign ..) hs) hs') hd ht
    exact Erosion.empty hs
  · intro A ha
    refine filed_merge ha.minimal ?_
    intro x hx
    obtain ⟨T,hs,hw⟩ := hh x hx
    exact ⟨T,Subset.trans (around_more (hu ha) x) hs,hw.files _ ha⟩
  intro A ha r hr hl hi
  obtain ⟨T,hs,hw⟩ := hh _ (hr.legal 0 (Nat.zero_le _))
  have hf := signed_sites hr.toFits ((P.ahead _ hr.active).trans
    ((epoch_le hr.active).trans (hi.le.trans (ha.minimal.trans (hu ha))))) hs
  exact hw.caps _ ha _ ⟨hf,hr.exactLen⟩ hl hi

end Patrol
end
end Erdos1183.World.Lid
