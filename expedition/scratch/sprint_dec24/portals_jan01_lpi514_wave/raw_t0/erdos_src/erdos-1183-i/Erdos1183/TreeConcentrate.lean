import Erdos1183.TreeUnlinked
import Erdos1183.TreeEvidence

/-! A distant incoming row forces a one-band saving on a dominant
source. In its absence, the retained weights concentrate and the
interval argument has constant loss. -/

namespace Erdos1183.Tree.Compare
open Finset Terminal Terminal.Giant Terminal.Run Remote Incoming Growth Growth.Design Word
open scoped Classical BigOperators
noncomputable section

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {Q : Node α} {wt : α → ℕ} {P : Recipe}
    {a m e M Z q A h g j k s : ℕ} {v : Kit a}
    {T : v.book.Ready m e M Z} {H : P.Valid}

namespace Evidence
variable (E : Evidence H Q wt T.frame A)
include E

theorem dispersed (u : ShortShare Q wt P.Q h P.b g j s k)
    (hh : h ≤ P.F) (hr : 2^(bits g j+2) ≤ P.F)
    (hu : Reach e M) (hz : Reach e Z) (hc : Clear (global v m e) Q wt q)
    (hn : ¬ ShortShare.Clustered Q wt P.Q h P.b s (diameter P)) :
    Q.score ≤ Q.length wt := by
  obtain ⟨z,hz',D,hpos,hs,_,hv,hD⟩ := u.toBatch.dominant u.many
  obtain ⟨I,hi⟩ := (mem_book.mp (mem_filter.mp hz').1).2
  have hb := E.contains hpos hs (mem_members.mp hi).2
  have hW (K : Finset ↥D.live) (hK : K ∈ D.family) :
      High D.incoming (2^Nat.log 2 z.1) (2*P.b) K := by
    obtain ⟨d,hd,rfl',hR⟩ := D.visible hK
    rw [rfl'] at hR
    exact ⟨_,(band_log hpos).1,(band_log hpos).2,hR⟩
  have hsize := hv.trans (narrow E.items E.node.symm hh)
  have hmany : Q.copies ≤ P.F*D.family.card := by
    rw [Q.copy_count]
    exact hD.trans (Nat.mul_le_mul_right _ hr)
  have hm : P.F^200 ≤ M := by exact_mod_cast E.geometry.frame
  have hclear := unlinked T hc hm hu D H E.node.symm E.pos E.shifts hsize
    (D.count ▸ hmany) (E.interim u hh hr)
  have hw : weight (Q.subwt wt) univ < P.N := E.norm.symm ▸ Nat.lt_succ_self _
  obtain ⟨y,d,hd,hy,hfar⟩ := distant_row H u hn (Q.base+weight (Q.carrywt wt) D.C)
  obtain ⟨C⟩ := partner H hb E.gap hw hsize (lower_in D)
    (fun _ ha => bases_support (Subset.refl (Q.places wt)) ha) hclear hd hy hfar
  have hsave := C.saving H E.geometry hb ((E.inputs _ hb).restrict D.valid) (E.cross _ hb)
    (reserve_ready T H hm hu hz) ((bases_card Q wt).trans E.shifts) hW
  rw [Node.score,Q.active_count,← E.node]
  exact (Nat.mul_le_mul_right _ hmany).trans (by rw [mul_assoc];exact hsave)

theorem stop (u : ShortShare Q wt P.Q h P.b g j s k)
    (hh : h ≤ P.F) (hr : 2^(bits g j+2) ≤ P.F)
    (hu : Reach e M) (hz : Reach e Z) (hc : Clear (global v m e) Q wt q) :
    Q.score ≤ 8*P.coefficient*Q.length wt := by
  by_cases hn : ShortShare.Clustered Q wt P.Q h P.b s (diameter P)
  · exact u.final_bound E.reversal (E.budget H.unit) hn
  · exact (E.dispersed u hh hr hu hz hc hn).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.succ_pos _)))

end Evidence
end
end Erdos1183.Tree.Compare
