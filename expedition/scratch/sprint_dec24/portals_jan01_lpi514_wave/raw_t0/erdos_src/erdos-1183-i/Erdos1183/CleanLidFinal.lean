import Erdos1183.CleanLidSeals

/-!
Physical deterministic exclusions. Either the final ordinary
margin or the filed cap excludes each single-change word.
Before the first correction at a later cutoff, the final sign
prefix can already be used at every site.
-/
namespace Erdos1183.World
open Finset Law Near Near.Schedule Near.Remote Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J C g t u a x : ℕ} {R : Record} {r : Ray}
    {c : Cut}

theorem Record.Holds.no_cut (h : R.Holds P (r,c) t) (hr : r.Full P S)
    (he : ∀ j < r.n, R.bandWord P r.i t (r.point j) = cutBit c j) : False := by
  obtain ⟨j,hj⟩ := card_pos.mp (h.quoted hr).1
  exact (mem_errors.mp hj) (he j j.isLt)

theorem Record.shift_unchanged (hg : epoch P.B u = u) (ht : u ≤ t)
    (hs : ∀ J, epoch P.B J = J → u ≤ J → J < t → R.super J x = false) :
    R.shift P g t x = R.shift P g u x := by
  have hp : P.B < u := hg ▸ epoch_gt P.B u
  have he (j : ℕ) (hj : j ∈ Ico u t) : R.edit P j x = false := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hj
    have hm := (epoch_le (hp.trans_le hl)).trans_lt hu
    have hv := hs _ (epoch_idem ..) (hg.ge.trans (epoch_mono _ hl)) hm
    exact Bool.eq_false_iff.mpr fun h => Bool.false_ne_true (hv.symm.trans (R.mask_super h))
  have hh : blend (Ico u t) (fun j => R.edit P j x) = false := by
    rw [blend_congr (g := fun _ => false) he]
    simp [blend]
  rw [Record.shift,Record.shift,blend_split hp ht,hh,Bool.xor_false]

namespace Lid.Patrol

theorem full (h : Patrol P S C t R) (hc : Calendar P.B C)
    (hw : R.Legal P S) (hr : r.Full P S) (ht : t ≤ 2^(C*root r.i))
    (ho : t ≤ horizon r.i → ∀ c ∈ cuts r.n, R.Holds P (r,c) t)
    (hg : assign (epoch P.B r.i) ≤ g) (ha : a ≤ r.n) (b : Bool)
    (he : ∀ j < r.n, R.shift P g t (r.point j) = (b ^^ decide (a ≤ j))) : False := by
  rcases le_or_gt (begins P.B (root r.i)) t with hl|hl
  · exact (h.secured hr hl ht).excludes (begins_epoch ..) hl hw hr.toFits hg ha b he
  obtain ⟨c,hc',hf⟩ := Record.one_cut hw hr.toFits hg ha b he
  exact (ho (hl.le.trans (hc.begins_safe hr.active)) c hc').no_cut hr hf

theorem deficient (h : Patrol P S C t R) (hs : Seals P S g R)
    (hw : R.Legal P S) (hr : r.Fits P S) (hd : r.Deficient P)
    (ht : t ≤ 2^(C*root r.i)) (hu : sign P.B r.i ≤ t) (hg : r.i < g)
    (hc : c ∈ cuts r.n)
    (he : ∀ j < r.n, R.shift P g t (r.point j) = cutBit c j) : False :=
  (hs _ hr hd hg).excludes hw hr hd (h.witness hr hd ht) hu hg hc he

end Lid.Patrol
end
end Erdos1183.World
