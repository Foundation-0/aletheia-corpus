import Erdos1183.CleanLidLimit

/-!
Deterministic cap and witness exclusions at the actual final
word. The sole exception is a later supermask at some actual
row site, with an arbitrarily large exponential lower threshold.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Near.Remote Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S : Finset ℕ} {C J t k i a : ℕ} {r : Ray} {R : Record} {c : Cut}

def LateSite (P : World) (k t i x : ℕ) (R : Record) :=
  ∃ u, epoch P.B u = u ∧ 2^(k*i) ≤ u ∧ u < t ∧ R.super u x = true

def Touched (P : World) (k t : ℕ) (r : Ray) (R : Record) :=
  ∃ j < r.n, LateSite P k t r.i (r.point j) R

theorem before_begins (P : World) (i : ℕ) : i < begins P.B (root i) := by
  have hh := root_high i
  have hw := wide P (root i)
  unfold begins nextEpoch
  omega

namespace Guards
variable (h : Guards P S C (assign J) (nextEpoch J) R)
    (hv : Available P.B C) (hj : epoch P.B J = J) (hk : 2*k+1 ≤ C)
include h hv hj hk

theorem observe (hr : r.Fits P S) (hn : ¬ Touched P k (nextEpoch J) r R) :
    ∃ t, Patrol P S C t R ∧ t ≤ 2^(C*root r.i) ∧
      (t = nextEpoch J ∨ begins P.B (root r.i) ≤ t) ∧
      ∀ j < r.n, R.output P J (r.point j) = R.shift P (assign J) t (r.point j) := by
  rcases le_or_gt (nextEpoch J) (2^(C*root r.i)) with ht|ht
  · exact ⟨_,h.past.current (next_fixed hj),ht,Or.inl rfl,fun _ _ => rfl⟩
  have hp : 0 < C := by omega
  have hu := lastTime_high hv hr.active hp
  have he := lastTime_epoch P C r.i
  refine ⟨_,h.past _ he (hu.trans ht.le),hu,Or.inr (lastTime_begins hv hr.active hp),?_⟩
  intro j hja
  exact Record.shift_unchanged he (hu.trans ht.le) (fun u he' hl ht' =>
    Bool.eq_false_iff.mpr (fun hm => hn ⟨j,hja,u,he',(lastTime_low _ _ hk).trans hl,ht',hm⟩))

theorem cap (hr : r.Full P S) (hi : r.i < nextEpoch J)
    (ho : ∀ z : P.Item S (bands P J), R.Holds P z.val (nextEpoch J))
    (ha : a ≤ r.n) (b : Bool)
    (he : ∀ j < r.n, R.output P J (r.point j) = (b ^^ decide (a ≤ j))) :
    Touched P k (nextEpoch J) r R := by
  by_contra hn
  obtain ⟨t,hp,ht,hu,hq⟩ := h.observe hv hj hk hr.toFits hn
  have hg := assign_mono (earlier_of_lt hj (epoch_idem ..)
    ((epoch_le hr.active).trans_lt hi))
  have hx (j : ℕ) (hj : j < r.n) : R.shift P (assign J) t (r.point j) =
      (b ^^ decide (a ≤ j)) := (hq _ hj).symm.trans (he _ hj)
  rcases le_or_gt (begins P.B (root r.i)) t with hl|hl
  · exact (hp.secured hr hl ht).excludes (begins_epoch ..) hl h.legal hr.toFits hg ha b hx
  have ht' := hu.resolve_right hl.not_ge
  subst t
  obtain ⟨c,hc,hf⟩ := Record.one_cut h.legal hr.toFits hg ha b hx
  have hm := mem_bands.mpr ⟨hi,hr.active,hl.le⟩
  have hh : R.Holds P (r,c) (nextEpoch J) := ho ⟨(r,c),mem_closed.mpr ⟨hm,hr,hc⟩⟩
  exact hh.no_cut hr hf

theorem deficient (hr : r.Fits P S) (hd : r.Deficient P)
    (hi : r.i < assign J) (hc : c ∈ cuts r.n)
    (he : ∀ j < r.n, R.output P J (r.point j) = cutBit c j) :
    Touched P k (nextEpoch J) r R := by
  by_contra hn
  obtain ⟨t,hp,ht,hu,hq⟩ := h.observe hv hj hk hr hn
  have hs : sign P.B r.i ≤ t := by
    rcases hu with rfl|hu
    · exact (sign_cut hj hi).trans (Nat.le_add_right ..)
    exact (P.ahead _ hr.active).trans ((epoch_le hr.active).trans
      ((before_begins ..).le.trans hu))
  exact hp.deficient h.seals h.legal hr hd ht hs hi hc
    (fun _ h' => (hq _ h').symm.trans (he _ h'))

end Guards
end
end Erdos1183.World.Lid
