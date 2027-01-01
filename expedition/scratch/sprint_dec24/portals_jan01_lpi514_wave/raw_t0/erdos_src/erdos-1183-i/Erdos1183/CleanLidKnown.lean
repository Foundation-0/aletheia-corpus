import Erdos1183.CleanLidOutput
import Erdos1183.WorldPrepare

/-!
At the current day, the older holdings only need to cover rows
present in the next ordinary batch. Every other row has already
passed its first remote epoch and uses its permanent archived cap.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Near.Remote Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S : Finset ℕ} {C J n k a : ℕ} {r : Ray} {R : Record} {c : Cut}

theorem Guards.cap_of_carry (h : Guards P S C (assign J) (nextEpoch J) R)
    (hv : Available P.B C) (hj : epoch P.B J = J) (hk : 2*k+1 ≤ C)
    (hr : r.Full P S) (hi : r.i < nextEpoch J)
    (ho : Carry P S (nextEpoch J) R)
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
  have hl' : nextEpoch (nextEpoch J) ≤ begins P.B (root r.i) :=
    le_of_not_gt fun hh => hl.not_ge (earlier_of_lt (next_fixed hj) (begins_epoch ..) hh)
  obtain ⟨c,hc,hf⟩ := Record.one_cut h.legal hr.toFits hg ha b hx
  have hm := mem_bands.mpr ⟨hi.trans_le (Nat.le_add_right _ _),hr.active,hl'⟩
  have hh : R.Holds P (r,c) (nextEpoch J) := ho ⟨(r,c),mem_closed.mpr ⟨hm,hr,hc⟩⟩ hi
  exact hh.no_cut hr hf

namespace Endpoint
variable (w : P.State S C (n+1)) {x : w.sample} (hx : 0 < w.law.mass x)
    (hv : Available P.B C) (hk : 2*k+1 ≤ C)
include hx hv hk

theorem cap (hr : r.Full P S) (hi : r.i < P.day (n+1)) (ha : a ≤ r.n) (b : Bool)
    (he : ∀ j < r.n, (w.read x).output P (P.day n) (r.point j) = (b ^^ decide (a ≤ j))) :
    Touched P k (P.day (n+1)) r (w.read x) := by
  have hh : Guards P S C (assign (P.day n)) (nextEpoch (P.day n)) (w.read x) := w.guards x hx
  exact hh.cap_of_carry hv (epoch_first ..) hk hr hi (w.holds x hx) ha b he

theorem deficient (hr : r.Fits P S) (hd : r.Deficient P)
    (hi : r.i < P.beginSign (n+1)) (hc : c ∈ cuts r.n)
    (he : ∀ j < r.n, (w.read x).output P (P.day n) (r.point j) = cutBit c j) :
    Touched P k (P.day (n+1)) r (w.read x) := by
  have hh : Guards P S C (assign (P.day n)) (nextEpoch (P.day n)) (w.read x) := w.guards x hx
  exact hh.deficient hv (epoch_first ..) hk hr hd hi hc he

end Endpoint
end
end Erdos1183.World.Lid
