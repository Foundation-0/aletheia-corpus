import Erdos1183.World

/-! Physical cards and line hypotheses. The low and high endpoints
are independent of all row targets, gate histories and truncations. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
namespace Ray
variable {r q : Ray}

namespace Fits
variable (w : r.Fits P S)
include w

theorem prepared : P.kit.Prepared r.i := P.ready _ w.active
theorem ipos : 0 < r.i := w.prepared.pos
theorem dpos : 0 < r.d := by exact_mod_cast w.band.pos

theorem motion : P.book.Moving P.top r.i (pad r.i) :=
  w.prepared.motion w.top

theorem higher (hg : border r.i ≤ k) (hj : j ≤ pad r.i) :
    P.book.Q k (r.place P j) = P.book.Q k (P.atPos r.x) :=
  P.book.Q_higher hg (w.localize j hj)

theorem expand (hs : S ⊆ T) : r.Fits P T :=
  { w with legal := fun j hj => hs (w.legal j hj) }

theorem covers (j : Fin r.n) : r.point j ∈ S :=
  w.legal _ (j.isLt.le.trans w.bound)

def path : P.phase.Path S r.i r.n where
  site j := ⟨r.point j,w.covers j⟩
  first := r.x
  step := r.d
  seq _ := rfl
  band := w.band
  length := pad r.i
  fits := w.bound.trans (Nat.le_succ _)
  motion := w.motion

theorem alias_mark (hjk : j ≠ k) (hj : j ≤ pad r.i) (hk : k ≤ pad r.i)
    (he : P.book.V P.top (back r.i) r.i (r.place P j) =
      P.book.V P.top (back r.i) r.i (r.place P k)) : Mark r.i := by
  have aux (a b : ℕ) (ha : a < b) (hb : b ≤ pad r.i)
      (hx : P.book.V P.top (back r.i) r.i (r.place P b) =
        P.book.V P.top (back r.i) r.i (r.place P a)) : Mark r.i := by
    obtain ⟨hl,hu⟩ := w.band.dist (Int.natCast_nonneg a)
      (show (a:ℤ) < b by omega) (show (b:ℤ) ≤ (pad r.i:ℤ) by omega) (P.atPos r.x)
    rw [at_eq,at_eq] at hx
    exact ((P.kit.hidden_iff _).mp (w.motion.detect w.prepared.back hl hu hx).active).2
  rcases hjk.lt_or_gt with h|h
  · exact aux _ _ h hk he.symm
  exact aux _ _ h hj he

open Word.Layout.Rows
theorem length (z : (channels (group r.i)).Class) :
    Length (cap P.book r.i (r.tier P) z) r.i r.d
      (factor P.book r.i (r.tier P)*(channels (group r.i)).U z) :=
  w.prepared.classSize _ w.band z

end Fits

theorem Full.sizes (h : r.Full P S) : 2^r.i ≤ 2*r.n ∧ r.n ≤ 4*2^r.i := by
  have hu := h.toFits.length ((channels (group r.i)).index r.d)
  rw [h.exactLen]
  exact ⟨hu.early,hu.late⟩
end Ray
end World
end
end Erdos1183
