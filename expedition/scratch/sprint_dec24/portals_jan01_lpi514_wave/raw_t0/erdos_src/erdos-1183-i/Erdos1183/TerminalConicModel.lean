import Erdos1183.TerminalConicCarry
import Erdos1183.AngleFrame

/-! Every matched edge is exact in one common affine model, while
every point of the grid has bounded deviation from that model. -/

namespace Erdos1183.Terminal.Conic
open Angle Row Slot
open scoped Classical

variable {γ ι : Type*} [Fintype ι] {s N : ℕ} {M : ℤ} {key : ℤ → γ}
variable {G : Sheet} {p : Point} {a b e : Line}

namespace Sheet
variable (H : Broad s N M) (U : Frame ι M key) (i : ι)
include H

theorem area_bound (ha : G.Match s key a) (hb : G.Match s key b) :
    |area a b| ≤ (N:ℤ)^3 :=
  H.det_bound (H.side ha.1 ha.2.1) (H.side hb.1 hb.2.1)

theorem error_bound (ha : G.Match s key a) (hb : G.Match s key b)
    (hp : Bounded s p) {D : ℕ} (hd : 0 < D) :
    |G.error D a b p| ≤ (N:ℤ)^4 := by
  rw [at_zero,expansion,← sub_sub]
  have h : Bounded N (direction (at0,p)) :=
    H.side (e := (at0,p)) (by simp [Bounded,at0]) hp
  exact (mix_bound (area_bound H ha hb)
    (H.det_bound h (H.side hb.1 hb.2.1)) (H.det_bound (H.side ha.1 ha.2.1) h)
    hd (G.physical a b (at0,p))).trans H.total

theorem matching (ha : G.Match s key a) (hb : G.Match s key b) (he : G.Match s key e) :
    area a b * G.diff (U.data i).D e = dot (G.model (U.data i).D a b).slope (direction e) := by
  have h := H.side he.1 he.2.1
  have hz := mix_zero (area_bound H ha hb)
    (H.det_bound h (H.side hb.1 hb.2.1)) (H.det_bound (H.side ha.1 ha.2.1) h)
    (H.total.trans (H.room_at (by decide))) (G.physical a b e)
    (U.agree (G.pair e) he.2.2 i) (U.agree (G.pair a) ha.2.2 i)
    (U.agree (G.pair b) hb.2.2 i)
  rw [expansion]
  unfold mix at hz
  unfold diff
  exact sub_eq_zero.mp (by rwa [← sub_sub])

theorem error_same (ha : G.Match s key a) (hb : G.Match s key b) (he : G.Match s key e) :
    G.error (U.data i).D a b e.2 = G.error (U.data i).D a b e.1 := by
  have hh := matching H U i ha hb he
  rw [← aff,← digit_diff,mul_sub] at hh
  unfold error
  omega

end Sheet
end Erdos1183.Terminal.Conic
